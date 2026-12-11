-- svgolf-latency: 1
import Submission.Design
import SvGolf.Cycle
import SvGolf.SeqV2

/-! # Proof for the carry-save bit-plane matmul (`matmul_pf.sv`)

Built on record f3d94dfa1c6a (casper-hansen): its state shape, control and shift-register transitions, `PairSum`-style
chunk invariant and `PhaseModel` (Sections 3b-5 there) are adapted here; the bit-plane leaves, the 4:2 tree, the
settle of the layered wires (`Ranked`, `Fix`) and the tree arithmetic (`Arith`, `Eval`) are new. -/


/-! ===== Mirror ===== -/
section
open LeanModels.Sv SvGolf

namespace Submission
theorem natAbs_sub1 {k : Nat} (hk : 1 ≤ k) : ((k : Int) - 1).natAbs + 1 = k := by omega

set_option hygiene false in
macro "fx_win" : tactic => `(tactic| (
  first
  | omega
  | (have h1 : (3 * (W : Int)).toNat = 3 * W := by
       rw [show (3 : Int) * W = ((3 * W : Nat) : Int) by push_cast; rfl]; exact Int.toNat_natCast _
     have h2 : (((N : Int) * N + 3) * W - 1).natAbs + 1 = (N * N + 3) * W := by
       rw [show ((N : Int) * N + 3) * W = (((N * N + 3) * W : Nat) : Int) by push_cast; rfl]
       exact natAbs_sub1 (Nat.mul_pos (by omega) (by omega))
     rw [h1, h2, Nat.add_mul]; omega)
  | (have h1 : (3 * (N : Int) * W).toNat = 3 * N * W := by
       rw [show (3 : Int) * N * W = ((3 * N * W : Nat) : Int) by push_cast; rfl]; exact Int.toNat_natCast _
     have h2 : (((N : Int) * N + 3 * N) * W - 1).natAbs + 1 = (N * N + 3 * N) * W := by
       rw [show ((N : Int) * N + 3 * N) * W = (((N * N + 3 * N) * W : Nat) : Int) by push_cast; rfl]
       exact natAbs_sub1 (Nat.mul_pos (by omega) (by omega))
     rw [h1, h2, Nat.add_mul]; omega)
  | fail))

set_option sv_cycle.stageHeartbeats 20000000 in

sv_mirror mmc (window := by fx_win) := design (N W AccW : Nat)
  (hN : 1 ≤ N) (hW : 1 ≤ W) (hA : 1 ≤ AccW)
  (hN256 : N ≤ 256) (hW127 : W ≤ 127) (hA64 : AccW ≤ 64)
  (hN32 : N < 2147483648) (hW32 : W < 2147483648) (hA32 : AccW < 2147483648)

end Submission
end

/-! ===== Clean ===== -/
section
open LeanModels.Sv SvGolf

namespace Submission

/-! Clean hand-written mirror `mmD` of `matmul_pf.sv`, with Nat offsets, and `mmc.D = mmD`. -/

abbrev c32 (v : Int) : Expr2 := .lit (LVec.ofInt 32 v)
abbrev zs (n : Nat) : Expr2 := .repl n (.concat #[.lit ⟨#[.l0]⟩])
abbrev sl (n : String) (lo w : Nat) : Expr2 := (Expr2.ident n).slice lo w
/-- Row `r` (width `2W+2`) of packed signal `n`. -/
abbrev rowE (n : String) (W r : Nat) : Expr2 := sl n (r * (2 * W + 2)) (2 * W + 2)
abbrev rowL (n : String) (W r : Nat) : Lhs2 := .slice n (r * (2 * W + 2)) (2 * W + 2)
abbrev condSel (N : Nat) : Expr2 :=
  .logical (SymBinOp.lor == SymBinOp.land) (.ident "start") (.scmp .le (c32 N) (c32 4))
abbrev condGt4 (N : Nat) : Expr2 := .scmp .gt (c32 N) (c32 4)
abbrev condLe4 (N : Nat) : Expr2 := .scmp .le (c32 N) (c32 4)
abbrev condW8 (W : Nat) : Expr2 := .scmp .le (c32 W) (c32 8)
abbrev nb (n : String) (v : LVec) : Stmt2 := .nbaAssign (.ident n) (.lit v)
abbrev amtA (W : Nat) : Expr2 := .binary .mul (c32 2) (c32 W)
abbrev amtB (N W : Nat) : Expr2 := .binary .mul (.binary .mul (c32 2) (c32 N)) (c32 W)

def xor3 (x y z : Expr2) : Expr2 := .binary .xor (.binary .xor x y) z
def maj3 (x y z : Expr2) : Expr2 :=
  .binary .or (.binary .or (.binary .and x y) (.binary .and x z)) (.binary .and y z)
def majS (x y z : Expr2) : Expr2 := .binary (.shl false) (maj3 x y z) (c32 1)

def pSa (N W : Nat) : Process2 :=
  .assign (.ident "sa") (.ternary (condSel N) (.concat #[zs (3 * W), .ident "A"]) (.ident "a_sh"))

def pSb (N W : Nat) : Process2 :=
  .assign (.ident "sb") (.ternary (condSel N) (.concat #[zs (3 * N * W), .ident "B"]) (.ident "b_sh"))

def pCtrl (N : Nat) : Process2 :=
  .alwaysFF "clk" (.ifStmt (.ident "rst")
    (.block #[nb "busy" ⟨#[.l0]⟩, nb "drain" ⟨#[.l0]⟩, nb "done" ⟨#[.l0]⟩, nb "k" (LVec.ofBitVec 0#32)])
    (some (.ifStmt (.ident "start")
      (.block #[nb "done" ⟨#[.l0]⟩, nb "k" (LVec.ofBitVec 4#32),
        .ifStmt (condLe4 N)
          (.block #[nb "busy" ⟨#[.l0]⟩, nb "drain" ⟨#[.l1]⟩])
          (some (.block #[nb "busy" ⟨#[.l1]⟩, nb "drain" ⟨#[.l0]⟩]))])
      (some (.ifStmt (.logical (SymBinOp.land == SymBinOp.land) (.ident "busy") (condGt4 N))
        (.block #[
          .nbaAssign (.ident "k") (.binary .add (.ident "k") (.lit (LVec.ofBitVec 4#32))),
          .ifStmt (.binary .ge (.binary .add (.ident "k") (.lit (LVec.ofBitVec 4#32))) (c32 N))
            (.block #[nb "busy" ⟨#[.l0]⟩, nb "drain" ⟨#[.l1]⟩]) none])
        (some (.ifStmt (.ident "drain")
          (.block #[nb "drain" ⟨#[.l0]⟩, nb "done" ⟨#[.l1]⟩]) none)))))))

def pShift (N W : Nat) : Process2 :=
  .alwaysFF "clk" (.block #[
    .nbaAssign (.ident "a_sh") (.binary (.shr false) (.binary (.shr false) (.ident "sa") (amtA W)) (amtA W)),
    .nbaAssign (.ident "b_sh") (.binary (.shr false) (.binary (.shr false) (.ident "sb") (amtB N W)) (amtB N W))])

/-! ### Leaves -/

/-- `{{(PW-1){1'b0}}, 1'b1}` -/
abbrev oneP (W : Nat) : Expr2 := .concat #[zs (2 * W + 1), .lit ⟨#[.l1]⟩]

def abitE (N W i g kk : Nat) : Expr2 :=
  .reduce .or (.binary .and (.concat #[zs (W + 2), sl "sa" ((i * N + kk) * W) W])
    (.binary (.shl false) (oneP W) (c32 g)))

def planeE (N W i j g kk : Nat) : Expr2 :=
  .binary (.shl false)
    (.concat #[zs (W + 2),
      .binary .xor
        (.binary .xor (.binary .and (.repl W (.concat #[abitE N W i g kk])) (sl "sb" ((kk * N + j) * W) W))
          (.repl W (.concat #[.binary .eq (c32 g) (.binary .sub (c32 W) (c32 1))])))
        (.unary .bnot (.binary (.shr false) (.repl W (.concat #[.lit ⟨#[.l1]⟩])) (c32 1)))])
    (c32 g)

def prodE (N W i j kk : Nat) : Expr2 :=
  .binary .mul
    (.concat #[.repl (W + 2) (.concat #[sl "sa" ((i * N + kk) * W + W - 1) 1]), sl "sa" ((i * N + kk) * W) W])
    (.concat #[.repl (W + 2) (.concat #[sl "sb" ((kk * N + j) * W + W - 1) 1]), sl "sb" ((kk * N + j) * W) W])

def pLeaf (N W i j g kk : Nat) : Process2 :=
  .assign (rowL "t0" W ((i * N + j) * 32 + g * 4 + kk))
    (.ternary (condW8 W)
      (.ternary (.scmp .lt (c32 g) (c32 W)) (planeE N W i j g kk) (zs (2 * W + 2)))
      (.ternary (.binary .eq (c32 g) (c32 0)) (prodE N W i j kk) (zs (2 * W + 2))))

/-! ### CSA tree levels: source `s` (rows `c*sN + 4q + 0..3`), `u`/`v` (row `c*uN + q`), dest `d` (rows `c*dN + 2q`, `+1`). -/

def lvU (s u : String) (W sN uN c q : Nat) : Process2 :=
  .assign (rowL u W (c * uN + q))
    (xor3 (rowE s W (c * sN + q * 4)) (rowE s W (c * sN + q * 4 + 1)) (rowE s W (c * sN + q * 4 + 2)))
def lvV (s v : String) (W sN uN c q : Nat) : Process2 :=
  .assign (rowL v W (c * uN + q))
    (majS (rowE s W (c * sN + q * 4)) (rowE s W (c * sN + q * 4 + 1)) (rowE s W (c * sN + q * 4 + 2)))
def lvT0 (s u v d : String) (W sN uN dN c q : Nat) : Process2 :=
  .assign (rowL d W (c * dN + q * 2))
    (xor3 (rowE u W (c * uN + q)) (rowE v W (c * uN + q)) (rowE s W (c * sN + q * 4 + 3)))
def lvT1 (s u v d : String) (W sN uN dN c q : Nat) : Process2 :=
  .assign (rowL d W (c * dN + q * 2 + 1))
    (majS (rowE u W (c * uN + q)) (rowE v W (c * uN + q)) (rowE s W (c * sN + q * 4 + 3)))

def lvProcs (s u v d : String) (W sN uN dN c q : Nat) : List Process2 :=
  [lvU s u W sN uN c q, lvV s v W sN uN c q, lvT0 s u v d W sN uN dN c q, lvT1 s u v d W sN uN dN c q]

/-! ### Per-cell tail -/

def pR (N W i j : Nat) : Process2 :=
  .alwaysFF "clk" (.block #[
    .nbaAssign (rowL "r0" W (i * N + j)) (rowE "t4" W ((i * N + j) * 2)),
    .nbaAssign (rowL "r1" W (i * N + j)) (rowE "t4" W ((i * N + j) * 2 + 1))])

abbrev oneQ (W : Nat) : Expr2 := .concat #[zs (2 * W + 2), .lit ⟨#[.l1]⟩]

def kE (W : Nat) : Expr2 :=
  .ternary (condW8 W)
    (.binary (.shl false)
      (.binary .sub (.binary (.shl false) (oneQ W) (c32 W))
        (.binary (.shl false) (.binary (.shl false) (oneQ W) (.binary .sub (c32 W) (c32 1))) (c32 W)))
      (c32 2))
    (zs (2 * W + 3))

def pSm (N W i j : Nat) : Process2 :=
  let r0 := Expr2.resize (2 * W + 3) (rowE "r0" W (i * N + j))
  let r1 := Expr2.resize (2 * W + 3) (rowE "r1" W (i * N + j))
  .assign (rowL "sm" W (i * N + j))
    (.resize (2 * W + 2) (.binary .add (xor3 r0 r1 (kE W)) (majS r0 r1 (kE W))))

def smSx (N W AccW i j : Nat) : Expr2 :=
  .concat #[.repl AccW (.concat #[sl "sm" ((i * N + j) * (2 * W + 2) + (2 * W + 2) - 1) 1]), rowE "sm" W (i * N + j)]

def addC (N W AccW i j : Nat) : Expr2 :=
  .resize AccW (.binary .add (.resize (AccW + (2 * W + 2)) (sl "C" ((i * N + j) * AccW) AccW)) (smSx N W AccW i j))

def pC (N W AccW i j : Nat) : Process2 :=
  let lhs := Lhs2.slice "C" ((i * N + j) * AccW) AccW
  .alwaysFF "clk"
    (.ifStmt (.logical (SymBinOp.land == SymBinOp.land) (.ident "start") (condGt4 N))
      (.nbaAssign lhs (.lit (LVec.ofBitVec 0#AccW)))
      (some (.ifStmt (.logical (SymBinOp.land == SymBinOp.land) (.ident "busy") (condGt4 N))
        (.nbaAssign lhs (addC N W AccW i j))
        (some (.ifStmt (.ident "drain")
          (.block #[.ifStmt (condLe4 N)
            (.nbaAssign lhs (.resize AccW (smSx N W AccW i j)))
            (some (.nbaAssign lhs (addC N W AccW i j)))]) none)))))

def cellProcs (N W AccW i j : Nat) : List Process2 :=
  (List.range 8).flatMap (fun g => (List.range 4).map (pLeaf N W i j g)) ++
  ((List.range 8).flatMap (lvProcs "t0" "u1" "v1" "t1" W 32 8 16 (i * N + j)) ++
  ((List.range 4).flatMap (lvProcs "t1" "u2" "v2" "t2" W 16 4 8 (i * N + j)) ++
  ((List.range 2).flatMap (lvProcs "t2" "u3" "v3" "t3" W 8 2 4 (i * N + j)) ++
  ((List.range 1).flatMap (lvProcs "t3" "u4" "v4" "t4" W 4 1 2 (i * N + j)) ++
  [pR N W i j, pSm N W i j, pC N W AccW i j]))))

def mmProcs (N W AccW : Nat) : List Process2 :=
  pSa N W :: pSb N W :: pCtrl N :: pShift N W ::
    (List.range N).flatMap fun i => (List.range N).flatMap fun j => cellProcs N W AccW i j

def mmDecls (N W AccW : Nat) : List Decl :=
  [{ name := "clk", width := 1, isInput := true }, { name := "rst", width := 1, isInput := true },
   { name := "start", width := 1, isInput := true }, { name := "A", width := N * N * W, isInput := true },
   { name := "B", width := N * N * W, isInput := true }, { name := "done", width := 1, isOutput := true },
   { name := "C", width := N * N * AccW, isOutput := true }, { name := "k", width := 32 },
   { name := "busy", width := 1 }, { name := "drain", width := 1 },
   { name := "a_sh", width := (N * N + 3) * W }, { name := "sa", width := (N * N + 3) * W },
   { name := "b_sh", width := (N * N + 3 * N) * W }, { name := "sb", width := (N * N + 3 * N) * W },
   { name := "t0", width := N * N * 32 * (2 * W + 2) },
   { name := "u1", width := N * N * 8 * (2 * W + 2) }, { name := "v1", width := N * N * 8 * (2 * W + 2) },
   { name := "t2", width := N * N * 8 * (2 * W + 2) }, { name := "t1", width := N * N * 16 * (2 * W + 2) },
   { name := "u2", width := N * N * 4 * (2 * W + 2) }, { name := "v2", width := N * N * 4 * (2 * W + 2) },
   { name := "t3", width := N * N * 4 * (2 * W + 2) },
   { name := "u3", width := N * N * 2 * (2 * W + 2) }, { name := "v3", width := N * N * 2 * (2 * W + 2) },
   { name := "t4", width := N * N * 2 * (2 * W + 2) },
   { name := "u4", width := N * N * (2 * W + 2) }, { name := "v4", width := N * N * (2 * W + 2) },
   { name := "r0", width := N * N * (2 * W + 2) }, { name := "r1", width := N * N * (2 * W + 2) },
   { name := "sm", width := N * N * (2 * W + 2) }]

def mmD (N W AccW : Nat) : Design2 where
  name := (mmc.D N W AccW).name
  decls := (mmDecls N W AccW).toArray
  processes := (mmProcs N W AccW).toArray

theorem mmc_D (N W AccW : Nat) (hN : 1 ≤ N) (hW : 1 ≤ W) : mmc.D N W AccW = mmD N W AccW := by
  have hP : (2 * (W : Int) + 2).toNat = 2 * W + 2 := by norm_cast
  have hP1 : (2 * (W : Int) + 2 + 1).toNat = 2 * W + 3 := by norm_cast
  have hs1 : 2 * W + 2 - W = W + 2 := by omega
  have hs2 : 2 * W + 2 - 1 = 2 * W + 1 := by omega
  have hl0 : mmc.g_kk N W AccW = pLeaf N W := by
    funext i j g kk; simp only [mmc.g_kk, pLeaf, planeE, abitE, prodE, hP, hs1, hs2]; norm_cast
  have hl1 : ∀ i j q, [mmc.g_lv1 N W AccW i j q, mmc.g_lv1_1 N W AccW i j q,
      mmc.g_lv1_2 N W AccW i j q, mmc.g_lv1_3 N W AccW i j q] =
      lvProcs "t0" "u1" "v1" "t1" W 32 8 16 (i * N + j) q := by
    intro i j q; simp only [mmc.g_lv1, mmc.g_lv1_1, mmc.g_lv1_2, mmc.g_lv1_3, lvProcs, lvU, lvV, lvT0, lvT1,
      xor3, majS, maj3, hP, List.cons_append, List.nil_append, Nat.mul_one]; norm_cast
  have hl2 : ∀ i j q, [mmc.g_lv2 N W AccW i j q, mmc.g_lv2_1 N W AccW i j q,
      mmc.g_lv2_2 N W AccW i j q, mmc.g_lv2_3 N W AccW i j q] =
      lvProcs "t1" "u2" "v2" "t2" W 16 4 8 (i * N + j) q := by
    intro i j q; simp only [mmc.g_lv2, mmc.g_lv2_1, mmc.g_lv2_2, mmc.g_lv2_3, lvProcs, lvU, lvV, lvT0, lvT1,
      xor3, majS, maj3, hP, List.cons_append, List.nil_append, Nat.mul_one]; norm_cast
  have hl3 : ∀ i j q, [mmc.g_lv3 N W AccW i j q, mmc.g_lv3_1 N W AccW i j q,
      mmc.g_lv3_2 N W AccW i j q, mmc.g_lv3_3 N W AccW i j q] =
      lvProcs "t2" "u3" "v3" "t3" W 8 2 4 (i * N + j) q := by
    intro i j q; simp only [mmc.g_lv3, mmc.g_lv3_1, mmc.g_lv3_2, mmc.g_lv3_3, lvProcs, lvU, lvV, lvT0, lvT1,
      xor3, majS, maj3, hP, List.cons_append, List.nil_append, Nat.mul_one]; norm_cast
  have hl4 : ∀ i j q, [mmc.g_lv4 N W AccW i j q, mmc.g_lv4_1 N W AccW i j q,
      mmc.g_lv4_2 N W AccW i j q, mmc.g_lv4_3 N W AccW i j q] =
      lvProcs "t3" "u4" "v4" "t4" W 4 1 2 (i * N + j) q := by
    intro i j q; simp only [mmc.g_lv4, mmc.g_lv4_1, mmc.g_lv4_2, mmc.g_lv4_3, lvProcs, lvU, lvV, lvT0, lvT1,
      xor3, majS, maj3, hP, List.cons_append, List.nil_append, Nat.mul_one]; norm_cast
  have hrow : ∀ c : Nat, ((c : Int) * (2 * (W : Int) + 2)).toNat = c * (2 * W + 2) := fun c => by norm_cast
  have hrowE : ∀ c : Nat, ((c : Int) * (2 * (W : Int) + 2) + (2 * (W : Int) + 2)).toNat =
      c * (2 * W + 2) + (2 * W + 2) := fun c => by norm_cast
  have hrow2 : ∀ c : Nat, ((c : Int) * 2 * (2 * (W : Int) + 2)).toNat = c * 2 * (2 * W + 2) := fun c => by norm_cast
  have hrow21 : ∀ c : Nat, (((c : Int) * 2 + 1) * (2 * (W : Int) + 2)).toNat = (c * 2 + 1) * (2 * W + 2) :=
    fun c => by norm_cast
  have hc0 : mmc.g_col N W AccW = pR N W := by
    funext i j; simp only [mmc.g_col, pR, hP, hrow, hrow2, hrow21]
  have hc1 : mmc.g_col_1 N W AccW = pSm N W := by
    funext i j; simp only [mmc.g_col_1, pSm, kE, xor3, majS, maj3, hP, hP1, hrow]
    simp (disch := omega) only [Nat.max_eq_left, Nat.max_eq_right]
  have hc2 : mmc.g_col_2 N W AccW = pC N W AccW := by
    funext i j; simp only [mmc.g_col_2, pC, addC, smSx, hP, hrow, hrowE]
  have hp0 : mmc.p0 N W AccW = pSa N W := by simp only [mmc.p0, pSa]; norm_cast
  have hp1 : mmc.p1 N W AccW = pSb N W := by simp only [mmc.p1, pSb]; norm_cast
  have hp2 : mmc.p2 N W AccW = pCtrl N := by simp only [mmc.p2, pCtrl]
  have hp3 : mmc.p3 N W AccW = pShift N W := by simp only [mmc.p3, pShift]
  have hd1 : ((((N * N : Nat) : Int) + 3) * W - 1).natAbs + 1 = (N * N + 3) * W := by
    have : 1 ≤ (N * N + 3) * W := Nat.mul_pos (by omega) (by omega)
    norm_cast; omega
  have hd2 : ((((N * N : Nat) : Int) + 3 * N) * W - 1).natAbs + 1 = (N * N + 3 * N) * W := by
    have : 1 ≤ (N * N + 3 * N) * W := Nat.mul_pos (by omega) (by omega)
    norm_cast; omega
  have hNN : 1 ≤ N * N := Nat.mul_pos hN hN
  have h32 : (((N * N : Nat) : Int) * 32 * (2 * W + 2) - 1).natAbs + 1 = N * N * 32 * (2 * W + 2) := by
    have : 1 ≤ N * N * 32 * (2 * W + 2) := Nat.mul_pos (Nat.mul_pos hNN (by omega)) (by omega)
    norm_cast; omega
  have h16 : (((N * N : Nat) : Int) * 16 * (2 * W + 2) - 1).natAbs + 1 = N * N * 16 * (2 * W + 2) := by
    have : 1 ≤ N * N * 16 * (2 * W + 2) := Nat.mul_pos (Nat.mul_pos hNN (by omega)) (by omega)
    norm_cast; omega
  have h8 : (((N * N : Nat) : Int) * 8 * (2 * W + 2) - 1).natAbs + 1 = N * N * 8 * (2 * W + 2) := by
    have : 1 ≤ N * N * 8 * (2 * W + 2) := Nat.mul_pos (Nat.mul_pos hNN (by omega)) (by omega)
    norm_cast; omega
  have h4 : (((N * N : Nat) : Int) * 4 * (2 * W + 2) - 1).natAbs + 1 = N * N * 4 * (2 * W + 2) := by
    have : 1 ≤ N * N * 4 * (2 * W + 2) := Nat.mul_pos (Nat.mul_pos hNN (by omega)) (by omega)
    norm_cast; omega
  have h2 : (((N * N : Nat) : Int) * 2 * (2 * W + 2) - 1).natAbs + 1 = N * N * 2 * (2 * W + 2) := by
    have : 1 ≤ N * N * 2 * (2 * W + 2) := Nat.mul_pos (Nat.mul_pos hNN (by omega)) (by omega)
    norm_cast; omega
  have hd1' : (((N * N : Nat) : Int) * (2 * W + 2) - 1).natAbs + 1 = N * N * (2 * W + 2) := by
    have : 1 ≤ N * N * (2 * W + 2) := Nat.mul_pos hNN (by omega)
    norm_cast; omega
  simp only [mmc.D, mmD, mmc.decls, mmDecls, mmc.procs, mmProcs, cellProcs,
    hd1, hd2, hd1', h32, h16, h8, h4, h2, hp0, hp1, hp2, hp3, hl0, hl1, hl2, hl3, hl4, hc0, hc1, hc2,
    List.cons_append, List.nil_append]

end Submission
end

/-! ===== Agree ===== -/
section
open LeanModels.Sv SvGolf SvGolf.Cycle

namespace Submission

/-! Window disjointness of `mmProcs`, the one-driver rule, and `design.sem = mmD`. -/

/-- A window keyed by (signal, row, row width). -/
abbrev win (x : String × Nat × Nat) : DrvWin := (x.1, some (x.2.1 * x.2.2, x.2.2))

def KeyDisj (x y : String × Nat × Nat) : Prop := x.1 ≠ y.1 ∨ (x.2.2 = y.2.2 ∧ x.2.1 ≠ y.2.1)

theorem overlaps_win {x y : String × Nat × Nat} (h : KeyDisj x y) : (win x).overlaps (win y) = false := by
  obtain ⟨n, r, E⟩ := x; obtain ⟨n', r', E'⟩ := y
  rcases h with h | ⟨h1, h2⟩
  · exact DrvWin.overlaps_of_ne h _ _
  · simp only at h1 h2; subst h1
    by_cases hn : n = n'
    · subst hn
      show DrvWin.overlaps (n, some (r * E, E)) (n, some (r' * E, E)) = false
      exact DrvWin.overlaps_rowMajor h2
    · exact DrvWin.overlaps_of_ne hn _ _

theorem winDisj_keys {p q : Process2} {Kp Kq : List (String × Nat × Nat)}
    (hp : allWins p = Kp.map win) (hq : allWins q = Kq.map win)
    (h : ∀ x ∈ Kp, ∀ y ∈ Kq, KeyDisj x y) : WinDisj p q := by
  intro a ha b hb
  rw [hp, List.mem_map] at ha; rw [hq, List.mem_map] at hb
  obtain ⟨x, hx, rfl⟩ := ha; obtain ⟨y, hy, rfl⟩ := hb
  exact overlaps_win (h x hx y hy)

theorem winDisj_names {p q : Process2} {ns ms : List String} (hp : ∀ a ∈ allWins p, a.1 ∈ ns)
    (hq : ∀ b ∈ allWins q, b.1 ∈ ms) (h : ∀ n ∈ ns, n ∉ ms) : WinDisj p q := by
  intro a ha b hb
  have h1 := hp a ha; have h2 := hq b hb
  simp only [DrvWin.overlaps, Bool.and_eq_false_iff]; left
  rw [beq_eq_false_iff_ne]; intro he; rw [he] at h1; exact h _ h1 h2

/-- Rows per cell of each packed signal. -/
def reg : String → Nat
  | "t0" => 32 | "t1" => 16 | "u1" => 8 | "v1" => 8 | "t2" => 8
  | "u2" => 4 | "v2" => 4 | "t3" => 4 | "u3" => 2 | "v3" => 2 | "t4" => 2 | _ => 1

def wid (W AccW : Nat) (n : String) : Nat := if n = "C" then AccW else 2 * W + 2

/-- A cell process of cell `c`: its windows are rows of its cell's region, of signals `ns`. -/
structure Good (W AccW c : Nat) (ns : List String) (p : Process2) : Prop where
  keys : ∃ K : List (String × Nat × Nat), allWins p = K.map win ∧
    ∀ x ∈ K, x.1 ∈ ns ∧ c * reg x.1 ≤ x.2.1 ∧ x.2.1 < c * reg x.1 + reg x.1 ∧ x.2.2 = wid W AccW x.1
  one : p.drvWins.length ≤ 1
  nc : notComb p = true

theorem Good.names {W AccW c ns p} (h : Good W AccW c ns p) : ∀ a ∈ allWins p, a.1 ∈ ns := by
  obtain ⟨K, hK, hx⟩ := h.keys
  intro a ha; rw [hK, List.mem_map] at ha
  obtain ⟨x, hx', rfl⟩ := ha; exact (hx x hx').1

theorem Good.mono {W AccW c ns ms p} (h : Good W AccW c ns p) (hm : ∀ n ∈ ns, n ∈ ms) : Good W AccW c ms p := by
  obtain ⟨K, hK, hx⟩ := h.keys
  exact ⟨⟨K, hK, fun x hx' => ⟨hm _ (hx x hx').1, (hx x hx').2⟩⟩, h.one, h.nc⟩

theorem cross_cell {W AccW c c' ns ms p q} (hcc : c < c') (hp : Good W AccW c ns p) (hq : Good W AccW c' ms q) :
    WinDisj p q := by
  obtain ⟨Kp, hp1, hp2⟩ := hp.keys; obtain ⟨Kq, hq1, hq2⟩ := hq.keys
  refine winDisj_keys hp1 hq1 fun x hx y hy => ?_
  obtain ⟨-, a1, a2, a3⟩ := hp2 x hx; obtain ⟨-, b1, b2, b3⟩ := hq2 y hy
  by_cases hn : x.1 = y.1
  · right; rw [hn] at a1 a2 a3; refine ⟨by omega, ?_⟩
    have := rowMajor_le (K := reg y.1) hcc; omega
  · exact .inl hn

/-! ### Per-family facts -/

theorem good_leaf (N W AccW i j g kk : Nat) (hg : g < 8) (hk : kk < 4) :
    Good W AccW (i * N + j) ["t0"] (pLeaf N W i j g kk) :=
  ⟨⟨[("t0", (i * N + j) * 32 + g * 4 + kk, 2 * W + 2)], rfl, by simp [reg, wid]; omega⟩, Nat.le_refl 1, rfl⟩

theorem good_lv {W AccW : Nat} (s u v d : String) (sN uN dN c q : Nat) (hq : q < uN) (hd : dN = 2 * uN)
    (ru : reg u = uN) (rv : reg v = uN) (rd : reg d = dN)
    (wu : wid W AccW u = 2 * W + 2) (wv : wid W AccW v = 2 * W + 2) (wd : wid W AccW d = 2 * W + 2) :
    ∀ p ∈ lvProcs s u v d W sN uN dN c q, Good W AccW c [u, v, d] p := by
  intro p hp
  simp only [lvProcs, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact ⟨⟨[(u, c * uN + q, 2 * W + 2)], rfl, by simp [ru, wu]; omega⟩, Nat.le_refl 1, rfl⟩
  · exact ⟨⟨[(v, c * uN + q, 2 * W + 2)], rfl, by simp [rv, wv]; omega⟩, Nat.le_refl 1, rfl⟩
  · exact ⟨⟨[(d, c * dN + q * 2, 2 * W + 2)], rfl, by simp [rd, wd]; omega⟩, Nat.le_refl 1, rfl⟩
  · exact ⟨⟨[(d, c * dN + q * 2 + 1, 2 * W + 2)], rfl, by simp [rd, wd]; omega⟩, Nat.le_refl 1, rfl⟩

theorem good_lvFam {W AccW : Nat} (s u v d : String) (sN uN dN c Q : Nat) (hQ : Q ≤ uN) (hd : dN = 2 * uN)
    (ru : reg u = uN) (rv : reg v = uN) (rd : reg d = dN)
    (wu : wid W AccW u = 2 * W + 2) (wv : wid W AccW v = 2 * W + 2) (wd : wid W AccW d = 2 * W + 2) :
    ∀ p ∈ (List.range Q).flatMap (lvProcs s u v d W sN uN dN c), Good W AccW c [u, v, d] p := by
  intro p hp
  obtain ⟨q, hq, hp⟩ := List.mem_flatMap.mp hp
  exact good_lv s u v d sN uN dN c q (by have := List.mem_range.mp hq; omega) hd ru rv rd wu wv wd p hp

theorem good_R (N W AccW i j : Nat) : Good W AccW (i * N + j) ["r0", "r1"] (pR N W i j) :=
  ⟨⟨[("r0", i * N + j, 2 * W + 2), ("r1", i * N + j, 2 * W + 2)], rfl, by simp [reg, wid]⟩, Nat.zero_le 1, rfl⟩

theorem good_Sm (N W AccW i j : Nat) : Good W AccW (i * N + j) ["sm"] (pSm N W i j) :=
  ⟨⟨[("sm", i * N + j, 2 * W + 2)], rfl, by simp [reg, wid]⟩, Nat.le_refl 1, rfl⟩

theorem good_C (N W AccW i j : Nat) : Good W AccW (i * N + j) ["C"] (pC N W AccW i j) :=
  ⟨⟨[("C", i * N + j, AccW), ("C", i * N + j, AccW), ("C", i * N + j, AccW), ("C", i * N + j, AccW)], rfl,
    by simp [reg, wid]⟩, Nat.zero_le 1, rfl⟩

def cellNames : List String :=
  ["t0", "u1", "v1", "t1", "u2", "v2", "t2", "u3", "v3", "t3", "u4", "v4", "t4", "r0", "r1", "sm", "C"]

theorem good_cell (N W AccW i j : Nat) : ∀ p ∈ cellProcs N W AccW i j, Good W AccW (i * N + j) cellNames p := by
  intro p hp
  simp only [cellProcs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp | hp | hp | rfl | rfl | rfl
  · obtain ⟨g, hg, hp⟩ := List.mem_flatMap.mp hp
    obtain ⟨kk, hk, rfl⟩ := List.mem_map.mp hp
    exact (good_leaf N W AccW i j g kk (List.mem_range.mp hg) (List.mem_range.mp hk)).mono (by decide)
  · exact (good_lvFam (W := W) (AccW := AccW) "t0" "u1" "v1" "t1" 32 8 16 (i * N + j) 8 (by decide) rfl rfl rfl rfl
      (by simp [wid]) (by simp [wid]) (by simp [wid]) p hp).mono (by decide)
  · exact (good_lvFam (W := W) (AccW := AccW) "t1" "u2" "v2" "t2" 16 4 8 (i * N + j) 4 (by decide) rfl rfl rfl rfl
      (by simp [wid]) (by simp [wid]) (by simp [wid]) p hp).mono (by decide)
  · exact (good_lvFam (W := W) (AccW := AccW) "t2" "u3" "v3" "t3" 8 2 4 (i * N + j) 2 (by decide) rfl rfl rfl rfl
      (by simp [wid]) (by simp [wid]) (by simp [wid]) p hp).mono (by decide)
  · exact (good_lvFam (W := W) (AccW := AccW) "t3" "u4" "v4" "t4" 4 1 2 (i * N + j) 1 (by decide) rfl rfl rfl rfl
      (by simp [wid]) (by simp [wid]) (by simp [wid]) p hp).mono (by decide)
  · exact (good_R N W AccW i j).mono (by decide)
  · exact (good_Sm N W AccW i j).mono (by decide)
  · exact (good_C N W AccW i j).mono (by decide)

end Submission

namespace Submission

set_option hygiene false in
macro "kd1" : tactic => `(tactic|
  exact winDisj_keys (Kp := [(_, _, _)]) (Kq := [(_, _, _)]) rfl rfl (by simp [KeyDisj, *] <;> omega))

theorem lv_inner_pw (s u v d : String) (W sN uN dN c q : Nat) (huv : u ≠ v) (hud : u ≠ d) (hvd : v ≠ d) :
    (lvProcs s u v d W sN uN dN c q).Pairwise WinDisj := by
  have hvu := huv.symm; have hdu := hud.symm; have hdv := hvd.symm
  refine .cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ .nil)))
  all_goals intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  all_goals first | (rcases hx with rfl | rfl | rfl) | (rcases hx with rfl | rfl) | subst hx
  all_goals kd1

theorem lvFam_pw (s u v d : String) (W sN uN dN c Q : Nat) (huv : u ≠ v) (hud : u ≠ d) (hvd : v ≠ d) :
    ((List.range Q).flatMap (lvProcs s u v d W sN uN dN c)).Pairwise WinDisj := by
  refine pairwise_flatMap_range (fun q _ => lv_inner_pw s u v d W sN uN dN c q huv hud hvd) ?_
  intro q q' hq _ p hp r hr
  have hvu := huv.symm; have hdu := hud.symm; have hdv := hvd.symm
  simp only [lvProcs, List.mem_cons, List.not_mem_nil, or_false] at hp hr
  rcases hp with rfl | rfl | rfl | rfl <;> rcases hr with rfl | rfl | rfl | rfl <;> kd1

theorem leafFam_pw (N W i j : Nat) :
    ((List.range 8).flatMap (fun g => (List.range 4).map (pLeaf N W i j g))).Pairwise WinDisj :=
  pairwise_rowMajor fun g kk g' kk' _ _ _ _ h => by kd1

end Submission

namespace Submission

theorem cross_names {W AccW c c' : Nat} {X Y : List Process2} {ns ms : List String}
    (hp : ∀ p ∈ X, Good W AccW c ns p) (hq : ∀ q ∈ Y, Good W AccW c' ms q) (h : ∀ n ∈ ns, n ∉ ms) :
    ∀ a ∈ X, ∀ b ∈ Y, WinDisj a b :=
  fun a ha b hb => winDisj_names (hp a ha).names (hq b hb).names h

theorem good_append {W AccW c : Nat} {X Y : List Process2} {ns ms : List String}
    (hp : ∀ p ∈ X, Good W AccW c ns p) (hq : ∀ q ∈ Y, Good W AccW c ms q) :
    ∀ p ∈ X ++ Y, Good W AccW c (ns ++ ms) p := by
  intro p hp'
  rcases List.mem_append.mp hp' with h | h
  · exact (hp p h).mono fun n hn => List.mem_append_left _ hn
  · exact (hq p h).mono fun n hn => List.mem_append_right _ hn

theorem cell_pw (N W AccW i j : Nat) : (cellProcs N W AccW i j).Pairwise WinDisj := by
  have g0 : ∀ p ∈ (List.range 8).flatMap (fun g => (List.range 4).map (pLeaf N W i j g)),
      Good W AccW (i * N + j) ["t0"] p := by
    intro p hp
    obtain ⟨g, hg, hp⟩ := List.mem_flatMap.mp hp
    obtain ⟨kk, hk, rfl⟩ := List.mem_map.mp hp
    exact good_leaf N W AccW i j g kk (List.mem_range.mp hg) (List.mem_range.mp hk)
  have g1 := good_lvFam (W := W) (AccW := AccW) "t0" "u1" "v1" "t1" 32 8 16 (i * N + j) 8 (by decide) rfl rfl rfl rfl
      (by simp [wid]) (by simp [wid]) (by simp [wid])
  have g2 := good_lvFam (W := W) (AccW := AccW) "t1" "u2" "v2" "t2" 16 4 8 (i * N + j) 4 (by decide) rfl rfl rfl rfl
      (by simp [wid]) (by simp [wid]) (by simp [wid])
  have g3 := good_lvFam (W := W) (AccW := AccW) "t2" "u3" "v3" "t3" 8 2 4 (i * N + j) 2 (by decide) rfl rfl rfl rfl
      (by simp [wid]) (by simp [wid]) (by simp [wid])
  have g4 := good_lvFam (W := W) (AccW := AccW) "t3" "u4" "v4" "t4" 4 1 2 (i * N + j) 1 (by decide) rfl rfl rfl rfl
      (by simp [wid]) (by simp [wid]) (by simp [wid])
  have gR := good_R N W AccW i j
  have gS := good_Sm N W AccW i j
  have gC := good_C N W AccW i j
  have gt : ∀ p ∈ [pR N W i j, pSm N W i j, pC N W AccW i j], Good W AccW (i * N + j) ["r0", "r1", "sm", "C"] p := by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact gR.mono (by decide)
    · exact gS.mono (by decide)
    · exact gC.mono (by decide)
  have tail : [pR N W i j, pSm N W i j, pC N W AccW i j].Pairwise WinDisj := by
    refine .cons ?_ (.cons ?_ (.cons ?_ .nil))
    all_goals intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    · rcases hx with rfl | rfl
      · exact winDisj_names gR.names gS.names (by decide)
      · exact winDisj_names gR.names gC.names (by decide)
    · subst hx; exact winDisj_names gS.names gC.names (by decide)
  unfold cellProcs
  refine List.pairwise_append.mpr ⟨leafFam_pw N W i j, List.pairwise_append.mpr ⟨lvFam_pw _ _ _ _ _ _ _ _ _ _
    (by decide) (by decide) (by decide), List.pairwise_append.mpr ⟨lvFam_pw _ _ _ _ _ _ _ _ _ _
    (by decide) (by decide) (by decide), List.pairwise_append.mpr ⟨lvFam_pw _ _ _ _ _ _ _ _ _ _
    (by decide) (by decide) (by decide), List.pairwise_append.mpr ⟨lvFam_pw _ _ _ _ _ _ _ _ _ _
    (by decide) (by decide) (by decide), tail, cross_names g4 gt (by decide)⟩,
    cross_names g3 (good_append g4 gt) (by decide)⟩,
    cross_names g2 (good_append g3 (good_append g4 gt)) (by decide)⟩,
    cross_names g1 (good_append g2 (good_append g3 (good_append g4 gt))) (by decide)⟩,
    cross_names g0 (good_append g1 (good_append g2 (good_append g3 (good_append g4 gt)))) (by decide)⟩

theorem cells_mem {N W AccW : Nat} {p : Process2}
    (hp : p ∈ (List.range N).flatMap fun i => (List.range N).flatMap fun j => cellProcs N W AccW i j) :
    ∃ i j, i < N ∧ j < N ∧ Good W AccW (i * N + j) cellNames p := by
  obtain ⟨i, hi, hp⟩ := List.mem_flatMap.mp hp
  obtain ⟨j, hj, hp⟩ := List.mem_flatMap.mp hp
  exact ⟨i, j, List.mem_range.mp hi, List.mem_range.mp hj, good_cell N W AccW i j p hp⟩

theorem cells_pw (N W AccW : Nat) :
    ((List.range N).flatMap fun i => (List.range N).flatMap fun j => cellProcs N W AccW i j).Pairwise WinDisj := by
  refine pairwise_flatMap_range (fun i _ => ?_) ?_
  · refine pairwise_flatMap_range (fun j _ => cell_pw N W AccW i j) ?_
    intro j j' hj _ p hp q hq
    exact cross_cell (by omega) (good_cell N W AccW i j p hp) (good_cell N W AccW i j' q hq)
  · intro i i' hi _ p hp q hq
    obtain ⟨j, hj, hp⟩ := List.mem_flatMap.mp hp
    obtain ⟨j', -, hq⟩ := List.mem_flatMap.mp hq
    exact cross_cell (rowMajor_lt (List.mem_range.mp hj) hi) (good_cell N W AccW i j p hp)
      (good_cell N W AccW i' j' q hq)

end Submission

namespace Submission

theorem top_names (N W : Nat) :
    (∀ a ∈ allWins (pSa N W), a.1 ∈ ["sa"]) ∧ (∀ a ∈ allWins (pSb N W), a.1 ∈ ["sb"]) ∧
    (∀ a ∈ allWins (pCtrl N), a.1 ∈ ["busy", "drain", "done", "k"]) ∧
    (∀ a ∈ allWins (pShift N W), a.1 ∈ ["a_sh", "b_sh"]) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  simp [allWins, pSa, pSb, pCtrl, pShift, Process2.drvWins, Process2.procWins, Stmt2.drvWins, Stmt2.drvWinsOpt,
    Stmt2.drvWinsList, Lhs2.drvWins]

theorem mm_winDisj (N W AccW : Nat) : (mmProcs N W AccW).Pairwise WinDisj := by
  obtain ⟨ha, hb, hc, hs⟩ := top_names N W
  have hcell : ∀ q ∈ (List.range N).flatMap (fun i => (List.range N).flatMap fun j => cellProcs N W AccW i j),
      ∀ b ∈ allWins q, b.1 ∈ cellNames := fun q hq => by
    obtain ⟨i, j, -, -, hg⟩ := cells_mem hq; exact hg.names
  unfold mmProcs
  refine .cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ (cells_pw N W AccW))))
  · intro q hq
    simp only [List.mem_cons] at hq
    rcases hq with rfl | rfl | rfl | hq
    · exact winDisj_names ha hb (by decide)
    · exact winDisj_names ha hc (by decide)
    · exact winDisj_names ha hs (by decide)
    · exact winDisj_names ha (hcell q hq) (by decide)
  · intro q hq
    simp only [List.mem_cons] at hq
    rcases hq with rfl | rfl | hq
    · exact winDisj_names hb hc (by decide)
    · exact winDisj_names hb hs (by decide)
    · exact winDisj_names hb (hcell q hq) (by decide)
  · intro q hq
    simp only [List.mem_cons] at hq
    rcases hq with rfl | hq
    · exact winDisj_names hc hs (by decide)
    · exact winDisj_names hc (hcell q hq) (by decide)
  · intro q hq
    exact winDisj_names hs (hcell q hq) (by decide)

theorem drvWinsDisjoint_of_le1 {l : List DrvWin} (h : l.length ≤ 1) : drvWinsDisjoint l = true := by
  match l, h with
  | [], _ => rfl
  | [a], _ => simp [drvWinsDisjoint]

theorem mm_mem {N W AccW : Nat} {p : Process2} (hp : p ∈ mmProcs N W AccW) :
    p = pSa N W ∨ p = pSb N W ∨ p = pCtrl N ∨ p = pShift N W ∨
      ∃ i j, i < N ∧ j < N ∧ Good W AccW (i * N + j) cellNames p := by
  simp only [mmProcs, List.mem_cons] at hp
  rcases hp with rfl | rfl | rfl | rfl | hp
  · exact .inl rfl
  · exact .inr (.inl rfl)
  · exact .inr (.inr (.inl rfl))
  · exact .inr (.inr (.inr (.inl rfl)))
  · exact .inr (.inr (.inr (.inr (cells_mem hp))))

theorem mm_driversOk (N W AccW : Nat) :
    driversOk design.pdesign.declNames design.pdesign.inputNames (mmProcs N W AccW) = true := by
  obtain ⟨ha, hb, hc, hs⟩ := top_names N W
  have hin : design.pdesign.inputNames = ["clk", "rst", "start", "A", "B"] := by
    simp [design.pdesign, PDesign.inputNames]
  refine driversOk_of_winDisj (mm_winDisj N W AccW) ?_ ?_
  · rw [List.all_eq_true]; intro p hp
    rcases mm_mem hp with rfl | rfl | rfl | rfl | ⟨i, j, -, -, hg⟩
    · rfl
    · rfl
    · rfl
    · rfl
    · exact drvWinsDisjoint_of_le1 hg.one
  · rw [List.all_eq_true, hin]; intro p hp
    rw [List.all_eq_true]; intro w hw
    have hn : w.1 ∈ cellNames ++ ["sa", "sb", "busy", "drain", "done", "k", "a_sh", "b_sh"] := by
      rcases mm_mem hp with rfl | rfl | rfl | rfl | ⟨i, j, -, -, hg⟩
      · exact List.mem_append_right _ (by have := ha w hw; simp at this; simp [this])
      · exact List.mem_append_right _ (by have := hb w hw; simp at this; simp [this])
      · exact List.mem_append_right _ (by have := hc w hw; simp at this; rcases this with h | h | h | h <;> simp [h])
      · exact List.mem_append_right _ (by have := hs w hw; simp at this; rcases this with h | h <;> simp [h])
      · exact List.mem_append_left _ (hg.names w hw)
    revert hn; generalize w.1 = n; intro hn
    simp only [cellNames, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem mm_sem_eq (N W AccW : Nat) (hN : 1 ≤ N) (hW : 1 ≤ W) (hA : 1 ≤ AccW)
    (hN256 : N ≤ 256) (hW127 : W ≤ 127) (hA64 : AccW ≤ 64) :
    design.sem N W AccW = mmD N W AccW :=
  sem_eq_of_mirror
    (mmc.instantiate N W AccW hN hW hA hN256 hW127 hA64 (by omega) (by omega) (by omega))
    (mmc_D N W AccW hN hW)
    (by simpa [mmD] using mm_driversOk N W AccW)
    (aliasGuard_of_allNotComb (by
      rw [List.all_eq_true]; intro p hp
      have hp' : p ∈ mmProcs N W AccW := by simpa [mmD] using hp
      rcases mm_mem hp' with rfl | rfl | rfl | rfl | ⟨i, j, -, -, hg⟩
      · rfl
      · rfl
      · rfl
      · rfl
      · exact hg.nc))

end Submission
end

/-! ===== Ranked ===== -/
section
/-! # The comb settle of a ranked comb part

Every comb process is a continuous assignment to a static window of a comb-driven signal (`cn`); each comb-driven
signal has a rank, and an assignment to a signal of rank `r` reads comb-driven signals of rank below `r` only.
Given the settled state `S` (a fixpoint whose windows cover every comb-driven signal), the settle from any state of
the shape ends at `S` under every schedule, in at most `L + 1` passes. -/

namespace Ranked

open LeanModels.Sv SvGolf SvGolf.Cycle

set_option autoImplicit false

/-- The signal a static target writes. -/
def lhsName : Lhs2 → String
  | .ident n => n
  | .slice n _ _ => n
  | .index n _ _ => n
  | .concat _ => ""

/-- A process of a ranked comb part: a clocked process, or a continuous assignment to a static window of a signal
of `cn` whose value has size below `K` and whose reads of `cn` have lower rank. -/
def rankedProc (cn : List String) (rk : String → Nat) (K : Nat) : Process2 → Bool
  | .assign t e => flatLhs cn t && (decide (e.size < K) &&
      e.reads.all fun r => !cn.contains r.name || decide (rk r.name < rk (lhsName t)))
  | .alwaysFF _ _ => true
  | .alwaysPlain _ _ => true
  | .alwaysFFR _ _ _ _ => true
  | .alwaysComb _ => false
  | .unsupported _ _ => false

theorem lookup_nbaStep (st : SvState) (u : String × Nat × LVec) (n : String) :
    SvState.lookup (nbaStep st u) n =
      (SvState.lookup st n).map fun x => if u.1 = n then x.insertAt u.2.1 u.2.2 else x := by
  unfold nbaStep
  split
  · rename_i old hl
    by_cases h : u.1 = n
    · subst h; simp [hl]
    · rw [SvState.lookup_set_ne _ _ h]
      cases SvState.lookup st n <;> simp [h]
  · rename_i hl
    by_cases h : u.1 = n
    · subst h; simp [hl]
    · cases SvState.lookup st n <;> simp [h]

/-- The commit read at one signal is `nbaFold`. -/
theorem lookup_commitNba2 (n : String) : ∀ (q : NbaQueue2) (st : SvState),
    SvState.lookup (commitNba2 st q) n = (SvState.lookup st n).map (nbaFold n q)
  | [], st => by rw [commitNba2_nil]; cases SvState.lookup st n <;> rfl
  | u :: q, st => by
      rw [commitNba2_cons, lookup_commitNba2 n q, lookup_nbaStep]
      cases SvState.lookup st n with
      | none => rfl
      | some x =>
          simp only [Option.map_some, nbaFold, List.foldl_cons]

/-- Two states with the same names (no repeats) and the same lookups are equal. -/
theorem state_ext : ∀ (s t : SvState), t.map Prod.fst = s.map Prod.fst → (s.map Prod.fst).Nodup →
    (∀ n, SvState.lookup t n = SvState.lookup s n) → t = s
  | [], [], _, _, _ => rfl
  | [], _ :: _, h, _, _ => by simp at h
  | _ :: _, [], h, _, _ => by simp at h
  | (a, x) :: s, (b, y) :: t, hk, hnd, hl => by
      simp only [List.map_cons, List.cons.injEq] at hk
      obtain ⟨rfl, hk⟩ := hk
      have hxy : y = x := by
        have := hl b
        simp [SvState.lookup] at this
        exact this
      subst hxy
      have hnd2 := List.nodup_cons.mp (show (b :: s.map Prod.fst).Nodup from hnd)
      have hnd' := hnd2.2
      have hnot := hnd2.1
      congr 1
      refine state_ext s t hk hnd' fun n => ?_
      by_cases hn : b = n
      · subst hn
        have h1 : SvState.lookup s b = none := by
          rw [SvState.lookup_eq_none_iff]; exact hnot
        have h2 : SvState.lookup t b = none := by
          rw [SvState.lookup_eq_none_iff, hk]; exact hnot
        rw [h1, h2]
      · have := hl n
        simpa [SvState.lookup, hn] using this


theorem lhsUpd_names' {st : SvState} {v : LVec} {t : Lhs2} : ∀ u ∈ lhsUpd st v t, u.1 = lhsName t := by
  cases t with
  | ident n =>
      intro u hu; simp only [lhsUpd] at hu
      split at hu
      · simp only [List.mem_singleton] at hu; subst hu; rfl
      · simp at hu
  | slice n lo w =>
      intro u hu; simp only [lhsUpd] at hu
      split at hu
      · simp only [List.mem_singleton] at hu; subst hu; rfl
      · simp at hu
  | index a i ew => intro u hu; simp [lhsUpd] at hu
  | concat ps => intro u hu; simp [lhsUpd] at hu

theorem combUpd_names' {st : SvState} {t : Lhs2} {e : Expr2} :
    ∀ u ∈ combUpd st (.assign t e), u.1 = lhsName t := by
  intro u hu
  simp only [combUpd] at hu
  split at hu
  · exact lhsUpd_names' u hu
  · simp at hu
  · simp at hu

/-- One run of an assignment to a static window is the commit of its write. -/
theorem runComb_assign {cn : List String} {F : Nat} {st : SvState} {t : Lhs2} {e : Expr2}
    (ht : flatLhs cn t = true) (hs : e.size < F) (hne : combUpd st (.assign t e) ≠ []) :
    runCombProcess2 F st (.assign t e) = .ok (commitNba2 st (combUpd st (.assign t e))) := by
  cases t with
  | ident n =>
      cases hv : evalPure2 st e with
      | ok v =>
          cases hl : SvState.lookup st n with
          | some old =>
              simp [runCombProcess2, resolveLhs2, combUpd, lhsUpd, evalExpr2_eq_evalPure2 hs, hv, hl,
                commitNba2_cons, commitNba2_nil, nbaStep]
          | none => simp [combUpd, lhsUpd, hv, hl] at hne
      | timeout => simp [combUpd, hv] at hne
      | unsupported m => simp [combUpd, hv] at hne
  | slice n lo w =>
      cases hv : evalPure2 st e with
      | ok v =>
          cases hl : SvState.lookup st n with
          | some old =>
              simp [runCombProcess2, resolveLhs2, combUpd, lhsUpd, evalExpr2_eq_evalPure2 hs, hv, hl,
                commitNba2_cons, commitNba2_nil, nbaStep]
          | none => simp [combUpd, lhsUpd, hv, hl] at hne
      | timeout => simp [combUpd, hv] at hne
      | unsupported m => simp [combUpd, hv] at hne
  | index a i ew => simp [flatLhs] at ht
  | concat ps => simp [flatLhs] at ht

/-- An assignment makes the same write on two states of the shape that agree on what it reads. -/
theorem combUpd_agree {cn : List String} {s u S : SvState} (hu : CombSim cn s u) (hS : CombSim cn s S)
    {t : Lhs2} {e : Expr2} (hr : ∀ r ∈ e.reads, SvState.lookup u r.name = SvState.lookup S r.name) :
    combUpd u (.assign t e) = combUpd S (.assign t e) := by
  have hev : evalPure2 u e = evalPure2 S e := by
    refine evalPure2_congr_reads fun r hrm => ?_
    have h := hr r hrm
    cases r with
    | whole n => exact h
    | win n lo w => simp only [ReadWin.agree]; simp only [ReadWin.name] at h; rw [h]
  simp only [combUpd, hev]
  cases evalPure2 S e with
  | ok v => exact (lhsUpd_sim hu v t).trans (lhsUpd_sim hS v t).symm
  | timeout => rfl
  | unsupported m => rfl

/-- A continuous assignment that evaluates on every state with the names `keys`: no unsupported node, every
identifier and the target declared. -/
def wfProc (keys : List String) : Process2 → Bool
  | .assign t e => e.unsupportedFree && (e.idents.all fun x => keys.contains x) && keys.contains (lhsName t)
  | _ => true

theorem lookup_isSome_of_keys {u : SvState} {x : String} (h : (u.map Prod.fst).contains x = true) :
    ∃ v, SvState.lookup u x = some v := by
  have : x ∈ u.map Prod.fst := List.contains_iff_mem.mp h
  exact SvState.exists_lookup_of_mem this

/-- A well-formed assignment to a static window makes its write on every state with the names. -/
theorem combUpd_ne_nil_of_wf {cn : List String} {u : SvState} {t : Lhs2} {e : Expr2}
    (ht : flatLhs cn t = true) (hwf : wfProc (u.map Prod.fst) (.assign t e) = true) :
    combUpd u (.assign t e) ≠ [] := by
  simp only [wfProc, Bool.and_eq_true, List.all_eq_true] at hwf
  obtain ⟨⟨hu, hb⟩, htg⟩ := hwf
  obtain ⟨v, hv⟩ := evalPure2_ok_of_wf hu fun x hx => lookup_isSome_of_keys (hb x hx)
  obtain ⟨old, hold⟩ := lookup_isSome_of_keys htg
  cases t with
  | ident n => simp [combUpd, hv, lhsUpd, show SvState.lookup u n = some old from hold]
  | slice n lo w => simp [combUpd, hv, lhsUpd, show SvState.lookup u n = some old from hold]
  | index a i ew => simp [flatLhs] at ht
  | concat ps => simp [flatLhs] at ht

theorem hok_of_wf {d : Design2} {cn : List String} {rk : String → Nat} {K : Nat} {s : SvState}
    (hrank : ∀ p ∈ d.processes.toList, rankedProc cn rk K p = true)
    (hwf : ∀ p ∈ d.processes.toList, wfProc (s.map Prod.fst) p = true) :
    ∀ u, CombSim cn s u → ∀ p ∈ d.processes.toList, p.isCombPhase = true → combUpd u p ≠ [] := by
  intro u hu p hp hc
  have hr := hrank p hp
  have hw := hwf p hp
  rw [← hu.keys] at hw
  cases p with
  | assign t e =>
      simp only [rankedProc, Bool.and_eq_true] at hr
      exact combUpd_ne_nil_of_wf hr.1 hw
  | alwaysComb b => simp [rankedProc] at hr
  | unsupported k tt => simp [rankedProc] at hr
  | _ => simp [Process2.isCombPhase] at hc

section settle

variable {d : Design2} {cn : List String} {rk : String → Nat} {K : Nat}
  {s S : SvState}

/-- `u` is of the shape of `s` and agrees with `S` on every comb-driven signal of rank below `r`. -/
def Agree (cn : List String) (rk : String → Nat) (s S : SvState) (r : Nat) (u : SvState) : Prop :=
  CombSim cn s u ∧ ∀ n, cn.contains n = true → rk n < r → SvState.lookup u n = SvState.lookup S n

theorem nbaFold_of_names_ne {n : String} {q : NbaQueue2} (h : ∀ u ∈ q, u.1 ≠ n) (x : LVec) :
    nbaFold n q x = x :=
  nbaFold_of_forall_ne h x

theorem map_fold_id {n : String} {q : NbaQueue2} (h : ∀ u ∈ q, u.1 ≠ n) (o : Option LVec) :
    o.map (nbaFold n q) = o := by
  cases o with
  | none => rfl
  | some x => simp [nbaFold_of_forall_ne h x]

theorem pass_aux
    (hrank : ∀ p ∈ d.processes.toList, rankedProc cn rk K p = true)
    (hS : CombSim cn s S)
    (hok : ∀ u, CombSim cn s u → ∀ p ∈ d.processes.toList, p.isCombPhase = true → combUpd u p ≠ [])
    (hfix : ∀ p ∈ d.processes.toList, commitNba2 S (combUpd S p) = S)
    {F : Nat} (hF : K ≤ F) (r : Nat) (t : SvState) :
    ∀ (l done : List Nat) (u : SvState), Agree cn rk s S r u →
      (∀ n, cn.contains n = true → rk n = r →
        SvState.lookup u n = (SvState.lookup t n).map (nbaFold n (done.flatMap (combUpdAt d S)))) →
      ∃ u', combPass2 d F u l = .ok u' ∧ Agree cn rk s S r u' ∧
        ∀ n, cn.contains n = true → rk n = r →
          SvState.lookup u' n = (SvState.lookup t n).map (nbaFold n ((done ++ l).flatMap (combUpdAt d S)))
  | [], done, u, hA, hR => ⟨u, rfl, hA, by simpa using hR⟩
  | idx :: l, done, u, hA, hR => by
      cases hp : d.processes[idx]? with
      | none =>
          have h0 : combUpdAt d S idx = [] := by simp [combUpdAt, hp]
          obtain ⟨u', h1, h2, h3⟩ := pass_aux hrank hS hok hfix hF r t l (done ++ [idx]) u hA
            (fun n hn hr => by rw [hR n hn hr]; simp [List.flatMap_append, h0])
          refine ⟨u', ?_, h2, fun n hn hr => by rw [h3 n hn hr]; simp⟩
          simp only [combPass2, hp, Res.pure_eq, Res.ok_bind]; exact h1
      | some p =>
          have hm : p ∈ d.processes.toList := Array.mem_toList_iff.mpr (Array.mem_of_getElem? hp)
          have hrp := hrank p hm
          have hUS : combUpdAt d S idx = combUpd S p := by simp [combUpdAt, hp]
          cases p with
          | assign tg e =>
              simp only [rankedProc, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true,
                Bool.not_eq_true'] at hrp
              obtain ⟨htg, hsz, hreads⟩ := hrp
              have hsF : e.size < F := by omega
              have hmcn : cn.contains (lhsName tg) = true := by
                cases tg <;> simp_all [flatLhs, lhsName]
              have hrun := runComb_assign htg hsF (hok u hA.1 _ hm rfl)
              -- the write made, and the write of `S`
              have hnU : ∀ x ∈ combUpd u (.assign tg e), x.1 = lhsName tg := combUpd_names'
              have hnS : ∀ x ∈ combUpd S (.assign tg e), x.1 = lhsName tg := combUpd_names'
              have hsim' : CombSim cn s (commitNba2 u (combUpd u (.assign tg e))) :=
                CombSim.commit _ hA.1 fun x hx => by rw [hnU x hx]; exact hmcn
              by_cases hle : rk (lhsName tg) ≤ r
              · have heq : combUpd u (.assign tg e) = combUpd S (.assign tg e) := by
                  refine combUpd_agree hA.1 hS fun x hx => ?_
                  cases hc : cn.contains x.name with
                  | false => rw [hA.1.same _ hc, hS.same _ hc]
                  | true =>
                      have := hreads x hx
                      rw [hc] at this
                      simp at this
                      exact hA.2 _ hc (by omega)
                have hA1 : Agree cn rk s S r (commitNba2 u (combUpd u (.assign tg e))) := by
                  refine ⟨hsim', fun n hn hr => ?_⟩
                  rw [lookup_commitNba2, heq]
                  by_cases hnm : lhsName tg = n
                  · subst hnm
                    rw [hA.2 _ hn hr, ← lookup_commitNba2, hfix _ hm]
                  · rw [hA.2 _ hn hr, map_fold_id (fun x hx => by rw [hnS x hx]; exact hnm)]
                have hR1 : ∀ n, cn.contains n = true → rk n = r →
                    SvState.lookup (commitNba2 u (combUpd u (.assign tg e))) n =
                      (SvState.lookup t n).map (nbaFold n ((done ++ [idx]).flatMap (combUpdAt d S))) := by
                  intro n hn hr
                  rw [lookup_commitNba2, heq, hR n hn hr, Option.map_map]
                  simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, hUS]
                  congr 1; funext x; simp [Function.comp, nbaFold_append]
                obtain ⟨u', h1, h2, h3⟩ := pass_aux hrank hS hok hfix hF r t l (done ++ [idx]) _ hA1 hR1
                refine ⟨u', ?_, h2, fun n hn hr => by rw [h3 n hn hr]; simp⟩
                simp only [combPass2, hp, hrun, Res.ok_bind]; exact h1
              · have hA1 : Agree cn rk s S r (commitNba2 u (combUpd u (.assign tg e))) := by
                  refine ⟨hsim', fun n hn hr => ?_⟩
                  have hnm : lhsName tg ≠ n := fun h => by subst h; omega
                  rw [lookup_commitNba2, map_fold_id (fun x hx => by rw [hnU x hx]; exact hnm), hA.2 _ hn hr]
                have hR1 : ∀ n, cn.contains n = true → rk n = r →
                    SvState.lookup (commitNba2 u (combUpd u (.assign tg e))) n =
                      (SvState.lookup t n).map (nbaFold n ((done ++ [idx]).flatMap (combUpdAt d S))) := by
                  intro n hn hr
                  have hnm : lhsName tg ≠ n := fun h => by subst h; omega
                  rw [lookup_commitNba2, map_fold_id (fun x hx => by rw [hnU x hx]; exact hnm), hR n hn hr]
                  simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, hUS]
                  congr 1; funext x
                  rw [nbaFold_append, nbaFold_of_forall_ne (q := combUpd S (.assign tg e))
                    (fun y hy => by rw [hnS y hy]; exact hnm)]
                obtain ⟨u', h1, h2, h3⟩ := pass_aux hrank hS hok hfix hF r t l (done ++ [idx]) _ hA1 hR1
                refine ⟨u', ?_, h2, fun n hn hr => by rw [h3 n hn hr]; simp⟩
                simp only [combPass2, hp, hrun, Res.ok_bind]; exact h1
          | alwaysFF c b =>
              have h0 : combUpd S (.alwaysFF c b) = [] := rfl
              obtain ⟨u', h1, h2, h3⟩ := pass_aux hrank hS hok hfix hF r t l (done ++ [idx]) u hA
                (fun n hn hr => by rw [hR n hn hr]; simp [List.flatMap_append, hUS, h0])
              refine ⟨u', ?_, h2, fun n hn hr => by rw [h3 n hn hr]; simp⟩
              simp only [combPass2, hp, runCombProcess2, Res.ok_bind]; exact h1
          | alwaysPlain c b =>
              have h0 : combUpd S (.alwaysPlain c b) = [] := rfl
              obtain ⟨u', h1, h2, h3⟩ := pass_aux hrank hS hok hfix hF r t l (done ++ [idx]) u hA
                (fun n hn hr => by rw [hR n hn hr]; simp [List.flatMap_append, hUS, h0])
              refine ⟨u', ?_, h2, fun n hn hr => by rw [h3 n hn hr]; simp⟩
              simp only [combPass2, hp, runCombProcess2, Res.ok_bind]; exact h1
          | alwaysFFR c rs b hi =>
              have h0 : combUpd S (.alwaysFFR c rs b hi) = [] := rfl
              obtain ⟨u', h1, h2, h3⟩ := pass_aux hrank hS hok hfix hF r t l (done ++ [idx]) u hA
                (fun n hn hr => by rw [hR n hn hr]; simp [List.flatMap_append, hUS, h0])
              refine ⟨u', ?_, h2, fun n hn hr => by rw [h3 n hn hr]; simp⟩
              simp only [combPass2, hp, runCombProcess2, Res.ok_bind]; exact h1
          | alwaysComb b => simp [rankedProc] at hrp
          | unsupported k tt => simp [rankedProc] at hrp

/-- The writes of `S`'s comb part, in process order. -/
def QS (d : Design2) (S : SvState) : NbaQueue2 := d.processes.toList.flatMap (combUpd S)

/-- **One settle pass, in any order, raises the agreement by one rank.** -/
theorem pass_agree
    (hrank : ∀ p ∈ d.processes.toList, rankedProc cn rk K p = true)
    (hdw : (d.processes.toList.flatMap Process2.drvWins).Pairwise fun a b => a.overlaps b = false)
    (hS : CombSim cn s S)
    (hok : ∀ u, CombSim cn s u → ∀ p ∈ d.processes.toList, p.isCombPhase = true → combUpd u p ≠ [])
    (hfix : ∀ p ∈ d.processes.toList, commitNba2 S (combUpd S p) = S)
    (hcov : ∀ n, cn.contains n = true → ∀ x y, SvState.lookup S n = some y → x.width = y.width →
      nbaFold n (QS d S) x = y)
    {F : Nat} (hF : K ≤ F) (r : Nat) {t : SvState} (ht : Agree cn rk s S r t) (hnd : (t.map Prod.fst).Nodup)
    {l : List Nat} (hl : l.Perm d.combIndices) :
    ∃ t', combPass2 d F t l = .ok t' ∧ Agree cn rk s S (r + 1) t' := by
  obtain ⟨u', h1, h2, h3⟩ := pass_aux hrank hS hok hfix hF r t l [] t ht
    (fun n _ _ => by cases SvState.lookup t n <;> rfl)
  refine ⟨u', h1, h2.1, fun n hn hr => ?_⟩
  rcases Nat.lt_or_ge (rk n) r with hlt | hge
  · exact h2.2 n hn hlt
  · have hreq : rk n = r := by omega
    rw [h3 n hn hreq, List.nil_append, ← lookup_commitNba2,
      commitNba2_perm (combUpdAt_disj hdw S) hl (hl.nodup_iff.mpr (List.nodup_range.filter _)) hnd,
      flatMap_combUpdAt_all, lookup_commitNba2]
    have hw1 := ht.1.width n
    have hw2 := hS.width n
    cases hy : SvState.lookup S n with
    | none =>
        rw [hy] at hw2
        cases hx : SvState.lookup t n with
        | none => rfl
        | some x => rw [hx, ← hw2] at hw1; simp at hw1
    | some y =>
        rw [hy] at hw2
        cases hx : SvState.lookup t n with
        | none => rw [hx, ← hw2] at hw1; simp at hw1
        | some x =>
            rw [hx, ← hw2] at hw1
            simp only [Option.map_some, Option.some.injEq] at hw1 ⊢
            exact hcov n hn x y hy hw1

/-- A state agreeing with `S` on every rank is `S`. -/
theorem agree_eq (hS : CombSim cn s S) (hnd : (s.map Prod.fst).Nodup) {L : Nat}
    (hL : ∀ n, cn.contains n = true → rk n < L) {u : SvState} (hu : Agree cn rk s S L u) : u = S := by
  refine state_ext S u (hu.1.keys.trans hS.keys.symm) (hS.keys ▸ hnd) fun n => ?_
  cases hc : cn.contains n with
  | true => exact hu.2 n hc (hL n hc)
  | false => rw [hu.1.same n hc, hS.same n hc]

/-- **The comb settle of a ranked comb part, under every schedule**: from any state of the shape of `s`, the
settle ends at `S` (at most `L + 1` passes). -/
theorem settle_ranked
    (hrank : ∀ p ∈ d.processes.toList, rankedProc cn rk K p = true)
    (hdw : (d.processes.toList.flatMap Process2.drvWins).Pairwise fun a b => a.overlaps b = false)
    (hS : CombSim cn s S) (hnd : (s.map Prod.fst).Nodup)
    (hok : ∀ u, CombSim cn s u → ∀ p ∈ d.processes.toList, p.isCombPhase = true → combUpd u p ≠ [])
    (hfix : ∀ p ∈ d.processes.toList, commitNba2 S (combUpd S p) = S)
    (hcov : ∀ n, cn.contains n = true → ∀ x y, SvState.lookup S n = some y → x.width = y.width →
      nbaFold n (QS d S) x = y)
    {L : Nat} (hL : ∀ n, cn.contains n = true → rk n < L)
    (σ : ScheduleOracle) {F : Nat} (hF : K + L + 2 ≤ F) {t : SvState} (ht : CombSim cn s t) (k : Nat) :
    ∃ k', combSettle2 d σ F t k = .ok (S, k') := by
  have hndu : ∀ u : SvState, CombSim cn s u → (u.map Prod.fst).Nodup := fun u hu => hu.keys ▸ hnd
  -- a pass that leaves the state keeps raising the agreement
  have hfixA : ∀ (f : Nat) (l : List Nat), K ≤ f → l.Perm d.combIndices → ∀ (u : SvState),
      combPass2 d f u l = .ok u → ∀ n m, Agree cn rk s S m u → Agree cn rk s S (m + n) u := by
    intro f l hf hl u hu n
    induction n with
    | zero => intro m h; simpa using h
    | succ n ih =>
        intro m h
        obtain ⟨t', h1, h2⟩ := pass_agree hrank hdw hS hok hfix hcov hf (m + n) (ih m h) (hndu u (ih m h).1) hl
        rw [hu] at h1; injection h1 with h1; subst h1
        simpa [Nat.add_assoc] using h2
  have main : ∀ (n : Nat) (m f j : Nat) (u : SvState), m + n = L → K + n + 2 ≤ f → Agree cn rk s S m u →
      ∃ k', combSettle2 d σ f u j = .ok (S, k') := by
    intro n
    induction n with
    | zero =>
        intro m f j u hm hf hu
        obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
        have hl := σ.choose_perm j d.combIndices
        obtain ⟨t', h1, h2⟩ := pass_agree hrank hdw hS hok hfix hcov (by omega : K ≤ f') m hu (hndu u hu.1) hl
        have hu' : u = S := agree_eq hS hnd hL (by rw [show L = m by omega]; exact hu)
        have ht' : t' = S := agree_eq hS hnd (L := m + 1) (fun n hn => by have := hL n hn; omega) h2
        subst hu' ht'
        rw [combSettle2.eq_2, h1]
        simp only [Res.ok_bind, beq_self_eq_true, ↓reduceIte]
        exact ⟨_, rfl⟩
    | succ n ih =>
        intro m f j u hm hf hu
        obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
        have hl := σ.choose_perm j d.combIndices
        obtain ⟨t', h1, h2⟩ := pass_agree hrank hdw hS hok hfix hcov (by omega : K ≤ f') m hu (hndu u hu.1) hl
        rw [combSettle2.eq_2, h1]
        simp only [Res.ok_bind]
        by_cases hb : (t' == u) = true
        · have he : t' = u := eq_of_beq hb
          subst he
          simp only [hb, ↓reduceIte]
          have hall := hfixA f' _ (by omega) hl t' h1 (n + 1) m hu
          have hS' : t' = S := agree_eq hS hnd hL (by rw [show L = m + (n + 1) by omega]; exact hall)
          rw [hS']
          exact ⟨_, rfl⟩
        · simp only [hb]
          exact ih (m + 1) f' (j + 1) t' (by omega) (by omega) h2
  exact main L 0 F k t (by omega) (by omega) ⟨ht, fun n _ h => absurd h (Nat.not_lt_zero _)⟩

end settle


/-! ## The settled state, layer by layer -/

/-- The rank of a continuous assignment (its target's rank). -/
def procRank (rk : String → Nat) : Process2 → Option Nat
  | .assign t _ => some (rk (lhsName t))
  | _ => none

/-- The writes of the comb processes of rank `r`, computed on `st`. -/
def layerQ (d : Design2) (rk : String → Nat) (r : Nat) (st : SvState) : NbaQueue2 :=
  d.processes.toList.flatMap fun p => if procRank rk p = some r then combUpd st p else []

/-- The state after the layers below `r` are settled: each layer's writes computed on the layers below. -/
def layer (d : Design2) (rk : String → Nat) (s : SvState) : Nat → SvState
  | 0 => s
  | r + 1 => commitNba2 (layer d rk s r) (layerQ d rk r (layer d rk s r))

/-- An assignment's window lies inside its signal (`s` gives the widths). -/
def inRange (s : SvState) : Process2 → Bool
  | .assign (.slice n lo w) _ =>
      match SvState.lookup s n with
      | some x => decide (lo + w ≤ x.width)
      | none => true
  | _ => true

theorem flatMap_sublist {α β : Type} {f g : α → List β} (h : ∀ a, (g a).Sublist (f a)) :
    ∀ l : List α, (l.flatMap g).Sublist (l.flatMap f)
  | [] => List.Sublist.slnil
  | a :: l => by simp only [List.flatMap_cons]; exact (h a).append (flatMap_sublist h l)

section layers

variable {d : Design2} {cn : List String} {rk : String → Nat} {K : Nat} {s : SvState}

theorem layerQ_names (hrank : ∀ p ∈ d.processes.toList, rankedProc cn rk K p = true) (r : Nat) (st : SvState) :
    ∀ u ∈ layerQ d rk r st, cn.contains u.1 = true ∧ rk u.1 = r := by
  intro u hu
  simp only [layerQ, List.mem_flatMap] at hu
  obtain ⟨p, hp, hu⟩ := hu
  have hr := hrank p hp
  split at hu
  · rename_i hpr
    cases p with
    | assign t e =>
        have hn := combUpd_names' u hu
        simp only [procRank, Option.some.injEq] at hpr
        simp only [rankedProc, Bool.and_eq_true] at hr
        refine ⟨?_, by rw [hn]; exact hpr⟩
        rw [hn]; cases t <;> simp_all [flatLhs, lhsName]
    | _ => simp [procRank] at hpr
  · simp at hu

theorem layerQ_pairwise (hdw : (d.processes.toList.flatMap Process2.drvWins).Pairwise fun a b => a.overlaps b = false)
    (r : Nat) (st : SvState) : (layerQ d rk r st).Pairwise NbaDisj :=
  (combQ_pairwise hdw st).sublist (flatMap_sublist (fun p => by split <;> simp) _)

theorem layer_sim (hrank : ∀ p ∈ d.processes.toList, rankedProc cn rk K p = true) :
    ∀ r, CombSim cn s (layer d rk s r)
  | 0 => CombSim.refl cn s
  | r + 1 => CombSim.commit _ (layer_sim hrank r) fun u hu => (layerQ_names hrank r _ u hu).1

/-- A layer leaves every signal of lower rank. -/
theorem layer_lookup_low (hrank : ∀ p ∈ d.processes.toList, rankedProc cn rk K p = true) {n : String} {r : Nat}
    (hn : rk n < r) : ∀ r', r ≤ r' → SvState.lookup (layer d rk s r') n = SvState.lookup (layer d rk s r) n := by
  intro r' hr'
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hr'
  induction c with
  | zero => rfl
  | succ c ih =>
      rw [← Nat.add_assoc]
      simp only [layer]
      rw [lookup_commitNba2_of_not_mem _ _ fun u hu => by
        have := (layerQ_names hrank (r + c) _ u hu).2
        intro h; subst h; omega]
      exact ih (by omega)

/-- On a layer above its own, an assignment makes the write it made on its own layer. -/
theorem combUpd_layer (hrank : ∀ p ∈ d.processes.toList, rankedProc cn rk K p = true)
    {tg : Lhs2} {e : Expr2} (hp : Process2.assign tg e ∈ d.processes.toList) {L : Nat} (hL : rk (lhsName tg) ≤ L) :
    combUpd (layer d rk s L) (.assign tg e) = combUpd (layer d rk s (rk (lhsName tg))) (.assign tg e) := by
  have hr := hrank _ hp
  simp only [rankedProc, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true,
    Bool.not_eq_true'] at hr
  refine combUpd_agree (layer_sim hrank L) (layer_sim hrank _) fun x hx => ?_
  cases hc : cn.contains x.name with
  | false => rw [(layer_sim hrank L).same _ hc, (layer_sim hrank _).same _ hc]
  | true =>
      have h := hr.2.2 x hx
      rw [hc] at h; simp at h
      exact layer_lookup_low hrank h L hL

/-- The write of an in-range assignment fits its signal. -/
theorem combUpd_inRange {st : SvState} (hst : CombSim cn s st) {p : Process2} (hin : inRange s p = true) :
    ∀ u ∈ combUpd st p, ∃ x, SvState.lookup st u.1 = some x ∧ u.2.1 + u.2.2.width ≤ x.width := by
  intro u hu
  cases p with
  | assign t e =>
      simp only [combUpd] at hu
      split at hu
      · cases t with
        | ident n =>
            simp only [lhsUpd] at hu
            split at hu
            · rename_i old hl
              simp only [List.mem_singleton] at hu; subst hu
              exact ⟨old, hl, by simp⟩
            · simp at hu
        | slice n lo w =>
            simp only [lhsUpd] at hu
            split at hu
            · rename_i old hl
              simp only [List.mem_singleton] at hu; subst hu
              refine ⟨old, hl, ?_⟩
              have hw := hst.width n
              rw [hl] at hw
              simp only [inRange] at hin
              cases hs : SvState.lookup s n with
              | none => rw [hs] at hw; simp at hw
              | some x =>
                  rw [hs] at hw hin
                  simp only [Option.map_some, Option.some.injEq] at hw
                  simp only [decide_eq_true_eq] at hin
                  simp [LVec.width_resizeU]; omega
            · simp at hu
        | index a i ew => simp [lhsUpd] at hu
        | concat ps => simp [lhsUpd] at hu
      · simp at hu
      · simp at hu
  | _ => simp [combUpd] at hu

/-- Committing a write that a state already holds leaves it. -/
theorem commit_held {st : SvState} : ∀ (q : NbaQueue2), (∀ u ∈ q, nbaStep st u = st) → commitNba2 st q = st
  | [], _ => rfl
  | u :: q, h => by
      rw [commitNba2_cons, h u List.mem_cons_self]
      exact commit_held q fun u' hu' => h u' (List.mem_cons_of_mem _ hu')

/-- **The settled state is a fixpoint of every comb process.** -/
theorem layer_fix (hrank : ∀ p ∈ d.processes.toList, rankedProc cn rk K p = true)
    (hdw : (d.processes.toList.flatMap Process2.drvWins).Pairwise fun a b => a.overlaps b = false)
    (hinr : ∀ p ∈ d.processes.toList, inRange s p = true)
    {L : Nat} (hL : ∀ n, cn.contains n = true → rk n < L) :
    ∀ p ∈ d.processes.toList, commitNba2 (layer d rk s L) (combUpd (layer d rk s L) p) = layer d rk s L := by
  intro p hp
  cases p with
  | assign tg e =>
      have hr := hrank _ hp
      simp only [rankedProc, Bool.and_eq_true] at hr
      have hmcn : cn.contains (lhsName tg) = true := by cases tg <;> simp_all [flatLhs, lhsName]
      have hrL := hL _ hmcn
      rw [combUpd_layer hrank hp (by omega)]
      refine commit_held _ fun u hu => ?_
      obtain ⟨r, hrdef⟩ : ∃ r, rk (lhsName tg) = r := ⟨_, rfl⟩
      rw [hrdef] at hu hrL
      have hun : u.1 = lhsName tg := combUpd_names' u hu
      have huQ : u ∈ layerQ d rk r (layer d rk s r) := by
        simp only [layerQ, List.mem_flatMap]
        exact ⟨_, hp, by simp [procRank, hrdef, hu]⟩
      obtain ⟨x0, hx0, hfit⟩ := combUpd_inRange (layer_sim hrank r) (hinr _ hp) u hu
      have hlow : SvState.lookup (layer d rk s L) u.1 = SvState.lookup (layer d rk s (r + 1)) u.1 :=
        layer_lookup_low hrank (by rw [hun, hrdef]; omega) L (by omega)
      have hX : SvState.lookup (layer d rk s L) u.1 = some (nbaFold u.1 (layerQ d rk r (layer d rk s r)) x0) := by
        rw [hlow]; simp only [layer]; rw [lookup_commitNba2, hx0]; rfl
      obtain ⟨m, lo, v⟩ := u
      have hext := extract_nbaFold_of_mem (layerQ_pairwise hdw r _) huQ hfit
      unfold nbaStep
      simp only at hX hext ⊢
      rw [hX]
      simp only
      rw [← hext, LVec.insertAt_extract_self, SvState.set_of_lookup hX]
  | _ => rfl

end layers


/-! ## Coverage: every comb-driven signal is written row by row, so the settled state is the only fixpoint -/

section cover

variable {d : Design2} {cn : List String} {rk : String → Nat} {K : Nat} {s : SvState}

theorem nbaFold_width (n : String) : ∀ (q : NbaQueue2) (x : LVec), (nbaFold n q x).width = x.width
  | [], _ => rfl
  | u :: q, x => by rw [nbaFold_cons, nbaFold_width n q]; split <;> simp

theorem eq_of_chunks {E n : Nat} {u v : LVec} (hu : u.width = n * E) (hv : v.width = n * E)
    (h : ∀ r, r < n → u.extract (r * E) E = v.extract (r * E) E) : u = v := by
  refine LVec.eq_of_extract_one (hu.trans hv.symm) fun i hi => ?_
  rw [hu] at hi
  have hE : 0 < E := Nat.pos_of_ne_zero fun h0 => by subst h0; simp at hi
  have hr : i / E < n := (Nat.div_lt_iff_lt_mul hE).mpr hi
  have hd : i / E * E + i % E = i := by rw [Nat.mul_comm]; exact Nat.div_add_mod i E
  have hm : i % E + 1 ≤ E := Nat.mod_lt i hE
  have h1 := congrArg (fun x : LVec => x.extract (i % E) 1) (h _ hr)
  simp only [LVec.extract_extract _ hm, hd] at h1
  exact h1

theorem sublist_flatMap_of_mem {α β : Type} {f : α → List β} {a : α} :
    ∀ {l : List α}, a ∈ l → (f a).Sublist (l.flatMap f)
  | b :: l, h => by
    rcases List.mem_cons.mp h with rfl | h
    · simp only [List.flatMap_cons]; exact List.sublist_append_left _ _
    · simp only [List.flatMap_cons]; exact (sublist_flatMap_of_mem h).trans (List.sublist_append_right _ _)

/-- The settled state holds every write of the comb part. -/
theorem layer_holds (hrank : ∀ p ∈ d.processes.toList, rankedProc cn rk K p = true)
    (hdw : (d.processes.toList.flatMap Process2.drvWins).Pairwise fun a b => a.overlaps b = false)
    (hinr : ∀ p ∈ d.processes.toList, inRange s p = true)
    {L : Nat} (hL : ∀ n, cn.contains n = true → rk n < L) :
    ∀ u ∈ QS d (layer d rk s L), ∃ y, SvState.lookup (layer d rk s L) u.1 = some y ∧
      u.2.1 + u.2.2.width ≤ y.width ∧ y.extract u.2.1 u.2.2.width = u.2.2 := by
  intro u hu
  obtain ⟨p, hp, hu⟩ := List.mem_flatMap.mp hu
  have hfix := layer_fix hrank hdw hinr hL p hp
  obtain ⟨y, hy, hfit⟩ := combUpd_inRange (layer_sim hrank L) (hinr p hp) u hu
  refine ⟨y, hy, hfit, ?_⟩
  have h1 := congrArg (fun st => SvState.lookup st u.1) hfix
  simp only [lookup_commitNba2, hy, Option.map_some, Option.some.injEq] at h1
  have hpw : (combUpd (layer d rk s L) p).Pairwise NbaDisj :=
    (combQ_pairwise hdw _).sublist (sublist_flatMap_of_mem hp)
  obtain ⟨m, lo, v⟩ := u
  have := extract_nbaFold_of_mem hpw hu hfit
  simp only at h1 this ⊢
  rw [h1] at this; exact this

theorem layer_cov (hrank : ∀ p ∈ d.processes.toList, rankedProc cn rk K p = true)
    (hdw : (d.processes.toList.flatMap Process2.drvWins).Pairwise fun a b => a.overlaps b = false)
    (hinr : ∀ p ∈ d.processes.toList, inRange s p = true)
    {L : Nat} (hL : ∀ n, cn.contains n = true → rk n < L)
    (hrows : ∀ n, cn.contains n = true → ∀ y, SvState.lookup (layer d rk s L) n = some y →
      ∃ E R, y.width = R * E ∧ ∀ r, r < R → ∃ v, (n, r * E, v) ∈ QS d (layer d rk s L) ∧ v.width = E) :
    ∀ n, cn.contains n = true → ∀ x y, SvState.lookup (layer d rk s L) n = some y → x.width = y.width →
      nbaFold n (QS d (layer d rk s L)) x = y := by
  intro n hn x y hy hxy
  obtain ⟨E, R, hyw, hr⟩ := hrows n hn y hy
  refine eq_of_chunks (n := R) (E := E) (by rw [nbaFold_width, hxy, hyw]) hyw fun r hrR => ?_
  obtain ⟨v, hv, hvw⟩ := hr r hrR
  obtain ⟨y', hy', hfit, hext⟩ := layer_holds hrank hdw hinr hL _ hv
  simp only at hy' hfit hext
  rw [hy] at hy'; injection hy' with hy'; subst hy'
  have hpw := combQ_pairwise hdw (layer d rk s L)
  have := extract_nbaFold_of_mem hpw hv (x := x) (by rw [hxy]; exact hfit)
  rw [hvw] at this hext; exact this.trans hext.symm

theorem qs_of_slice {st : SvState} {n : String} {lo w : Nat} {e : Expr2}
    (hp : Process2.assign (.slice n lo w) e ∈ d.processes.toList)
    (hwf : wfProc (st.map Prod.fst) (.assign (.slice n lo w) e) = true) :
    ∃ v, (n, lo, v) ∈ QS d st ∧ v.width = w := by
  simp only [wfProc, Bool.and_eq_true, List.all_eq_true] at hwf
  obtain ⟨⟨hu, hb⟩, htg⟩ := hwf
  obtain ⟨v, hv⟩ := evalPure2_ok_of_wf hu fun x hx => lookup_isSome_of_keys (hb x hx)
  obtain ⟨old, hold⟩ := lookup_isSome_of_keys htg
  refine ⟨v.resizeU w, List.mem_flatMap.mpr ⟨_, hp, ?_⟩, by simp [LVec.width_resizeU]⟩
  simp [combUpd, hv, lhsUpd, show SvState.lookup st n = some old from hold]

theorem qs_of_ident {st : SvState} {n : String} {e : Expr2} {old : LVec}
    (hp : Process2.assign (.ident n) e ∈ d.processes.toList)
    (hwf : wfProc (st.map Prod.fst) (.assign (.ident n) e) = true) (hold : SvState.lookup st n = some old) :
    ∃ v, (n, 0, v) ∈ QS d st ∧ v.width = old.width := by
  simp only [wfProc, Bool.and_eq_true, List.all_eq_true] at hwf
  obtain ⟨⟨hu, hb⟩, -⟩ := hwf
  obtain ⟨v, hv⟩ := evalPure2_ok_of_wf hu fun x hx => lookup_isSome_of_keys (hb x hx)
  refine ⟨v.resizeU old.width, List.mem_flatMap.mpr ⟨_, hp, ?_⟩, by simp [LVec.width_resizeU]⟩
  simp [combUpd, hv, lhsUpd, hold]

/-- **The comb settle of a layered comb part**: from any state of the shape of `s`, under every schedule, the
settle ends at the layered state `layer d rk s L`. -/
theorem settle_layered
    (hrank : ∀ p ∈ d.processes.toList, rankedProc cn rk K p = true)
    (hdw : (d.processes.toList.flatMap Process2.drvWins).Pairwise fun a b => a.overlaps b = false)
    (hinr : ∀ p ∈ d.processes.toList, inRange s p = true)
    (hwf : ∀ p ∈ d.processes.toList, wfProc (s.map Prod.fst) p = true)
    (hnd : (s.map Prod.fst).Nodup)
    {L : Nat} (hL : ∀ n, cn.contains n = true → rk n < L)
    (hrows : ∀ n, cn.contains n = true → ∀ y, SvState.lookup s n = some y →
      ∃ E R, y.width = R * E ∧ ∀ r, r < R →
        (∃ e, Process2.assign (.slice n (r * E) E) e ∈ d.processes.toList) ∨
        (R = 1 ∧ r = 0 ∧ ∃ e, Process2.assign (.ident n) e ∈ d.processes.toList))
    (σ : ScheduleOracle) {F : Nat} (hF : K + L + 2 ≤ F) {t : SvState} (ht : CombSim cn s t) (k : Nat) :
    ∃ k', combSettle2 d σ F t k = .ok (layer d rk s L, k') := by
  have hS := layer_sim (s := s) hrank L
  have hkeys : (layer d rk s L).map Prod.fst = s.map Prod.fst := hS.keys
  refine settle_ranked hrank hdw hS hnd (hok_of_wf hrank hwf) (layer_fix hrank hdw hinr hL)
    (layer_cov hrank hdw hinr hL ?_) hL σ hF ht k
  intro n hn y hy
  have hw := hS.width n
  rw [hy] at hw
  obtain ⟨y0, hy0, hyw⟩ : ∃ y0, SvState.lookup s n = some y0 ∧ y.width = y0.width := by
    cases h : SvState.lookup s n with
    | none => rw [h] at hw; simp at hw
    | some y0 => rw [h] at hw; simp only [Option.map_some, Option.some.injEq] at hw; exact ⟨y0, rfl, hw⟩
  obtain ⟨E, R, hE, hr⟩ := hrows n hn y0 hy0
  refine ⟨E, R, hyw.trans hE, fun r hrR => ?_⟩
  rcases hr r hrR with ⟨e, hp⟩ | ⟨rfl, rfl, e, hp⟩
  · exact qs_of_slice hp (hkeys ▸ hwf _ hp)
  · obtain ⟨v, hv, hvw⟩ := qs_of_ident hp (hkeys ▸ hwf _ hp) hy
    refine ⟨v, by simpa using hv, ?_⟩
    rw [hvw, hyw, hE, Nat.one_mul]

/-- A fixpoint holds every write of the comb part. -/
theorem holds_of_fix {S : SvState}
    (hdw : (d.processes.toList.flatMap Process2.drvWins).Pairwise fun a b => a.overlaps b = false)
    (hS : CombSim cn s S) (hinr : ∀ p ∈ d.processes.toList, inRange s p = true)
    (hfix : ∀ p ∈ d.processes.toList, commitNba2 S (combUpd S p) = S) :
    ∀ u ∈ QS d S, ∃ y, SvState.lookup S u.1 = some y ∧
      u.2.1 + u.2.2.width ≤ y.width ∧ y.extract u.2.1 u.2.2.width = u.2.2 := by
  intro u hu
  obtain ⟨p, hp, hu⟩ := List.mem_flatMap.mp hu
  have hfx := hfix p hp
  obtain ⟨y, hy, hfit⟩ := combUpd_inRange hS (hinr p hp) u hu
  refine ⟨y, hy, hfit, ?_⟩
  have h1 := congrArg (fun st => SvState.lookup st u.1) hfx
  simp only [lookup_commitNba2, hy, Option.map_some, Option.some.injEq] at h1
  have hpw : (combUpd S p).Pairwise NbaDisj := (combQ_pairwise hdw _).sublist (sublist_flatMap_of_mem hp)
  obtain ⟨m, lo, v⟩ := u
  have := extract_nbaFold_of_mem hpw hu hfit
  simp only at h1 this ⊢
  rw [h1] at this; exact this

/-- **The comb settle to a given fixpoint**: a fixpoint `S` of a ranked comb part whose signals are written row by
row is where the settle ends, from any state of the shape of `s`, under every schedule. -/
theorem settle_fix {S : SvState}
    (hrank : ∀ p ∈ d.processes.toList, rankedProc cn rk K p = true)
    (hdw : (d.processes.toList.flatMap Process2.drvWins).Pairwise fun a b => a.overlaps b = false)
    (hinr : ∀ p ∈ d.processes.toList, inRange s p = true)
    (hwf : ∀ p ∈ d.processes.toList, wfProc (s.map Prod.fst) p = true)
    (hnd : (s.map Prod.fst).Nodup)
    {L : Nat} (hL : ∀ n, cn.contains n = true → rk n < L)
    (hrows : ∀ n, cn.contains n = true → ∀ y, SvState.lookup s n = some y →
      ∃ E R, y.width = R * E ∧ ∀ r, r < R →
        (∃ e, Process2.assign (.slice n (r * E) E) e ∈ d.processes.toList) ∨
        (R = 1 ∧ r = 0 ∧ ∃ e, Process2.assign (.ident n) e ∈ d.processes.toList))
    (hS : CombSim cn s S) (hfix : ∀ p ∈ d.processes.toList, commitNba2 S (combUpd S p) = S)
    (σ : ScheduleOracle) {F : Nat} (hF : K + L + 2 ≤ F) {t : SvState} (ht : CombSim cn s t) (k : Nat) :
    ∃ k', combSettle2 d σ F t k = .ok (S, k') := by
  have hkeys : S.map Prod.fst = s.map Prod.fst := hS.keys
  refine settle_ranked hrank hdw hS hnd (hok_of_wf hrank hwf) hfix ?_ hL σ hF ht k
  intro n hn x y hy hxy
  have hw := hS.width n
  rw [hy] at hw
  obtain ⟨y0, hy0, hyw⟩ : ∃ y0, SvState.lookup s n = some y0 ∧ y.width = y0.width := by
    cases h : SvState.lookup s n with
    | none => rw [h] at hw; simp at hw
    | some y0 => rw [h] at hw; simp only [Option.map_some, Option.some.injEq] at hw; exact ⟨y0, rfl, hw⟩
  obtain ⟨E, R, hE, hr⟩ := hrows n hn y0 hy0
  refine eq_of_chunks (n := R) (E := E) (by rw [nbaFold_width, hxy, hyw, hE]) (hyw.trans hE) fun r hrR => ?_
  obtain ⟨v, hv, hvw⟩ : ∃ v, (n, r * E, v) ∈ QS d S ∧ v.width = E := by
    rcases hr r hrR with ⟨e, hp⟩ | ⟨rfl, rfl, e, hp⟩
    · exact qs_of_slice hp (hkeys ▸ hwf _ hp)
    · obtain ⟨v, hv, hvw⟩ := qs_of_ident hp (hkeys ▸ hwf _ hp) hy
      exact ⟨v, by simpa using hv, by rw [hvw, hyw, hE, Nat.one_mul]⟩
  obtain ⟨y', hy', hfit, hext⟩ := holds_of_fix hdw hS hinr hfix _ hv
  simp only at hy' hfit hext
  rw [hy] at hy'; injection hy' with hy'; subst hy'
  have := extract_nbaFold_of_mem (combQ_pairwise hdw S) hv (x := x) (by rw [hxy]; exact hfit)
  rw [hvw] at this hext; exact this.trans hext.symm

theorem inRange_slice {s : SvState} {p : Process2} {n : String} {lo w : Nat} {e : Expr2} {x : LVec}
    (hp : p = .assign (.slice n lo w) e) (h : SvState.lookup s n = some x) (hf : lo + w ≤ x.width) :
    inRange s p = true := by
  subst hp
  show (match SvState.lookup s n with | some x => decide (lo + w ≤ x.width) | none => true) = true
  rw [h]; exact decide_eq_true hf

end cover

end Ranked
end

/-! ===== State ===== -/
section
open LeanModels.Sv SvGolf SvGolf.Cycle

namespace Submission

/-! The state of `mmD`: inputs, registers, wires, in declaration order. -/

structure MIns where
  ck : LVec
  r : LVec
  s : LVec
  a : LVec
  b : LVec
deriving DecidableEq

structure MRegs where
  dn : LVec
  c : LVec
  k : LVec
  bz : LVec
  dr : LVec
  ash : LVec
  bsh : LVec
  r0 : LVec
  r1 : LVec
deriving DecidableEq

structure MWires where
  sa : LVec
  sb : LVec
  t0 : LVec
  u1 : LVec
  v1 : LVec
  t2 : LVec
  t1 : LVec
  u2 : LVec
  v2 : LVec
  t3 : LVec
  u3 : LVec
  v3 : LVec
  t4 : LVec
  u4 : LVec
  v4 : LVec
  sm : LVec
deriving DecidableEq

def MS (ins : MIns) (reg : MRegs) (w : MWires) : SvState :=
  [("clk", ins.ck), ("rst", ins.r), ("start", ins.s), ("A", ins.a), ("B", ins.b),
   ("done", reg.dn), ("C", reg.c), ("k", reg.k), ("busy", reg.bz), ("drain", reg.dr),
   ("a_sh", reg.ash), ("sa", w.sa), ("b_sh", reg.bsh), ("sb", w.sb),
   ("t0", w.t0), ("u1", w.u1), ("v1", w.v1), ("t2", w.t2), ("t1", w.t1),
   ("u2", w.u2), ("v2", w.v2), ("t3", w.t3), ("u3", w.u3), ("v3", w.v3), ("t4", w.t4),
   ("u4", w.u4), ("v4", w.v4), ("r0", reg.r0), ("r1", reg.r1), ("sm", w.sm)]

section lookups
variable (ins : MIns) (reg : MRegs) (w : MWires)
@[simp] theorem MS_clk : (MS ins reg w).lookup "clk" = some ins.ck := rfl
@[simp] theorem MS_rst : (MS ins reg w).lookup "rst" = some ins.r := rfl
@[simp] theorem MS_start : (MS ins reg w).lookup "start" = some ins.s := rfl
@[simp] theorem MS_A : (MS ins reg w).lookup "A" = some ins.a := rfl
@[simp] theorem MS_B : (MS ins reg w).lookup "B" = some ins.b := rfl
@[simp] theorem MS_done : (MS ins reg w).lookup "done" = some reg.dn := rfl
@[simp] theorem MS_C : (MS ins reg w).lookup "C" = some reg.c := rfl
@[simp] theorem MS_k : (MS ins reg w).lookup "k" = some reg.k := rfl
@[simp] theorem MS_busy : (MS ins reg w).lookup "busy" = some reg.bz := rfl
@[simp] theorem MS_drain : (MS ins reg w).lookup "drain" = some reg.dr := rfl
@[simp] theorem MS_a_sh : (MS ins reg w).lookup "a_sh" = some reg.ash := rfl
@[simp] theorem MS_sa : (MS ins reg w).lookup "sa" = some w.sa := rfl
@[simp] theorem MS_b_sh : (MS ins reg w).lookup "b_sh" = some reg.bsh := rfl
@[simp] theorem MS_sb : (MS ins reg w).lookup "sb" = some w.sb := rfl
@[simp] theorem MS_t0 : (MS ins reg w).lookup "t0" = some w.t0 := rfl
@[simp] theorem MS_u1 : (MS ins reg w).lookup "u1" = some w.u1 := rfl
@[simp] theorem MS_v1 : (MS ins reg w).lookup "v1" = some w.v1 := rfl
@[simp] theorem MS_t2 : (MS ins reg w).lookup "t2" = some w.t2 := rfl
@[simp] theorem MS_t1 : (MS ins reg w).lookup "t1" = some w.t1 := rfl
@[simp] theorem MS_u2 : (MS ins reg w).lookup "u2" = some w.u2 := rfl
@[simp] theorem MS_v2 : (MS ins reg w).lookup "v2" = some w.v2 := rfl
@[simp] theorem MS_t3 : (MS ins reg w).lookup "t3" = some w.t3 := rfl
@[simp] theorem MS_u3 : (MS ins reg w).lookup "u3" = some w.u3 := rfl
@[simp] theorem MS_v3 : (MS ins reg w).lookup "v3" = some w.v3 := rfl
@[simp] theorem MS_t4 : (MS ins reg w).lookup "t4" = some w.t4 := rfl
@[simp] theorem MS_u4 : (MS ins reg w).lookup "u4" = some w.u4 := rfl
@[simp] theorem MS_v4 : (MS ins reg w).lookup "v4" = some w.v4 := rfl
@[simp] theorem MS_r0 : (MS ins reg w).lookup "r0" = some reg.r0 := rfl
@[simp] theorem MS_r1 : (MS ins reg w).lookup "r1" = some reg.r1 := rfl
@[simp] theorem MS_sm : (MS ins reg w).lookup "sm" = some w.sm := rfl
end lookups

def cn : List String :=
  ["sa", "sb", "t0", "u1", "v1", "t1", "u2", "v2", "t2", "u3", "v3", "t3", "u4", "v4", "t4", "sm"]

def rk : String → Nat
  | "t0" => 1 | "u1" => 2 | "v1" => 2 | "t1" => 3 | "u2" => 4 | "v2" => 4 | "t2" => 5
  | "u3" => 6 | "v3" => 6 | "t3" => 7 | "u4" => 8 | "v4" => 8 | "t4" => 9 | _ => 0


theorem cell_forall {N W AccW i j : Nat} {P : Process2 → Prop}
    (h0 : ∀ g kk, g < 8 → kk < 4 → P (pLeaf N W i j g kk))
    (h1 : ∀ q, q < 8 → ∀ p ∈ lvProcs "t0" "u1" "v1" "t1" W 32 8 16 (i * N + j) q, P p)
    (h2 : ∀ q, q < 4 → ∀ p ∈ lvProcs "t1" "u2" "v2" "t2" W 16 4 8 (i * N + j) q, P p)
    (h3 : ∀ q, q < 2 → ∀ p ∈ lvProcs "t2" "u3" "v3" "t3" W 8 2 4 (i * N + j) q, P p)
    (h4 : ∀ q, q < 1 → ∀ p ∈ lvProcs "t3" "u4" "v4" "t4" W 4 1 2 (i * N + j) q, P p)
    (hR : P (pR N W i j)) (hS : P (pSm N W i j)) (hC : P (pC N W AccW i j)) :
    ∀ p ∈ cellProcs N W AccW i j, P p := by
  intro p hp
  simp only [cellProcs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp | hp | hp | rfl | rfl | rfl
  · obtain ⟨g, hg, hp⟩ := List.mem_flatMap.mp hp
    obtain ⟨kk, hk, rfl⟩ := List.mem_map.mp hp
    exact h0 g kk (List.mem_range.mp hg) (List.mem_range.mp hk)
  · obtain ⟨q, hq, hp⟩ := List.mem_flatMap.mp hp; exact h1 q (List.mem_range.mp hq) p hp
  · obtain ⟨q, hq, hp⟩ := List.mem_flatMap.mp hp; exact h2 q (List.mem_range.mp hq) p hp
  · obtain ⟨q, hq, hp⟩ := List.mem_flatMap.mp hp; exact h3 q (List.mem_range.mp hq) p hp
  · obtain ⟨q, hq, hp⟩ := List.mem_flatMap.mp hp; exact h4 q (List.mem_range.mp hq) p hp
  · exact hR
  · exact hS
  · exact hC

theorem mm_forall {N W AccW : Nat} {P : Process2 → Prop}
    (ha : P (pSa N W)) (hb : P (pSb N W)) (hc : P (pCtrl N)) (hs : P (pShift N W))
    (hcell : ∀ i j, i < N → j < N → ∀ p ∈ cellProcs N W AccW i j, P p) :
    ∀ p ∈ mmProcs N W AccW, P p := by
  intro p hp
  simp only [mmProcs, List.mem_cons] at hp
  rcases hp with rfl | rfl | rfl | rfl | hp
  · exact ha
  · exact hb
  · exact hc
  · exact hs
  · obtain ⟨i, hi, hp⟩ := List.mem_flatMap.mp hp
    obtain ⟨j, hj, hp⟩ := List.mem_flatMap.mp hp
    exact hcell i j (List.mem_range.mp hi) (List.mem_range.mp hj) p hp

set_option hygiene false in
macro "rk_simp" : tactic => `(tactic|
  simp [Ranked.rankedProc, pLeaf, planeE, abitE, prodE, lvProcs, lvU, lvV, lvT0, lvT1, xor3, majS, maj3,
    pR, pSm, kE, pC, smSx, addC, pSa, pSb, pCtrl, pShift, cn, rk, flatLhs, Ranked.lhsName, Expr2.size,
    Expr2.reads, Expr2.listSize, Expr2.listReads, zs, sl, oneP, oneQ, c32, Expr2.sliceReads, ReadWin.name])

theorem mm_ranked (N W AccW : Nat) : ∀ p ∈ mmProcs N W AccW, Ranked.rankedProc cn rk 200 p = true := by
  refine mm_forall (by rk_simp) (by rk_simp) rfl rfl fun i j _ _ => cell_forall
    (fun g kk _ _ => by rk_simp) ?_ ?_ ?_ ?_ rfl (by rk_simp) rfl
  all_goals intro q _ p hp; simp only [lvProcs, List.mem_cons, List.not_mem_nil, or_false] at hp
  all_goals rcases hp with rfl | rfl | rfl | rfl <;> rk_simp

def mmKeys : List String :=
  ["clk", "rst", "start", "A", "B", "done", "C", "k", "busy", "drain", "a_sh", "sa", "b_sh", "sb",
   "t0", "u1", "v1", "t2", "t1", "u2", "v2", "t3", "u3", "v3", "t4", "u4", "v4", "r0", "r1", "sm"]

theorem MS_keys (ins : MIns) (reg : MRegs) (w : MWires) : (MS ins reg w).map Prod.fst = mmKeys := rfl

set_option hygiene false in
macro "wf_simp" : tactic => `(tactic|
  simp [Ranked.wfProc, pLeaf, planeE, abitE, prodE, lvProcs, lvU, lvV, lvT0, lvT1, xor3, majS, maj3,
    pR, pSm, kE, pC, smSx, addC, pSa, pSb, pCtrl, pShift, mmKeys, Ranked.lhsName, Expr2.unsupportedFree,
    Expr2.idents, Expr2.listIdents, Expr2.listUnsupportedFree, zs, sl, oneP, oneQ, c32])

theorem mm_wf (N W AccW : Nat) : ∀ p ∈ mmProcs N W AccW, Ranked.wfProc mmKeys p = true := by
  refine mm_forall (by wf_simp) (by wf_simp) rfl rfl fun i j _ _ => cell_forall
    (fun g kk _ _ => by wf_simp) ?_ ?_ ?_ ?_ rfl (by wf_simp) rfl
  all_goals intro q _ p hp; simp only [lvProcs, List.mem_cons, List.not_mem_nil, or_false] at hp
  all_goals rcases hp with rfl | rfl | rfl | rfl <;> wf_simp

def WdWires (N W : Nat) (w : MWires) : Prop :=
  w.sa.width = (N * N + 3) * W ∧ w.sb.width = (N * N + 3 * N) * W ∧
  w.t0.width = N * N * 32 * (2 * W + 2) ∧
  w.u1.width = N * N * 8 * (2 * W + 2) ∧ w.v1.width = N * N * 8 * (2 * W + 2) ∧
  w.t2.width = N * N * 8 * (2 * W + 2) ∧ w.t1.width = N * N * 16 * (2 * W + 2) ∧
  w.u2.width = N * N * 4 * (2 * W + 2) ∧ w.v2.width = N * N * 4 * (2 * W + 2) ∧
  w.t3.width = N * N * 4 * (2 * W + 2) ∧
  w.u3.width = N * N * 2 * (2 * W + 2) ∧ w.v3.width = N * N * 2 * (2 * W + 2) ∧
  w.t4.width = N * N * 2 * (2 * W + 2) ∧
  w.u4.width = N * N * (2 * W + 2) ∧ w.v4.width = N * N * (2 * W + 2) ∧
  w.sm.width = N * N * (2 * W + 2)

def WdRegs (N W AccW : Nat) (reg : MRegs) : Prop :=
  reg.dn.width = 1 ∧ reg.c.width = N * N * AccW ∧ reg.k.width = 32 ∧
  reg.bz.width = 1 ∧ reg.dr.width = 1 ∧
  reg.ash.width = (N * N + 3) * W ∧ reg.bsh.width = (N * N + 3 * N) * W ∧
  reg.r0.width = N * N * (2 * W + 2) ∧ reg.r1.width = N * N * (2 * W + 2)

theorem fitRow {R M c x : Nat} (P : Nat) (hc : c < R) (hx : x < M) : (c * M + x) * P + P ≤ R * M * P := by
  have h1 : (c + 1) * M ≤ R * M := Nat.mul_le_mul_right M hc
  rw [Nat.add_mul, Nat.one_mul] at h1
  exact rowMajor_le (K := P) (show c * M + x < R * M by omega)

end Submission
end

/-! ===== Settle ===== -/
section
open LeanModels.Sv SvGolf SvGolf.Cycle

namespace Submission

theorem mm_inRange {N W AccW : Nat} (ins : MIns) (reg : MRegs) (w : MWires) (hw : WdWires N W w) :
    ∀ p ∈ mmProcs N W AccW, Ranked.inRange (MS ins reg w) p = true := by
  obtain ⟨-, -, h0, hu1, hv1, ht2, ht1, hu2, hv2, ht3, hu3, hv3, ht4, hu4, hv4, hsm⟩ := hw
  refine mm_forall (by simp [Ranked.inRange, pSa]) (by simp [Ranked.inRange, pSb]) (by simp [Ranked.inRange, pCtrl])
    (by simp [Ranked.inRange, pShift]) fun i j hi hj => ?_
  have hc : i * N + j < N * N := by have := rowMajor_le (K := N) hi; omega
  refine cell_forall (fun g kk hg hk => ?_) ?_ ?_ ?_ ?_ (by simp [Ranked.inRange, pR]) ?_ (by simp [Ranked.inRange, pC])
  · have hp : pLeaf N W i j g kk = .assign (.slice "t0" (((i * N + j) * 32 + g * 4 + kk) * (2 * W + 2)) (2 * W + 2)) _ := rfl
    exact Ranked.inRange_slice hp (MS_t0 ins reg w) (by rw [h0, Nat.add_assoc ((i * N + j) * 32) (g * 4) kk]; exact fitRow (M := 32) _ hc (by omega))
  · intro q hq p hp; simp only [lvProcs, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact Ranked.inRange_slice (n := "u1") (w := 2 * W + 2) rfl (MS_u1 ins reg w) (by rw [hu1]; exact fitRow _ hc hq)
    · exact Ranked.inRange_slice (n := "v1") (w := 2 * W + 2) rfl (MS_v1 ins reg w) (by rw [hv1]; exact fitRow _ hc hq)
    · exact Ranked.inRange_slice (n := "t1") (w := 2 * W + 2) rfl (MS_t1 ins reg w) (by rw [ht1]; exact fitRow (M := 16) (x := q * 2) _ hc (by omega))
    · exact Ranked.inRange_slice (n := "t1") (w := 2 * W + 2) rfl (MS_t1 ins reg w) (by rw [ht1, Nat.add_assoc ((i * N + j) * 16) (q * 2) 1]; exact fitRow (M := 16) _ hc (by omega))
  · intro q hq p hp; simp only [lvProcs, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact Ranked.inRange_slice (n := "u2") (w := 2 * W + 2) rfl (MS_u2 ins reg w) (by rw [hu2]; exact fitRow _ hc hq)
    · exact Ranked.inRange_slice (n := "v2") (w := 2 * W + 2) rfl (MS_v2 ins reg w) (by rw [hv2]; exact fitRow _ hc hq)
    · exact Ranked.inRange_slice (n := "t2") (w := 2 * W + 2) rfl (MS_t2 ins reg w) (by rw [ht2]; exact fitRow (M := 8) (x := q * 2) _ hc (by omega))
    · exact Ranked.inRange_slice (n := "t2") (w := 2 * W + 2) rfl (MS_t2 ins reg w) (by rw [ht2, Nat.add_assoc ((i * N + j) * 8) (q * 2) 1]; exact fitRow (M := 8) _ hc (by omega))
  · intro q hq p hp; simp only [lvProcs, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact Ranked.inRange_slice (n := "u3") (w := 2 * W + 2) rfl (MS_u3 ins reg w) (by rw [hu3]; exact fitRow _ hc hq)
    · exact Ranked.inRange_slice (n := "v3") (w := 2 * W + 2) rfl (MS_v3 ins reg w) (by rw [hv3]; exact fitRow _ hc hq)
    · exact Ranked.inRange_slice (n := "t3") (w := 2 * W + 2) rfl (MS_t3 ins reg w) (by rw [ht3]; exact fitRow (M := 4) (x := q * 2) _ hc (by omega))
    · exact Ranked.inRange_slice (n := "t3") (w := 2 * W + 2) rfl (MS_t3 ins reg w) (by rw [ht3, Nat.add_assoc ((i * N + j) * 4) (q * 2) 1]; exact fitRow (M := 4) _ hc (by omega))
  · intro q hq p hp; simp only [lvProcs, List.mem_cons, List.not_mem_nil, or_false] at hp
    have h1 : ∀ x : Nat, x < 1 → (i * N + j) * 1 + x < N * N * 1 := fun x hx => by omega
    rcases hp with rfl | rfl | rfl | rfl
    · exact Ranked.inRange_slice (n := "u4") (w := 2 * W + 2) rfl (MS_u4 ins reg w) (by rw [hu4]; have := fitRow (M := 1) (2 * W + 2) hc hq; simpa using this)
    · exact Ranked.inRange_slice (n := "v4") (w := 2 * W + 2) rfl (MS_v4 ins reg w) (by rw [hv4]; have := fitRow (M := 1) (2 * W + 2) hc hq; simpa using this)
    · exact Ranked.inRange_slice (n := "t4") (w := 2 * W + 2) rfl (MS_t4 ins reg w) (by rw [ht4]; exact fitRow (M := 2) (x := q * 2) _ hc (by omega))
    · exact Ranked.inRange_slice (n := "t4") (w := 2 * W + 2) rfl (MS_t4 ins reg w) (by rw [ht4, Nat.add_assoc ((i * N + j) * 2) (q * 2) 1]; exact fitRow (M := 2) _ hc (by omega))
  · exact Ranked.inRange_slice (n := "sm") (w := 2 * W + 2) rfl (MS_sm ins reg w) (by rw [hsm]; exact rowMajor_le (K := 2 * W + 2) hc)


/-! ### Row coverage -/

theorem cell_mem {N W AccW i j : Nat} {p : Process2} (hi : i < N) (hj : j < N)
    (hp : p ∈ cellProcs N W AccW i j) : p ∈ mmProcs N W AccW := by
  simp only [mmProcs, List.mem_cons]
  exact .inr (.inr (.inr (.inr (List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi,
    List.mem_flatMap.mpr ⟨j, List.mem_range.mpr hj, hp⟩⟩))))

theorem leaf_mem {N W AccW i j g kk : Nat} (hg : g < 8) (hk : kk < 4) :
    pLeaf N W i j g kk ∈ cellProcs N W AccW i j := by
  simp only [cellProcs]
  exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨g, List.mem_range.mpr hg,
    List.mem_map.mpr ⟨kk, List.mem_range.mpr hk, rfl⟩⟩)

theorem lv_mem {s u v d : String} {W sN uN dN c q Q : Nat} {p : Process2} (hq : q < Q)
    (hp : p ∈ lvProcs s u v d W sN uN dN c q) : p ∈ (List.range Q).flatMap (lvProcs s u v d W sN uN dN c) :=
  List.mem_flatMap.mpr ⟨q, List.mem_range.mpr hq, hp⟩

theorem grid_split {N M r : Nat} (hr : r < N * N * M) :
    ∃ i j x, i < N ∧ j < N ∧ x < M ∧ r = (i * N + j) * M + x := by
  have hM : 0 < M := Nat.pos_of_ne_zero fun h => by subst h; simp at hr
  have hc : r / M < N * N := (Nat.div_lt_iff_lt_mul hM).mpr hr
  have hN : 0 < N := Nat.pos_of_ne_zero fun h => by subst h; simp at hc
  refine ⟨r / M / N, r / M % N, r % M, (Nat.div_lt_iff_lt_mul hN).mpr hc, Nat.mod_lt _ hN, Nat.mod_lt _ hM, ?_⟩
  have h1 := Nat.div_add_mod (r / M) N
  have h2 := Nat.div_add_mod r M
  rw [Nat.mul_comm N] at h1
  rw [h1, Nat.mul_comm (r / M) M]
  exact h2.symm

/-- A grid-packed signal (`N·N` cells of `M` rows of width `E`) whose every row is written by an assignment. -/
theorem cover_grid {procs : List Process2} {n : String} {N M E R : Nat} (hR : R = N * N * M)
    (h : ∀ i j x, i < N → j < N → x < M → ∃ e, Process2.assign (.slice n (((i * N + j) * M + x) * E) E) e ∈ procs) :
    ∀ r, r < R → (∃ e, Process2.assign (.slice n (r * E) E) e ∈ procs) ∨
      (R = 1 ∧ r = 0 ∧ ∃ e, Process2.assign (.ident n) e ∈ procs) := by
  intro r hr
  subst hR
  obtain ⟨i, j, x, hi, hj, hx, rfl⟩ := grid_split hr
  exact .inl (h i j x hi hj hx)

theorem lv_cover {N W AccW : Nat} {s u v d : String} {sN uN dN : Nat}
    (hfam : ∀ i j, i < N → j < N → ∀ p, p ∈ (List.range uN).flatMap (lvProcs s u v d W sN uN dN (i * N + j)) →
      p ∈ mmProcs N W AccW) (hd : dN = 2 * uN) :
    (∀ i j x, i < N → j < N → x < uN →
      ∃ e, Process2.assign (.slice u (((i * N + j) * uN + x) * (2 * W + 2)) (2 * W + 2)) e ∈ mmProcs N W AccW) ∧
    (∀ i j x, i < N → j < N → x < uN →
      ∃ e, Process2.assign (.slice v (((i * N + j) * uN + x) * (2 * W + 2)) (2 * W + 2)) e ∈ mmProcs N W AccW) ∧
    (∀ i j x, i < N → j < N → x < dN →
      ∃ e, Process2.assign (.slice d (((i * N + j) * dN + x) * (2 * W + 2)) (2 * W + 2)) e ∈ mmProcs N W AccW) := by
  refine ⟨fun i j x hi hj hx => ⟨_, hfam i j hi hj _ (lv_mem hx (List.mem_cons_self))⟩,
    fun i j x hi hj hx => ⟨_, hfam i j hi hj _ (lv_mem hx (List.mem_cons_of_mem _ List.mem_cons_self))⟩,
    fun i j x hi hj hx => ?_⟩
  rcases Nat.mod_two_eq_zero_or_one x with h2 | h2
  · have hx' : x = x / 2 * 2 := by omega
    rw [hx']
    exact ⟨_, hfam i j hi hj _ (lv_mem (q := x / 2) (by omega)
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))⟩
  · have hx' : (i * N + j) * dN + x = (i * N + j) * dN + x / 2 * 2 + 1 := by omega
    rw [hx']
    exact ⟨_, hfam i j hi hj _ (lv_mem (q := x / 2) (by omega)
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))⟩


theorem pSa_eq (N W : Nat) : ∃ e, pSa N W = .assign (.ident "sa") e := ⟨_, rfl⟩
theorem pSb_eq (N W : Nat) : ∃ e, pSb N W = .assign (.ident "sb") e := ⟨_, rfl⟩
theorem pSm_eq (N W i j : Nat) : ∃ e, pSm N W i j = .assign (.slice "sm" ((i * N + j) * (2 * W + 2)) (2 * W + 2)) e :=
  ⟨_, rfl⟩
theorem pLeaf_eq (N W i j g kk : Nat) :
    ∃ e, pLeaf N W i j g kk = .assign (.slice "t0" (((i * N + j) * 32 + g * 4 + kk) * (2 * W + 2)) (2 * W + 2)) e :=
  ⟨_, rfl⟩

theorem fam1 (N W AccW : Nat) : ∀ i j, i < N → j < N → ∀ p,
    p ∈ (List.range 8).flatMap (lvProcs "t0" "u1" "v1" "t1" W 32 8 16 (i * N + j)) → p ∈ mmProcs N W AccW :=
  fun i j hi hj p hp => cell_mem hi hj (by simp only [cellProcs]; exact List.mem_append_right _ (List.mem_append_left _ hp))

theorem fam2 (N W AccW : Nat) : ∀ i j, i < N → j < N → ∀ p,
    p ∈ (List.range 4).flatMap (lvProcs "t1" "u2" "v2" "t2" W 16 4 8 (i * N + j)) → p ∈ mmProcs N W AccW :=
  fun i j hi hj p hp => cell_mem hi hj (by simp only [cellProcs]; exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ hp)))

theorem fam3 (N W AccW : Nat) : ∀ i j, i < N → j < N → ∀ p,
    p ∈ (List.range 2).flatMap (lvProcs "t2" "u3" "v3" "t3" W 8 2 4 (i * N + j)) → p ∈ mmProcs N W AccW :=
  fun i j hi hj p hp => cell_mem hi hj (by simp only [cellProcs]; exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ hp))))

theorem fam4 (N W AccW : Nat) : ∀ i j, i < N → j < N → ∀ p,
    p ∈ (List.range 1).flatMap (lvProcs "t3" "u4" "v4" "t4" W 4 1 2 (i * N + j)) → p ∈ mmProcs N W AccW :=
  fun i j hi hj p hp => cell_mem hi hj (by simp only [cellProcs]; exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ hp)))))

theorem mm_rows {N W AccW : Nat} (ins : MIns) (reg : MRegs) (w : MWires) (hw : WdWires N W w) :
    ∀ n, cn.contains n = true → ∀ y, SvState.lookup (MS ins reg w) n = some y →
      ∃ E R, y.width = R * E ∧ ∀ r, r < R →
        (∃ e, Process2.assign (.slice n (r * E) E) e ∈ mmProcs N W AccW) ∨
        (R = 1 ∧ r = 0 ∧ ∃ e, Process2.assign (.ident n) e ∈ mmProcs N W AccW) := by
  obtain ⟨hsa, hsb, h0, hu1, hv1, ht2, ht1, hu2, hv2, ht3, hu3, hv3, ht4, hu4, hv4, hsm⟩ := hw
  obtain ⟨U1, V1, T1⟩ := lv_cover (fam1 N W AccW) rfl
  obtain ⟨U2, V2, T2⟩ := lv_cover (fam2 N W AccW) rfl
  obtain ⟨U3, V3, T3⟩ := lv_cover (fam3 N W AccW) rfl
  obtain ⟨U4, V4, T4⟩ := lv_cover (fam4 N W AccW) rfl
  intro n hn y hy
  simp only [cn, List.contains_cons, List.contains_nil, Bool.or_false, Bool.or_eq_true, beq_iff_eq] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [MS_sa, MS_sb, MS_t0, MS_u1, MS_v1, MS_t1, MS_u2, MS_v2, MS_t2, MS_u3, MS_v3, MS_t3, MS_u4, MS_v4,
      MS_t4, MS_sm, Option.some.injEq] at hy <;> subst hy
  · obtain ⟨e, he⟩ := pSa_eq N W
    exact ⟨_, 1, (Nat.one_mul _).symm, fun r hr => .inr ⟨rfl, by omega, e, he ▸ List.mem_cons_self⟩⟩
  · obtain ⟨e, he⟩ := pSb_eq N W
    exact ⟨_, 1, (Nat.one_mul _).symm, fun r hr => .inr ⟨rfl, by omega, e, he ▸ List.mem_cons_of_mem _ List.mem_cons_self⟩⟩
  · refine ⟨2 * W + 2, N * N * 32, h0, cover_grid (M := 32) rfl fun i j x hi hj hx => ?_⟩
    obtain ⟨e, he⟩ := pLeaf_eq N W i j (x / 4) (x % 4)
    have hx' : (i * N + j) * 32 + x = (i * N + j) * 32 + x / 4 * 4 + x % 4 := by omega
    rw [hx']
    exact ⟨e, he ▸ cell_mem hi hj (leaf_mem (by omega) (by omega))⟩
  · exact ⟨2 * W + 2, N * N * 8, hu1, cover_grid rfl U1⟩
  · exact ⟨2 * W + 2, N * N * 8, hv1, cover_grid rfl V1⟩
  · exact ⟨2 * W + 2, N * N * 16, ht1, cover_grid rfl T1⟩
  · exact ⟨2 * W + 2, N * N * 4, hu2, cover_grid rfl U2⟩
  · exact ⟨2 * W + 2, N * N * 4, hv2, cover_grid rfl V2⟩
  · exact ⟨2 * W + 2, N * N * 8, ht2, cover_grid rfl T2⟩
  · exact ⟨2 * W + 2, N * N * 2, hu3, cover_grid rfl U3⟩
  · exact ⟨2 * W + 2, N * N * 2, hv3, cover_grid rfl V3⟩
  · exact ⟨2 * W + 2, N * N * 4, ht3, cover_grid rfl T3⟩
  · exact ⟨2 * W + 2, N * N * 1, by rw [hu4, Nat.mul_one], cover_grid rfl U4⟩
  · exact ⟨2 * W + 2, N * N * 1, by rw [hv4, Nat.mul_one], cover_grid rfl V4⟩
  · exact ⟨2 * W + 2, N * N * 2, ht4, cover_grid rfl T4⟩
  · refine ⟨2 * W + 2, N * N * 1, by rw [hsm, Nat.mul_one], cover_grid (M := 1) rfl fun i j x hi hj hx => ?_⟩
    obtain ⟨e, he⟩ := pSm_eq N W i j
    have hx' : (i * N + j) * 1 + x = i * N + j := by omega
    rw [hx']
    exact ⟨e, he ▸ cell_mem hi hj (by simp only [cellProcs]; exact List.mem_append_right _ (List.mem_append_right _
      (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
        (List.mem_cons_of_mem _ List.mem_cons_self))))))⟩


theorem combSim_MS {N W : Nat} {ins : MIns} {reg : MRegs} {w : MWires} {S : SvState}
    (h : CombSim cn (MS ins reg w) S) (hw : WdWires N W w) : ∃ w', S = MS ins reg w' ∧ WdWires N W w' := by
  have hs : ∀ n v, SvState.lookup (MS ins reg w) n = some v → ∃ v', SvState.lookup S n = some v' ∧ v'.width = v.width := by
    intro n v hv
    have := h.width n
    rw [hv] at this
    cases hS : SvState.lookup S n with
    | none => rw [hS] at this; simp at this
    | some v' => rw [hS] at this; simp only [Option.map_some, Option.some.injEq] at this; exact ⟨v', rfl, this⟩
  obtain ⟨sa', hsa, wsa⟩ := hs "sa" w.sa (MS_sa ins reg w)
  obtain ⟨sb', hsb, wsb⟩ := hs "sb" w.sb (MS_sb ins reg w)
  obtain ⟨t0', ht0, wt0⟩ := hs "t0" w.t0 (MS_t0 ins reg w)
  obtain ⟨u1', hu1, wu1⟩ := hs "u1" w.u1 (MS_u1 ins reg w)
  obtain ⟨v1', hv1, wv1⟩ := hs "v1" w.v1 (MS_v1 ins reg w)
  obtain ⟨t2', ht2, wt2⟩ := hs "t2" w.t2 (MS_t2 ins reg w)
  obtain ⟨t1', ht1, wt1⟩ := hs "t1" w.t1 (MS_t1 ins reg w)
  obtain ⟨u2', hu2, wu2⟩ := hs "u2" w.u2 (MS_u2 ins reg w)
  obtain ⟨v2', hv2, wv2⟩ := hs "v2" w.v2 (MS_v2 ins reg w)
  obtain ⟨t3', ht3, wt3⟩ := hs "t3" w.t3 (MS_t3 ins reg w)
  obtain ⟨u3', hu3, wu3⟩ := hs "u3" w.u3 (MS_u3 ins reg w)
  obtain ⟨v3', hv3, wv3⟩ := hs "v3" w.v3 (MS_v3 ins reg w)
  obtain ⟨t4', ht4, wt4⟩ := hs "t4" w.t4 (MS_t4 ins reg w)
  obtain ⟨u4', hu4, wu4⟩ := hs "u4" w.u4 (MS_u4 ins reg w)
  obtain ⟨v4', hv4, wv4⟩ := hs "v4" w.v4 (MS_v4 ins reg w)
  obtain ⟨sm', hsm, wsm⟩ := hs "sm" w.sm (MS_sm ins reg w)
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩ := hw
  refine ⟨⟨sa', sb', t0', u1', v1', t2', t1', u2', v2', t3', u3', v3', t4', u4', v4', sm'⟩, ?_, ?_⟩
  · refine Ranked.state_ext _ _ (h.keys.trans (MS_keys ins reg w)) (by rw [MS_keys]; decide) fun n => ?_
    by_cases hk : n ∈ mmKeys
    · simp only [mmKeys, List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [h.same "clk" rfl]; rfl
      · rw [h.same "rst" rfl]; rfl
      · rw [h.same "start" rfl]; rfl
      · rw [h.same "A" rfl]; rfl
      · rw [h.same "B" rfl]; rfl
      · rw [h.same "done" rfl]; rfl
      · rw [h.same "C" rfl]; rfl
      · rw [h.same "k" rfl]; rfl
      · rw [h.same "busy" rfl]; rfl
      · rw [h.same "drain" rfl]; rfl
      · rw [h.same "a_sh" rfl]; rfl
      · rw [hsa]; rfl
      · rw [h.same "b_sh" rfl]; rfl
      · rw [hsb]; rfl
      · rw [ht0]; rfl
      · rw [hu1]; rfl
      · rw [hv1]; rfl
      · rw [ht2]; rfl
      · rw [ht1]; rfl
      · rw [hu2]; rfl
      · rw [hv2]; rfl
      · rw [ht3]; rfl
      · rw [hu3]; rfl
      · rw [hv3]; rfl
      · rw [ht4]; rfl
      · rw [hu4]; rfl
      · rw [hv4]; rfl
      · rw [h.same "r0" rfl]; rfl
      · rw [h.same "r1" rfl]; rfl
      · rw [hsm]; rfl
    · rw [SvState.lookup_eq_none_iff.mpr (by rw [h.keys, MS_keys]; exact hk),
        SvState.lookup_eq_none_iff.mpr (by rw [MS_keys]; exact hk)]
  · exact ⟨wsa.trans h1, wsb.trans h2, wt0.trans h3, wu1.trans h4, wv1.trans h5, wt2.trans h6, wt1.trans h7, wu2.trans h8, wv2.trans h9, wt3.trans h10, wu3.trans h11, wv3.trans h12, wt4.trans h13, wu4.trans h14, wv4.trans h15, wsm.trans h16⟩


theorem mm_procs (N W AccW : Nat) : (mmD N W AccW).processes.toList = mmProcs N W AccW := by simp [mmD]

theorem drvWins_le1 {N W AccW : Nat} : ∀ p ∈ mmProcs N W AccW, p.drvWins.length ≤ 1 := by
  intro p hp
  rcases mm_mem hp with rfl | rfl | rfl | rfl | ⟨i, j, -, -, hg⟩
  · exact Nat.le_refl 1
  · exact Nat.le_refl 1
  · exact Nat.zero_le 1
  · exact Nat.zero_le 1
  · exact hg.one

theorem mm_dw (N W AccW : Nat) :
    ((mmProcs N W AccW).flatMap Process2.drvWins).Pairwise fun a b => a.overlaps b = false := by
  rw [List.pairwise_flatMap]
  refine ⟨fun p hp => ?_, (mm_winDisj N W AccW).imp fun {p q} h a ha b hb =>
    h a (List.mem_append_left _ ha) b (List.mem_append_left _ hb)⟩
  have := drvWins_le1 p hp
  match hl : p.drvWins, this with
  | [], _ => exact List.Pairwise.nil
  | [_], _ => exact List.pairwise_singleton _ _

theorem rk_lt : ∀ n, cn.contains n = true → rk n < 10 := by
  intro n hn
  simp only [cn, List.contains_cons, List.contains_nil, Bool.or_false, Bool.or_eq_true, beq_iff_eq] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- **The comb settle of `mmD`**: from `MS ins reg w`, under every schedule, the settle ends at `MS ins reg w'`, a
fixpoint of every process. -/
theorem mm_settle {N W AccW : Nat} (ins : MIns) (reg : MRegs) (w : MWires) (hw : WdWires N W w) :
    ∃ w', WdWires N W w' ∧
      (∀ p ∈ mmProcs N W AccW, commitNba2 (MS ins reg w') (combUpd (MS ins reg w') p) = MS ins reg w') ∧
      ∀ (σ : ScheduleOracle) (F : Nat), 212 ≤ F → ∀ k, ∃ k',
        combSettle2 (mmD N W AccW) σ F (MS ins reg w) k = .ok (MS ins reg w', k') := by
  have hP := mm_procs N W AccW
  have hrank : ∀ p ∈ (mmD N W AccW).processes.toList, Ranked.rankedProc cn rk 200 p = true :=
    hP ▸ mm_ranked N W AccW
  have hdw : ((mmD N W AccW).processes.toList.flatMap Process2.drvWins).Pairwise fun a b => a.overlaps b = false :=
    hP ▸ mm_dw N W AccW
  have hinr : ∀ p ∈ (mmD N W AccW).processes.toList, Ranked.inRange (MS ins reg w) p = true :=
    hP ▸ mm_inRange ins reg w hw
  have hwf : ∀ p ∈ (mmD N W AccW).processes.toList, Ranked.wfProc ((MS ins reg w).map Prod.fst) p = true := by
    rw [MS_keys, hP]; exact mm_wf N W AccW
  have hnd : ((MS ins reg w).map Prod.fst).Nodup := by rw [MS_keys]; decide
  have hrows := hP ▸ mm_rows (AccW := AccW) ins reg w hw
  have hsim := Ranked.layer_sim (d := mmD N W AccW) (s := MS ins reg w) hrank 10
  obtain ⟨w', hS, hw'⟩ := combSim_MS hsim hw
  refine ⟨w', hw', fun p hp => ?_, fun σ F hF k => ?_⟩
  · have := Ranked.layer_fix hrank hdw hinr rk_lt p (hP ▸ hp)
    rw [hS] at this; exact this
  · have := Ranked.settle_layered hrank hdw hinr hwf hnd rk_lt hrows σ (by omega : 200 + 10 + 2 ≤ F)
      (CombSim.refl cn _) k
    rw [hS] at this; exact this

end Submission
end

/-! ===== Fix ===== -/
section
open LeanModels.Sv SvGolf SvGolf.Cycle

namespace Submission

set_option maxRecDepth 4000

/-! The settled wires: the unique fixpoint `wSet` of the comb part, and its per-assignment equations. -/

theorem combSim_wd {N W : Nat} {ins : MIns} {reg : MRegs} {w w' : MWires} (hw : WdWires N W w)
    (hw' : WdWires N W w') : CombSim cn (MS ins reg w) (MS ins reg w') := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩ := hw
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13, g14, g15, g16⟩ := hw'
  refine ⟨rfl, fun n hn => ?_, fun n => ?_⟩
  · by_cases hk : n ∈ mmKeys
    · simp only [mmKeys, List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | rfl | exact absurd hn (by decide)
    · rw [SvState.lookup_eq_none_iff.mpr (by rw [MS_keys]; exact hk),
        SvState.lookup_eq_none_iff.mpr (by rw [MS_keys]; exact hk)]
  · by_cases hk : n ∈ mmKeys
    · simp only [mmKeys, List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals simp only [MS_clk, MS_rst, MS_start, MS_A, MS_B, MS_done, MS_C, MS_k, MS_busy, MS_drain, MS_a_sh,
        MS_sa, MS_b_sh, MS_sb, MS_t0, MS_u1, MS_v1, MS_t2, MS_t1, MS_u2, MS_v2, MS_t3, MS_u3, MS_v3, MS_t4,
        MS_u4, MS_v4, MS_r0, MS_r1, MS_sm, Option.map_some]
      all_goals first | rfl | (congr 1; omega)
    · rw [SvState.lookup_eq_none_iff.mpr (by rw [MS_keys]; exact hk),
        SvState.lookup_eq_none_iff.mpr (by rw [MS_keys]; exact hk)]

/-- `w` is a settled set of wires for `(ins, reg)`. -/
def Fix (N W AccW : Nat) (ins : MIns) (reg : MRegs) (w : MWires) : Prop :=
  WdWires N W w ∧ ∀ p ∈ mmProcs N W AccW, commitNba2 (MS ins reg w) (combUpd (MS ins reg w) p) = MS ins reg w

/-- Wires of the right widths (all `x`). -/
def w0 (N W : Nat) : MWires :=
  ⟨.xVec ((N * N + 3) * W), .xVec ((N * N + 3 * N) * W), .xVec (N * N * 32 * (2 * W + 2)),
   .xVec (N * N * 8 * (2 * W + 2)), .xVec (N * N * 8 * (2 * W + 2)), .xVec (N * N * 8 * (2 * W + 2)),
   .xVec (N * N * 16 * (2 * W + 2)), .xVec (N * N * 4 * (2 * W + 2)), .xVec (N * N * 4 * (2 * W + 2)),
   .xVec (N * N * 4 * (2 * W + 2)), .xVec (N * N * 2 * (2 * W + 2)), .xVec (N * N * 2 * (2 * W + 2)),
   .xVec (N * N * 2 * (2 * W + 2)), .xVec (N * N * (2 * W + 2)), .xVec (N * N * (2 * W + 2)),
   .xVec (N * N * (2 * W + 2))⟩

theorem wd_w0 (N W : Nat) : WdWires N W (w0 N W) := by simp [WdWires, w0]

theorem exists_fix (N W AccW : Nat) (ins : MIns) (reg : MRegs) : ∃ w, Fix N W AccW ins reg w := by
  obtain ⟨w', hw', hfix, -⟩ := mm_settle (AccW := AccW) ins reg (w0 N W) (wd_w0 N W)
  exact ⟨w', hw', hfix⟩

/-- The settled wires. -/
noncomputable def wSet (N W AccW : Nat) (ins : MIns) (reg : MRegs) : MWires :=
  Classical.choose (exists_fix N W AccW ins reg)

theorem wSet_fix (N W AccW : Nat) (ins : MIns) (reg : MRegs) : Fix N W AccW ins reg (wSet N W AccW ins reg) :=
  Classical.choose_spec (exists_fix N W AccW ins reg)

theorem wd_wSet (N W AccW : Nat) (ins : MIns) (reg : MRegs) : WdWires N W (wSet N W AccW ins reg) :=
  (wSet_fix N W AccW ins reg).1

/-- **The comb settle of `mmD` ends at `wSet`**, from any wires of the right widths, under every schedule. -/
theorem settle_wSet {N W AccW : Nat} (ins : MIns) (reg : MRegs) (w : MWires) (hw : WdWires N W w)
    (σ : ScheduleOracle) (F : Nat) (hF : 212 ≤ F) (k : Nat) :
    ∃ k', combSettle2 (mmD N W AccW) σ F (MS ins reg w) k = .ok (MS ins reg (wSet N W AccW ins reg), k') := by
  have hP := mm_procs N W AccW
  obtain ⟨hws, hfix⟩ := wSet_fix N W AccW ins reg
  have hrank : ∀ p ∈ (mmD N W AccW).processes.toList, Ranked.rankedProc cn rk 200 p = true :=
    hP ▸ mm_ranked N W AccW
  have hdw : ((mmD N W AccW).processes.toList.flatMap Process2.drvWins).Pairwise fun a b => a.overlaps b = false :=
    hP ▸ mm_dw N W AccW
  have hinr : ∀ p ∈ (mmD N W AccW).processes.toList, Ranked.inRange (MS ins reg w) p = true :=
    hP ▸ mm_inRange ins reg w hw
  have hwf : ∀ p ∈ (mmD N W AccW).processes.toList, Ranked.wfProc ((MS ins reg w).map Prod.fst) p = true := by
    rw [MS_keys, hP]; exact mm_wf N W AccW
  have hnd : ((MS ins reg w).map Prod.fst).Nodup := by rw [MS_keys]; decide
  have hrows := hP ▸ mm_rows (AccW := AccW) ins reg w hw
  exact Ranked.settle_fix hrank hdw hinr hwf hnd rk_lt hrows (combSim_wd hw hws) (hP ▸ hfix) σ
    (by omega : 200 + 10 + 2 ≤ F) (CombSim.refl cn _) k

/-! ### Per-assignment equations of a fixpoint -/

theorem fix_slice {S : SvState} {n : String} {lo w : Nat} {e : Expr2} {v y : LVec}
    (hfx : commitNba2 S (combUpd S (.assign (.slice n lo w) e)) = S) (hv : evalPure2 S e = .ok v)
    (hy : SvState.lookup S n = some y) (hfit : lo + w ≤ y.width) :
    y.extract lo w = v.resizeU w := by
  have hq : combUpd S (.assign (.slice n lo w) e) = [(n, lo, v.resizeU w)] := by
    simp [combUpd, lhsUpd, hv, hy]
  rw [hq] at hfx
  have h1 := congrArg (fun st => SvState.lookup st n) hfx
  simp only [Ranked.lookup_commitNba2, hy, Option.map_some, Option.some.injEq] at h1
  have := extract_nbaFold_of_mem (q := [(n, lo, v.resizeU w)]) (x := y) (List.pairwise_singleton _ _)
    (List.mem_singleton_self _) (by simpa [LVec.width_resizeU] using hfit)
  rw [h1] at this
  simpa [LVec.width_resizeU] using this

theorem fix_ident {S : SvState} {n : String} {e : Expr2} {v y : LVec}
    (hfx : commitNba2 S (combUpd S (.assign (.ident n) e)) = S) (hv : evalPure2 S e = .ok v)
    (hy : SvState.lookup S n = some y) :
    y = v.resizeU y.width := by
  have hq : combUpd S (.assign (.ident n) e) = [(n, 0, v.resizeU y.width)] := by
    simp [combUpd, lhsUpd, hv, hy]
  rw [hq] at hfx
  have h1 := congrArg (fun st => SvState.lookup st n) hfx
  simp only [Ranked.lookup_commitNba2, hy, Option.map_some, Option.some.injEq] at h1
  have := extract_nbaFold_of_mem (q := [(n, 0, v.resizeU y.width)]) (x := y) (List.pairwise_singleton _ _)
    (List.mem_singleton_self _) (by simp [LVec.width_resizeU])
  rw [h1] at this
  simp only [LVec.width_resizeU] at this
  rw [← this, LVec.extract_full]

end Submission
end

/-! ===== Arith ===== -/
section
/-! Pure arithmetic of the bit-plane leaves and the CSA tree (no simulator). -/

namespace Submission
open BitVec

set_option autoImplicit false

/-- `Σ_{g < n} f g` over `Int`. -/
def isum : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => isum n f + f n

@[simp] theorem isum_zero (f : Nat → Int) : isum 0 f = 0 := rfl
theorem isum_succ (n : Nat) (f : Nat → Int) : isum (n + 1) f = isum n f + f n := rfl

theorem isum_congr {n : Nat} {f g : Nat → Int} (h : ∀ x, x < n → f x = g x) : isum n f = isum n g := by
  induction n with
  | zero => rfl
  | succ n ih => rw [isum_succ, isum_succ, ih (fun x hx => h x (by omega)), h n (by omega)]

theorem isum_add (n : Nat) (f g : Nat → Int) : isum n (fun x => f x + g x) = isum n f + isum n g := by
  induction n with
  | zero => rfl
  | succ n ih => rw [isum_succ, isum_succ, isum_succ, ih]; omega

theorem isum_mul (n : Nat) (c : Int) (f : Nat → Int) : isum n (fun x => f x * c) = isum n f * c := by
  induction n with
  | zero => simp
  | succ n ih => rw [isum_succ, isum_succ, ih, Int.add_mul]

theorem isum_pow2 (n : Nat) : isum n (fun g => (2 : Int) ^ g) = 2 ^ n - 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [isum_succ, ih, Int.pow_succ]; omega

theorem isum_const0 (n : Nat) : isum n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [isum_succ, ih]; rfl

theorem isum_zeros {n : Nat} {f : Nat → Int} (h : ∀ x, x < n → f x = 0) : isum n f = 0 := by
  rw [isum_congr h, isum_const0]

/-- Splitting a sum at `k ≤ n`, the tail vanishing. -/
theorem isum_of_zero_above {k n : Nat} {f : Nat → Int} (hk : k ≤ n) (h : ∀ x, k ≤ x → x < n → f x = 0) :
    isum n f = isum k f := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  induction d with
  | zero => rfl
  | succ d ih =>
      rw [← Nat.add_assoc, isum_succ, ih (by omega) (fun x h1 h2 => h x h1 (by omega)), h (k + d) (by omega) (by omega),
        Int.add_zero]

theorem isum_split (a b : Nat) (f : Nat → Int) : isum (a + b) f = isum a f + isum b (fun r => f (a + r)) := by
  induction b with
  | zero => simp
  | succ b ih => rw [← Nat.add_assoc, isum_succ, isum_succ, ih]; omega

theorem isum_rowMajor (n k : Nat) (f : Nat → Int) :
    isum (n * k) f = isum n (fun g => isum k (fun r => f (g * k + r))) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.succ_mul, isum_split, ih, isum_succ]

theorem isum_comm (n k : Nat) (f : Nat → Nat → Int) :
    isum n (fun g => isum k (fun r => f g r)) = isum k (fun r => isum n (fun g => f g r)) := by
  induction n with
  | zero => simp [isum_const0]
  | succ n ih => rw [isum_succ, ih, ← isum_add]; rfl

/-! ### Bits of a vector -/

theorem nat_bits (x k : Nat) : ((x % 2 ^ k : Nat) : Int) = isum k (fun g => 2 ^ g * ((x.testBit g).toNat : Int)) := by
  induction k with
  | zero => simp [Nat.mod_one]
  | succ k ih =>
      rw [isum_succ, ← ih, Nat.mod_pow_succ, Nat.toNat_testBit]
      push_cast; omega

/-- Bit `g` of `a` as an integer. -/
abbrev bit {W : Nat} (a : BitVec W) (g : Nat) : Int := ((a.getLsbD g).toNat : Int)

theorem toInt_cons {m : Nat} (c : Bool) (x : BitVec m) :
    (cons c x).toInt = (x.toNat : Int) - (c.toNat : Int) * 2 ^ m := by
  rw [toInt_eq_msb_cond, msb_cons, toNat_cons', Nat.shiftLeft_eq]
  cases c <;> simp [Nat.pow_succ] <;> omega

theorem toInt_bits {m : Nat} (a : BitVec (m + 1)) :
    a.toInt = isum m (fun g => 2 ^ g * bit a g) - 2 ^ m * bit a m := by
  have h1 : a.toNat = a.toNat % 2 ^ (m + 1) := (Nat.mod_eq_of_lt a.isLt).symm
  have h2 := nat_bits a.toNat (m + 1)
  rw [← h1, isum_succ] at h2
  have hm : a.msb = a.getLsbD m := by rw [msb_eq_getLsbD_last]; rfl
  rw [toInt_eq_msb_cond, hm]
  simp only [testBit_toNat] at h2
  have hp : ((2 ^ (m + 1) : Nat) : Int) = 2 * 2 ^ m := by push_cast; rw [Int.pow_succ]; omega
  cases hb : a.getLsbD m <;> simp only [hb, bit] at h2 ⊢ <;> simp at h2 ⊢ <;> omega

/-- The `msbMask` flip: `y ^^^ 2^m`, read unsigned, is `y.toInt + 2^m`. -/
theorem toNat_xor_msb {m : Nat} (y : BitVec (m + 1)) :
    ((y ^^^ twoPow (m + 1) m).toNat : Int) = y.toInt + 2 ^ m := by
  rw [← cons_msb_setWidth y]
  have : cons y.msb (y.setWidth m) ^^^ twoPow (m + 1) m = cons (!y.msb) (y.setWidth m) := by
    ext i hi; simp only [getElem_xor, getElem_cons, getElem_twoPow]
    by_cases h : i = m <;> simp [h]
  rw [this, toNat_cons', toInt_cons, Nat.shiftLeft_eq]
  cases y.msb <;> simp <;> omega

theorem toNat_xor_not_msb {m : Nat} (y : BitVec (m + 1)) :
    ((y ^^^ allOnes (m + 1) ^^^ twoPow (m + 1) m).toNat : Int) = 2 ^ m - 1 - y.toInt := by
  rw [← cons_msb_setWidth y]
  have : cons y.msb (y.setWidth m) ^^^ allOnes (m + 1) ^^^ twoPow (m + 1) m = cons y.msb (~~~(y.setWidth m)) := by
    ext i hi; simp only [getElem_xor, getElem_cons, getElem_twoPow, getElem_allOnes, getElem_not]
    by_cases h : i = m <;> simp [h]
  rw [this, toNat_cons', toInt_cons, Nat.shiftLeft_eq, toNat_not]
  generalize y.setWidth m = z
  have := z.isLt
  have h2 : ((2 ^ m - 1 - z.toNat : Nat) : Int) = 2 ^ m - 1 - (z.toNat : Int) := by
    have : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    rw [Nat.sub_sub, Int.ofNat_sub (by omega)]; push_cast; omega
  cases y.msb <;> simp only [Bool.toNat_false, Bool.toNat_true, Nat.zero_mul, Nat.one_mul, Nat.zero_add] <;> push_cast <;> (have hz : (0#(m+1)).toInt = 0 := toInt_zero; omega)

/-! ### Bit-plane leaves -/

/-- Leaf plane `g` of `a * b` (width `W = m+1`). -/
def planeB {m : Nat} (a b : BitVec (m + 1)) (g : Nat) : BitVec (m + 1) :=
  ((if a.getLsbD g then b else 0#(m + 1)) ^^^ (if g = m then allOnes (m + 1) else 0#(m + 1))) ^^^ twoPow (m + 1) m

theorem planeB_val {m : Nat} (a b : BitVec (m + 1)) (g : Nat) :
    ((planeB a b g).toNat : Int) =
      2 ^ m + (if g = m then -(bit a g * b.toInt) - 1 else bit a g * b.toInt) := by
  unfold planeB
  by_cases hg : g = m
  · simp only [hg, if_true]
    rw [toNat_xor_not_msb]
    cases h : a.getLsbD m <;> simp only [bit, h, ite_true, ite_false, Bool.toNat_true, Bool.toNat_false, toInt_zero] <;> push_cast <;> (have hz : (0#(m+1)).toInt = 0 := toInt_zero; omega)
  · simp only [hg, if_false, BitVec.xor_zero]
    rw [toNat_xor_msb]
    cases h : a.getLsbD g <;> simp only [bit, h, ite_true, ite_false, Bool.toNat_true, Bool.toNat_false, toInt_zero] <;> push_cast <;> (have hz : (0#(m+1)).toInt = 0 := toInt_zero; omega)

theorem planeB_lt {m : Nat} (a b : BitVec (m + 1)) (g : Nat) : (planeB a b g).toNat < 2 ^ (m + 1) := (planeB a b g).isLt

theorem planeB_sum {m : Nat} (a b : BitVec (m + 1)) :
    isum (m + 1) (fun g => 2 ^ g * ((planeB a b g).toNat : Int)) =
      a.toInt * b.toInt + 2 ^ (2 * m + 1) - 2 ^ (m + 1) := by
  rw [isum_succ, isum_congr (g := fun g => 2 ^ g * bit a g * b.toInt + 2 ^ g * 2 ^ m)
    (fun g hg => by rw [planeB_val, if_neg (by omega)]; grind), isum_add, isum_mul, isum_mul, isum_pow2,
    planeB_val, if_pos rfl, toInt_bits a]
  have h1 : (2 : Int) ^ (2 * m + 1) = 2 * (2 ^ m * 2 ^ m) := by
    rw [Int.pow_succ, ← Int.pow_add]; grind
  have h2 : (2 : Int) ^ (m + 1) = 2 * 2 ^ m := by rw [Int.pow_succ]; grind
  rw [h1, h2]
  grind

/-! ### Sums of `BitVec` rows -/

/-- `Σ_{i<n} f i` in `BitVec P`. -/
def bsum {P : Nat} (n : Nat) (f : Nat → BitVec P) : BitVec P := BitVec.ofInt P (isum n (fun i => (f i).toInt))

@[simp] theorem bsum_zero {P : Nat} (f : Nat → BitVec P) : bsum 0 f = 0#P := by
  simp [bsum]

theorem bsum_succ {P : Nat} (n : Nat) (f : Nat → BitVec P) : bsum (n + 1) f = bsum n f + f n := by
  rw [bsum, isum_succ, ofInt_add, ofInt_toInt]; rfl

theorem bsum_congr {P n : Nat} {f g : Nat → BitVec P} (h : ∀ x, x < n → f x = g x) : bsum n f = bsum n g := by
  unfold bsum; rw [isum_congr (fun x hx => by rw [h x hx])]

theorem bsum_ofInt {P : Nat} (n : Nat) (x : Nat → Int) : bsum n (fun i => BitVec.ofInt P (x i)) = BitVec.ofInt P (isum n x) := by
  induction n with
  | zero => simp
  | succ n ih => rw [bsum_succ, ih, isum_succ, ofInt_add]

theorem bsum_eq_ofInt {P : Nat} (n : Nat) (f : Nat → BitVec P) : bsum n f = bsum n (fun i => BitVec.ofInt P (f i).toInt) := by
  simp only [ofInt_toInt]

theorem bsum_rowMajor {P : Nat} (n k : Nat) (f : Nat → BitVec P) :
    bsum (n * k) f = bsum n (fun g => bsum k (fun r => f (g * k + r))) := by
  conv => rhs; unfold bsum
  rw [← bsum_ofInt, bsum]
  simp only [ofInt_toInt]
  rw [bsum_ofInt, isum_rowMajor]

theorem bsum_comm {P : Nat} (n k : Nat) (f : Nat → Nat → BitVec P) :
    bsum n (fun g => bsum k (fun r => f g r)) = bsum k (fun r => bsum n (fun g => f g r)) := by
  unfold bsum
  rw [← bsum_ofInt n, ← bsum_ofInt k]
  simp only [ofInt_toInt]
  rw [bsum_ofInt, bsum_ofInt, isum_comm]

theorem bsum_zeros_above {P k n : Nat} {f : Nat → BitVec P} (hk : k ≤ n) (h : ∀ x, k ≤ x → x < n → f x = 0#P) :
    bsum n f = bsum k f := by
  unfold bsum; rw [isum_of_zero_above hk (fun x h1 h2 => by rw [h x h1 h2, toInt_zero])]

theorem bsum_two {P : Nat} (f : Nat → BitVec P) : bsum 2 f = f 0 + f 1 := by
  rw [bsum_succ, bsum_succ, bsum_zero, BitVec.zero_add]

theorem bsum_four {P : Nat} (f : Nat → BitVec P) : bsum 4 f = f 0 + f 1 + f 2 + f 3 := by
  rw [bsum_succ, bsum_succ, bsum_succ, bsum_succ, bsum_zero, BitVec.zero_add]

/-- One CSA level: pairs of outputs sum to quadruples of inputs. -/
theorem bsum_level {P : Nat} (n : Nat) (s d : Nat → BitVec P)
    (h : ∀ q, q < n → d (q * 2) + d (q * 2 + 1) = s (q * 4) + s (q * 4 + 1) + s (q * 4 + 2) + s (q * 4 + 3)) :
    bsum (n * 2) d = bsum (n * 4) s := by
  rw [bsum_rowMajor, bsum_rowMajor]
  apply bsum_congr; intro q hq
  rw [bsum_two, bsum_four]; simp only [Nat.add_zero]; exact h q hq

/-! ### CSA (from record f3d94dfa1c6a) -/

private theorem xor_div2 (a b : Nat) : (a ^^^ b) / 2 = (a / 2) ^^^ (b / 2) := by
  apply Nat.eq_of_testBit_eq; intro i
  simp [Nat.testBit_div_two, Nat.testBit_xor]

private theorem and_div2 (a b : Nat) : (a &&& b) / 2 = (a / 2) &&& (b / 2) := by
  apply Nat.eq_of_testBit_eq; intro i
  simp [Nat.testBit_div_two, Nat.testBit_and]

private theorem or_div2 (a b : Nat) : (a ||| b) / 2 = (a / 2) ||| (b / 2) := by
  apply Nat.eq_of_testBit_eq; intro i
  simp [Nat.testBit_div_two, Nat.testBit_or]

private theorem xor_mod2 (a b : Nat) : (a ^^^ b) % 2 = (a % 2) ^^^ (b % 2) := by
  have h := Nat.testBit_xor a b 0
  simp only [Nat.testBit_zero] at h
  have ha : a % 2 = 0 ∨ a % 2 = 1 := by omega
  have hb : b % 2 = 0 ∨ b % 2 = 1 := by omega
  have hab : (a ^^^ b) % 2 = 0 ∨ (a ^^^ b) % 2 = 1 := by omega
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> rcases hab with hab | hab <;> simp_all

private theorem and_mod2 (a b : Nat) : (a &&& b) % 2 = (a % 2) &&& (b % 2) := by
  have h := Nat.testBit_and a b 0
  simp only [Nat.testBit_zero] at h
  have ha : a % 2 = 0 ∨ a % 2 = 1 := by omega
  have hb : b % 2 = 0 ∨ b % 2 = 1 := by omega
  have hab : (a &&& b) % 2 = 0 ∨ (a &&& b) % 2 = 1 := by omega
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> rcases hab with hab | hab <;> simp_all

private theorem or_mod2 (a b : Nat) : (a ||| b) % 2 = (a % 2) ||| (b % 2) := by
  have h := Nat.testBit_or a b 0
  simp only [Nat.testBit_zero] at h
  have ha : a % 2 = 0 ∨ a % 2 = 1 := by omega
  have hb : b % 2 = 0 ∨ b % 2 = 1 := by omega
  have hab : (a ||| b) % 2 = 0 ∨ (a ||| b) % 2 = 1 := by omega
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> rcases hab with hab | hab <;> simp_all

theorem csa32_nat (a b c : Nat) :
    (a ^^^ b ^^^ c) + 2 * ((a &&& b) ||| (a &&& c) ||| (b &&& c)) = a + b + c := by
  induction a using Nat.strongRecOn generalizing b c with
  | ind a ih =>
    by_cases ha : a = 0
    · subst ha
      induction b using Nat.strongRecOn generalizing c with
      | ind b ihb =>
        by_cases hb : b = 0
        · subst hb; simp
        · have hb' : b / 2 < b := Nat.div_lt_self (by omega) (by omega)
          have hrec := ihb (b / 2) hb' (c / 2)
          have hxor : (b ^^^ c) = 2 * ((b / 2) ^^^ (c / 2)) + ((b % 2) ^^^ (c % 2)) := by
            have h1 := Nat.div_add_mod (b ^^^ c) 2
            rw [xor_div2, xor_mod2] at h1; omega
          have hand : (b &&& c) = 2 * ((b / 2) &&& (c / 2)) + ((b % 2) &&& (c % 2)) := by
            have h1 := Nat.div_add_mod (b &&& c) 2
            rw [and_div2, and_mod2] at h1; omega
          have h0 : ((b % 2) ^^^ (c % 2)) + 2 * ((b % 2) &&& (c % 2)) = b % 2 + c % 2 := by
            have : b % 2 = 0 ∨ b % 2 = 1 := by omega
            have : c % 2 = 0 ∨ c % 2 = 1 := by omega
            rcases ‹b % 2 = 0 ∨ b % 2 = 1› with h | h <;> rcases ‹c % 2 = 0 ∨ c % 2 = 1› with h' | h' <;> simp [h, h']
          have hb2 := Nat.div_add_mod b 2
          have hc2 := Nat.div_add_mod c 2
          simp only [Nat.zero_xor, Nat.zero_and, Nat.zero_or, Nat.zero_add] at hrec ⊢
          omega
    · have ha' : a / 2 < a := Nat.div_lt_self (by omega) (by omega)
      have hrec := ih (a / 2) ha' (b / 2) (c / 2)
      have hxor : (a ^^^ b ^^^ c) = 2 * ((a / 2) ^^^ (b / 2) ^^^ (c / 2)) + ((a % 2) ^^^ (b % 2) ^^^ (c % 2)) := by
        have h1 := Nat.div_add_mod (a ^^^ b ^^^ c) 2
        rw [xor_div2, xor_div2, xor_mod2, xor_mod2] at h1; omega
      have hcar : ((a &&& b) ||| (a &&& c) ||| (b &&& c)) =
          2 * (((a / 2) &&& (b / 2)) ||| ((a / 2) &&& (c / 2)) ||| ((b / 2) &&& (c / 2))) +
          (((a % 2) &&& (b % 2)) ||| ((a % 2) &&& (c % 2)) ||| ((b % 2) &&& (c % 2))) := by
        have h1 := Nat.div_add_mod ((a &&& b) ||| (a &&& c) ||| (b &&& c)) 2
        rw [or_div2, or_div2, and_div2, and_div2, and_div2,
            or_mod2, or_mod2, and_mod2, and_mod2, and_mod2] at h1
        omega
      have h0 : ((a % 2) ^^^ (b % 2) ^^^ (c % 2)) +
          2 * (((a % 2) &&& (b % 2)) ||| ((a % 2) &&& (c % 2)) ||| ((b % 2) &&& (c % 2))) =
          a % 2 + b % 2 + c % 2 := by
        have ha2 : a % 2 = 0 ∨ a % 2 = 1 := by omega
        have hb2 : b % 2 = 0 ∨ b % 2 = 1 := by omega
        have hc2 : c % 2 = 0 ∨ c % 2 = 1 := by omega
        rcases ha2 with h1 | h1 <;> rcases hb2 with h2 | h2 <;> rcases hc2 with h3 | h3 <;> simp [h1, h2, h3]
      have ha2 := Nat.div_add_mod a 2
      have hb2 := Nat.div_add_mod b 2
      have hc2 := Nat.div_add_mod c 2
      omega

theorem csa32_add {n : Nat} (a b c : BitVec n) :
    (a ^^^ b ^^^ c) + (((a &&& b) ||| (a &&& c) ||| (b &&& c)) <<< 1) = a + b + c := by
  apply BitVec.eq_of_toNat_eq
  have hshl : ∀ (x : BitVec n), (x <<< 1).toNat = (2 * x.toNat) % 2 ^ n := fun x => by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.pow_one, Nat.mul_comm]
  rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_xor, BitVec.toNat_xor,
    hshl, BitVec.toNat_or, BitVec.toNat_or, BitVec.toNat_and, BitVec.toNat_and, BitVec.toNat_and,
    Nat.add_mod_mod, Nat.mod_add_mod, csa32_nat]

/-- Majority shifted left, as the SV `majS`. -/
abbrev majB {n : Nat} (a b c : BitVec n) : BitVec n := ((a &&& b) ||| (a &&& c) ||| (b &&& c)) <<< 1

theorem csa42_pair {n : Nat} {s0 s1 s2 s3 u v d0 d1 : BitVec n}
    (hu : u = s0 ^^^ s1 ^^^ s2) (hv : v = majB s0 s1 s2) (h0 : d0 = u ^^^ v ^^^ s3) (h1 : d1 = majB u v s3) :
    d0 + d1 = s0 + s1 + s2 + s3 := by
  subst h0 h1; rw [csa32_add u v s3, hu, hv, csa32_add]

/-! ### Signed products (from record f3d94dfa1c6a) -/

theorem setWidth_ofInt_le {w n : Nat} (h : n ≤ w) (z : Int) :
    (BitVec.ofInt w z).setWidth n = BitVec.ofInt n z := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofInt, BitVec.toNat_ofInt]
  have hdvd : ((2 ^ n : Nat) : Int) ∣ ((2 ^ w : Nat) : Int) := by
    exact_mod_cast Nat.pow_dvd_pow 2 h
  have hnn1 : 0 ≤ z % (2 ^ w : Nat) := Int.emod_nonneg z (by exact_mod_cast Nat.ne_of_gt (Nat.two_pow_pos w))
  have hnn2 : 0 ≤ z % (2 ^ n : Nat) := Int.emod_nonneg z (by exact_mod_cast Nat.ne_of_gt (Nat.two_pow_pos n))
  apply Int.ofNat.inj
  simp only [Int.ofNat_eq_natCast]
  rw [Int.natCast_emod, Int.toNat_of_nonneg hnn1, Int.toNat_of_nonneg hnn2, Int.emod_emod_of_dvd z hdvd]

theorem signExtend_eq_ofInt_toInt {w n : Nat} (x : BitVec w) :
    x.signExtend n = BitVec.ofInt n x.toInt := by
  by_cases h : w ≤ n
  · rw [← BitVec.ofInt_toInt (x := x.signExtend n), BitVec.toInt_signExtend_of_le h]
  · rw [BitVec.signExtend_eq_setWidth_of_le _ (by omega)]
    conv => lhs; rw [← BitVec.ofInt_toInt (x := x)]
    exact setWidth_ofInt_le (by omega) _

/-! ### Leaf rows of one product -/

/-- Plane `g` for general `W ≥ 1`. -/
def planeW {W : Nat} (a b : BitVec W) (g : Nat) : BitVec W :=
  ((if a.getLsbD g then b else 0#W) ^^^ (if g = W - 1 then allOnes W else 0#W)) ^^^ twoPow W (W - 1)

/-- Leaf row `g` of the product `a*b` (width `2W+2`). -/
def leafRow {W : Nat} (a b : BitVec W) (g : Nat) : BitVec (2 * W + 2) :=
  if W ≤ 8 then (if g < W then (setWidth (2 * W + 2) (planeW a b g)) <<< g else 0#(2 * W + 2))
  else (if g = 0 then a.signExtend (2 * W + 2) * b.signExtend (2 * W + 2) else 0#(2 * W + 2))

/-- The per-product bias removed by the planes. -/
def biasK (W : Nat) : Int := if W ≤ 8 then 2 ^ W - 2 ^ (2 * W - 1) else 0

theorem leafRow_sum {W : Nat} (hW : 1 ≤ W) (a b : BitVec W) :
    bsum 8 (leafRow a b) = BitVec.ofInt (2 * W + 2) (a.toInt * b.toInt - biasK W) := by
  by_cases h8 : W ≤ 8
  · obtain ⟨m, rfl⟩ : ∃ m, W = m + 1 := ⟨W - 1, by omega⟩
    have hpl : ∀ g, planeW a b g = planeB a b g := fun g => by simp [planeW, planeB]
    rw [bsum_zeros_above (k := m + 1) (by omega) (fun x h1 _ => by simp [leafRow, h8]; omega)]
    have hrow : ∀ g, g < m + 1 → leafRow a b g =
        BitVec.ofInt (2 * (m + 1) + 2) (2 ^ g * ((planeB a b g).toNat : Int)) := fun g hg => by
      simp only [leafRow, h8, hg, ite_true, hpl]
      apply BitVec.eq_of_toNat_eq
      have hlt := planeB_lt a b g
      have hp : 2 ^ (m + 1) ≤ 2 ^ (2 * (m + 1) + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      have hprod : 2 ^ g * (planeB a b g).toNat < 2 ^ (2 * (m + 1) + 2) := by
        calc 2 ^ g * (planeB a b g).toNat < 2 ^ g * 2 ^ (m + 1) :=
              Nat.mul_lt_mul_of_pos_left hlt (Nat.two_pow_pos g)
          _ = 2 ^ (g + (m + 1)) := (Nat.pow_add 2 g (m + 1)).symm
          _ ≤ 2 ^ (2 * (m + 1) + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      rw [toNat_shiftLeft, toNat_setWidth, Nat.mod_eq_of_lt (a := (planeB a b g).toNat) (by omega), Nat.shiftLeft_eq, Nat.mul_comm,
        Nat.mod_eq_of_lt hprod]
      have : (2 : Int) ^ g * ((planeB a b g).toNat : Int) = ((2 ^ g * (planeB a b g).toNat : Nat) : Int) := by
        push_cast; rfl
      rw [this, ofInt_natCast, toNat_ofNat, Nat.mod_eq_of_lt hprod]
    rw [bsum_congr hrow, bsum_ofInt, planeB_sum]
    simp only [biasK, h8, ite_true]
    congr 1
    have : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
    rw [this]; omega
  · rw [bsum_zeros_above (k := 1) (by omega) (fun x h1 _ => by simp [leafRow, h8]; omega)]
    simp only [bsum_succ, bsum_zero, BitVec.zero_add, leafRow, h8, ite_false, ite_true, biasK, Int.sub_zero]
    rw [signExtend_eq_ofInt_toInt, signExtend_eq_ofInt_toInt, ← ofInt_mul]

/-! ### One cell: 32 leaf rows → CSA chain → `sm` -/

theorem cell_leaf_sum {W : Nat} (hW : 1 ≤ W) (a b : Nat → BitVec W) (t0 : Nat → BitVec (2 * W + 2))
    (h : ∀ g kk, g < 8 → kk < 4 → t0 (g * 4 + kk) = leafRow (a kk) (b kk) g) :
    bsum 32 t0 = BitVec.ofInt (2 * W + 2) (isum 4 (fun kk => (a kk).toInt * (b kk).toInt) - 4 * biasK W) := by
  rw [show 32 = 8 * 4 from rfl, bsum_rowMajor]
  rw [bsum_congr (fun g hg => bsum_congr (fun kk hk => h g kk hg hk)), bsum_comm]
  rw [bsum_congr (fun kk _ => leafRow_sum hW (a kk) (b kk)), bsum_ofInt]
  congr 1
  rw [isum_congr (g := fun kk => (a kk).toInt * (b kk).toInt + (-biasK W)) (fun _ _ => by omega), isum_add]
  simp only [isum_succ, isum_zero]; omega

theorem csa_chain {P : Nat} (t0 t1 t2 t3 t4 : Nat → BitVec P)
    (h1 : ∀ q, q < 8 → t1 (q * 2) + t1 (q * 2 + 1) = t0 (q * 4) + t0 (q * 4 + 1) + t0 (q * 4 + 2) + t0 (q * 4 + 3))
    (h2 : ∀ q, q < 4 → t2 (q * 2) + t2 (q * 2 + 1) = t1 (q * 4) + t1 (q * 4 + 1) + t1 (q * 4 + 2) + t1 (q * 4 + 3))
    (h3 : ∀ q, q < 2 → t3 (q * 2) + t3 (q * 2 + 1) = t2 (q * 4) + t2 (q * 4 + 1) + t2 (q * 4 + 2) + t2 (q * 4 + 3))
    (h4 : ∀ q, q < 1 → t4 (q * 2) + t4 (q * 2 + 1) = t3 (q * 4) + t3 (q * 4 + 1) + t3 (q * 4 + 2) + t3 (q * 4 + 3)) :
    t4 0 + t4 1 = bsum 32 t0 := by
  have e4 := bsum_level 1 t3 t4 h4
  have e3 := bsum_level 2 t2 t3 h3
  have e2 := bsum_level 4 t1 t2 h2
  have e1 := bsum_level 8 t0 t1 h1
  simp only [Nat.reduceMul] at e1 e2 e3 e4
  rw [← bsum_two, e4, e3, e2, e1]

theorem twoPow_ofInt (w n : Nat) : twoPow w n = BitVec.ofInt w (2 ^ n) := by
  rw [show (2 : Int) ^ n = ((2 ^ n : Nat) : Int) by push_cast; rfl, ofInt_natCast]
  apply eq_of_toNat_eq; simp [toNat_twoPow]

theorem shl_ofInt (w k : Nat) (z : Int) : (BitVec.ofInt w z) <<< k = BitVec.ofInt w (z * 2 ^ k) := by
  rw [shiftLeft_eq_mul_twoPow, twoPow_ofInt, ← ofInt_mul]

theorem ofInt_sub' (n : Nat) (x y : Int) : BitVec.ofInt n (x - y) = BitVec.ofInt n x - BitVec.ofInt n y := by
  rw [BitVec.eq_sub_iff_add_eq, ← ofInt_add, Int.sub_add_cancel]

/-- The SV correction constant `K` (width `2W+3`). -/
def kB (W : Nat) : BitVec (2 * W + 3) :=
  if W ≤ 8 then ((1#(2 * W + 3) <<< W) - ((1#(2 * W + 3) <<< (W - 1)) <<< W)) <<< 2 else 0#(2 * W + 3)

theorem kB_val {W : Nat} (hW : 1 ≤ W) : (kB W).setWidth (2 * W + 2) = BitVec.ofInt (2 * W + 2) (4 * biasK W) := by
  unfold kB biasK
  by_cases h8 : W ≤ 8
  · simp only [h8, ite_true]
    have h1 : (1#(2 * W + 3)) = BitVec.ofInt (2 * W + 3) 1 := rfl
    rw [h1, shl_ofInt, shl_ofInt, shl_ofInt, ← ofInt_sub', shl_ofInt, setWidth_ofInt_le (by omega)]
    congr 1
    have : (2 : Int) ^ (W - 1) * 2 ^ W = 2 ^ (2 * W - 1) := by
      rw [← Int.pow_add]; congr 1; omega
    rw [Int.one_mul, Int.one_mul, this]
    have h4 : (2 : Int) ^ 2 = 4 := rfl
    rw [h4]; grind
  · simp only [h8, ite_false]
    apply eq_of_toNat_eq; simp

/-- The SV `sm` adder: `(r0 + r1 + K)` via a 3:2 CSA in `P+1` bits, truncated to `P`. -/
theorem sm_add {P : Nat} (r0 r1 : BitVec P) (K : BitVec (P + 1)) :
    ((r0.setWidth (P + 1) ^^^ r1.setWidth (P + 1) ^^^ K) + majB (r0.setWidth (P + 1)) (r1.setWidth (P + 1)) K).setWidth P =
      r0 + r1 + K.setWidth P := by
  rw [csa32_add, BitVec.setWidth_add _ _ (by omega), BitVec.setWidth_add _ _ (by omega),
    BitVec.setWidth_setWidth_of_le _ (by omega), BitVec.setWidth_setWidth_of_le _ (by omega),
    BitVec.setWidth_eq, BitVec.setWidth_eq]

/-- A full cell: if the leaf rows and CSA levels are as built, `sm = Σ_kk a_kk * b_kk`. -/
theorem cell_sm {W : Nat} (hW : 1 ≤ W) (a b : Nat → BitVec W) (t0 t1 t2 t3 t4 : Nat → BitVec (2 * W + 2))
    (hl : ∀ g kk, g < 8 → kk < 4 → t0 (g * 4 + kk) = leafRow (a kk) (b kk) g)
    (h1 : ∀ q, q < 8 → t1 (q * 2) + t1 (q * 2 + 1) = t0 (q * 4) + t0 (q * 4 + 1) + t0 (q * 4 + 2) + t0 (q * 4 + 3))
    (h2 : ∀ q, q < 4 → t2 (q * 2) + t2 (q * 2 + 1) = t1 (q * 4) + t1 (q * 4 + 1) + t1 (q * 4 + 2) + t1 (q * 4 + 3))
    (h3 : ∀ q, q < 2 → t3 (q * 2) + t3 (q * 2 + 1) = t2 (q * 4) + t2 (q * 4 + 1) + t2 (q * 4 + 2) + t2 (q * 4 + 3))
    (h4 : ∀ q, q < 1 → t4 (q * 2) + t4 (q * 2 + 1) = t3 (q * 4) + t3 (q * 4 + 1) + t3 (q * 4 + 2) + t3 (q * 4 + 3)) :
    t4 0 + t4 1 + (kB W).setWidth (2 * W + 2) =
      BitVec.ofInt (2 * W + 2) (isum 4 (fun kk => (a kk).toInt * (b kk).toInt)) := by
  rw [csa_chain t0 t1 t2 t3 t4 h1 h2 h3 h4, cell_leaf_sum hW a b t0 hl, kB_val hW, ← ofInt_add]
  congr 1; omega

end Submission
end

/-! ===== Eval ===== -/
section
open LeanModels.Sv SvGolf SvGolf.Cycle

namespace Submission
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

theorem LVec.and_ofBitVec_cast {n m : Nat} (x : BitVec n) (y : BitVec m) (h : n = m) :
    (LVec.ofBitVec x).and (LVec.ofBitVec y) = LVec.ofBitVec (x.cast h &&& y) := by
  subst h; simp

theorem LVec.xor_ofBitVec_cast {n m : Nat} (x : BitVec n) (y : BitVec m) (h : n = m) :
    (LVec.ofBitVec x).xor (LVec.ofBitVec y) = LVec.ofBitVec (x.cast h ^^^ y) := by
  subst h; simp

theorem l0_eq : (⟨#[.l0]⟩ : LVec) = LVec.ofBitVec 0#1 := by decide
theorem l1_eq : (⟨#[.l1]⟩ : LVec) = LVec.ofBitVec 1#1 := by decide

theorem abit_eval {N W i g kk : Nat} {S : SvState} {SA : BitVec ((N * N + 3) * W)}
    (hsa : SvState.lookup S "sa" = some (.ofBitVec SA))
    (ha : (i * N + kk) * W + W ≤ (N * N + 3) * W) (hg : g < W) (hg8 : g < 8) :
    evalPure2 S (abitE N W i g kk) = .ok (LVec.ofBitVec (BitVec.ofBool ((SA.extractLsb' ((i * N + kk) * W) W).getLsbD g))) := by
  simp (disch := omega) [abitE, evalPure2, readSignal, hsa, zs, oneP, sl, c32, l0_eq, l1_eq,
    LVec.ofInt_eq_ofBitVec, LVec.extract_ofBitVec, LVec.and_ofBitVec_cast, evalBinOp, SvGolf.LVec.shl_ofBitVec]
  congr 1
  rw [show g % 4294967296 = g by omega]
  cases h : SA[(i * N + kk) * W + g]
  · simp only [Bool.not_eq_false', decide_eq_true_eq]
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    simp [BitVec.getLsbD_append, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_replicate]
    intro h1 h2 _ h4 h5
    obtain rfl : k = g := by omega
    rw [BitVec.getLsbD_eq_getElem (by omega)] at h2
    simp_all
  · simp only [Bool.not_eq_true', decide_eq_false_iff_not]
    intro hX
    have := congrArg (fun x => x.getLsbD g) hX
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_cast, BitVec.getLsbD_append, BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_extractLsb', BitVec.getLsbD_zero, hg, decide_true, ite_true, Nat.sub_self] at this
    simp [show ¬ (g < g) by omega] at this
    exact absurd (this (by rw [BitVec.getLsbD_eq_getElem (by omega)]; exact h)) (by omega)

theorem ofBitVec_eq_bits {n m : Nat} (x : BitVec n) (y : BitVec m) (h : n = m)
    (hb : ∀ k, k < n → x.getLsbD k = y.getLsbD k) : LVec.ofBitVec x = LVec.ofBitVec y := by
  subst h; congr 1; exact BitVec.eq_of_getLsbD_eq hb

theorem plane_eval {N W i j g kk : Nat} {S : SvState} {SA : BitVec ((N * N + 3) * W)} {SB : BitVec ((N * N + 3 * N) * W)}
    (hsa : SvState.lookup S "sa" = some (.ofBitVec SA)) (hsb : SvState.lookup S "sb" = some (.ofBitVec SB))
    (ha : (i * N + kk) * W + W ≤ (N * N + 3) * W) (hb : (kk * N + j) * W + W ≤ (N * N + 3 * N) * W)
    (hg : g < W) (hg8 : g < 8) (hW : W ≤ 127) :
    evalPure2 S (planeE N W i j g kk) = .ok (LVec.ofBitVec
      ((BitVec.setWidth (2 * W + 2) (planeW (SA.extractLsb' ((i * N + kk) * W) W) (SB.extractLsb' ((kk * N + j) * W) W) g)) <<< g)) := by
  have hab := abit_eval hsa ha hg hg8
  simp (disch := omega) [planeE, evalPure2, readSignal, hsa, hsb, hab, zs, sl, c32, l0_eq, l1_eq,
    LVec.ofInt_eq_ofBitVec, LVec.extract_ofBitVec, LVec.and_ofBitVec_cast, LVec.xor_ofBitVec_cast, evalBinOp,
    SvGolf.LVec.shl_ofBitVec, LVec.shr_ofBitVec, evalUnaryOp]
  have hd : decide (BitVec.ofNat 32 g = BitVec.ofNat 32 W - 1#32) = decide (g = W - 1) := by
    congr 1; apply propext; rw [← BitVec.toNat_inj, BitVec.toNat_sub]; simp; omega
  rw [hd, Nat.mod_eq_of_lt (by omega : g < 4294967296)]
  apply ofBitVec_eq_bits _ _ (by omega)
  intro k hk
  simp [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_append, BitVec.getLsbD_xor, BitVec.getLsbD_and,
    BitVec.getLsbD_replicate, planeW, BitVec.getLsbD_setWidth, BitVec.getLsbD_twoPow]
  rw [← BitVec.getLsbD_eq_getElem (by omega)]
  have e1 : (k - g) % 1 = 0 := Nat.mod_one _
  have e2 : W - 1 < W := by omega
  simp only [e1, e2, hg, true_and, decide_true]
  by_cases h1 : k < g
  · simp [h1]
  · by_cases h2 : k - g < W
    · have h4 : k < W + 2 + W := by omega
      have h5 : k < 2 * W + 2 := by omega
      have h6 : k - g < 2 * W + 2 := by omega
      by_cases h7 : k - g = W - 1
      · have h8 : ¬ (1 + (k - g) < W) := by omega
        by_cases h3 : g = W - 1
        · obtain rfl : W = g + 1 := by omega
          cases hA : SA.getLsbD ((i * N + kk) * (g + 1) + g) <;>
            simp (disch := omega) [decide_eq_true, decide_eq_false, h1, h2, h4, h5, h6, h7, h8, hA, BitVec.getLsbD_extractLsb']
        · cases hA : SA.getLsbD ((i * N + kk) * W + g) <;>
            simp (disch := omega) [decide_eq_true, decide_eq_false, h1, h2, h3, h4, h5, h6, h7, h8, hA, BitVec.getLsbD_extractLsb']
      · have h8 : 1 + (k - g) < W := by omega
        have h9 : ¬ (W - 1 = k - g) := by omega
        by_cases h3 : g = W - 1
        · obtain rfl : W = g + 1 := by omega
          cases hA : SA.getLsbD ((i * N + kk) * (g + 1) + g) <;>
            simp (disch := omega) [decide_eq_true, decide_eq_false, h1, h2, h4, h5, h6, h7, h8, h9, hA, BitVec.getLsbD_extractLsb']
        · cases hA : SA.getLsbD ((i * N + kk) * W + g) <;>
            simp (disch := omega) [decide_eq_true, decide_eq_false, h1, h2, h3, h4, h5, h6, h7, h8, h9, hA, BitVec.getLsbD_extractLsb']
    · simp (disch := omega) [h1, h2, decide_eq_true, decide_eq_false]


theorem ofBitVec_mul_sext_congr {w n m : Nat} (h : n = m) (a b : BitVec w) :
    LVec.ofBitVec (a.signExtend n * b.signExtend n) = LVec.ofBitVec (a.signExtend m * b.signExtend m) := by
  subst h; rfl

theorem toInt?_ofBitVec {w : Nat} (x : BitVec w) :
    (LVec.ofBitVec x).toInt? = some x.toInt := by
  rw [LVec.toInt?, LVec.toNat?_ofBitVec, LVec.width_ofBitVec]
  cases w with
  | zero =>
    have hx0 : x.toNat = 0 := by have := x.isLt; omega
    simp [BitVec.toInt, hx0]
  | succ w' =>
    simp only [Nat.add_sub_cancel, beq_iff_eq, Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte]
    rw [BitVec.toInt_eq_toNat_cond]
    have hpow : 2 ^ (w' + 1) = 2 * 2 ^ w' := by rw [Nat.pow_succ]; omega
    by_cases h : x.toNat < 2 ^ w'
    · simp [h, show 2 * x.toNat < 2 ^ (w' + 1) by omega]
    · simp [h, show ¬ (2 * x.toNat < 2 ^ (w' + 1)) by omega]

theorem toInt_ofNat32 {n : Nat} (h : n < 2 ^ 31) : (BitVec.ofNat 32 n).toInt = n := by
  rw [BitVec.toInt_eq_toNat_cond]; simp; split <;> omega

theorem prod_eval {N W i j kk : Nat} {S : SvState} {SA : BitVec ((N * N + 3) * W)} {SB : BitVec ((N * N + 3 * N) * W)}
    (hsa : SvState.lookup S "sa" = some (.ofBitVec SA)) (hsb : SvState.lookup S "sb" = some (.ofBitVec SB))
    (ha : (i * N + kk) * W + W ≤ (N * N + 3) * W) (hb : (kk * N + j) * W + W ≤ (N * N + 3 * N) * W) (hW : 1 ≤ W) :
    evalPure2 S (prodE N W i j kk) = .ok (LVec.ofBitVec
      ((SA.extractLsb' ((i * N + kk) * W) W).signExtend (2 * W + 2) *
        (SB.extractLsb' ((kk * N + j) * W) W).signExtend (2 * W + 2))) := by
  simp (disch := omega) only [prodE, evalPure2, readSignal, hsa, hsb, sl, Pure2.res_ok_bind, Pure2.res_pure_eq,
    LVec.extract_ofBitVec, evalPures2, LVec.concatMany_singleton, LVec.concatMany_cons_cons, LVec.replVec_ofBitVec,
    LVec.concat_ofBitVec]
  rw [LVec.ofBitVec_replicate_append_eq_signExtend hW SA (W + 2) rfl,
    LVec.ofBitVec_replicate_append_eq_signExtend hW SB (W + 2) rfl]
  simp only [evalBinOp, LVec.mul_ofBitVec]
  exact congrArg Res.ok (ofBitVec_mul_sext_congr (by omega) _ _)

theorem zs_eval (S : SvState) (n : Nat) : evalPure2 S (zs n) = .ok (LVec.ofBitVec 0#n) := by
  simp only [zs, evalPure2, l0_eq, Pure2.res_ok_bind, Pure2.res_pure_eq, evalPures2, LVec.concatMany_singleton,
    LVec.replVec_ofBitVec]
  exact congrArg Res.ok (ofBitVec_eq_bits _ _ (by omega) (fun k hk => by rw [BitVec.getLsbD_replicate]; simp))

theorem replVec_l0 (n : Nat) : LVec.replVec n ⟨#[Logic.l0]⟩ = LVec.ofBitVec 0#n := by
  rw [l0_eq, LVec.replVec_ofBitVec]
  exact ofBitVec_eq_bits _ _ (by omega) (fun k hk => by rw [BitVec.getLsbD_replicate]; simp)

theorem ofNat32_ne0 {g : Nat} (h0 : g ≠ 0) (h : g < 2 ^ 32) : BitVec.ofNat 32 g ≠ 0#32 := by
  intro he; have := congrArg BitVec.toNat he; simp at this; omega

theorem plane_ok {N W i j g kk : Nat} {S : SvState} {SA : BitVec ((N * N + 3) * W)} {SB : BitVec ((N * N + 3 * N) * W)}
    (hsa : SvState.lookup S "sa" = some (.ofBitVec SA)) (hsb : SvState.lookup S "sb" = some (.ofBitVec SB))
    (ha : (i * N + kk) * W + W ≤ (N * N + 3) * W) (hb : (kk * N + j) * W + W ≤ (N * N + 3 * N) * W) :
    ∃ x, evalPure2 S (planeE N W i j g kk) = .ok x := by
  simp (disch := omega) [planeE, abitE, evalPure2, readSignal, hsa, hsb, zs, oneP, sl, c32, l0_eq, l1_eq,
    LVec.ofInt_eq_ofBitVec, LVec.extract_ofBitVec, LVec.and_ofBitVec_cast, LVec.xor_ofBitVec_cast, evalBinOp,
    SvGolf.LVec.shl_ofBitVec, LVec.shr_ofBitVec, evalUnaryOp]

/-- One leaf row, `rhs` of `pLeaf`. -/
theorem leaf_eval {N W i j g kk : Nat} {S : SvState} {SA : BitVec ((N * N + 3) * W)} {SB : BitVec ((N * N + 3 * N) * W)}
    (hsa : SvState.lookup S "sa" = some (.ofBitVec SA)) (hsb : SvState.lookup S "sb" = some (.ofBitVec SB))
    (ha : (i * N + kk) * W + W ≤ (N * N + 3) * W) (hb : (kk * N + j) * W + W ≤ (N * N + 3 * N) * W)
    (hg8 : g < 8) (hW : 1 ≤ W) (hW127 : W ≤ 127) :
    evalPure2 S (.ternary (condW8 W)
      (.ternary (.scmp .lt (c32 g) (c32 W)) (planeE N W i j g kk) (zs (2 * W + 2)))
      (.ternary (.binary .eq (c32 g) (c32 0)) (prodE N W i j kk) (zs (2 * W + 2)))) =
    .ok (LVec.ofBitVec (leafRow (SA.extractLsb' ((i * N + kk) * W) W) (SB.extractLsb' ((kk * N + j) * W) W) g)) := by
  by_cases h8 : W ≤ 8
  · by_cases hgW : g < W
    · have hp := plane_eval (j := j) hsa hsb ha hb hgW hg8 hW127
      simp (disch := omega) [evalPure2, hp, prod_eval hsa hsb ha hb hW, leafRow, h8, hgW, c32, LVec.ofInt_eq_ofBitVec,
        toInt?_ofBitVec, toInt_ofNat32, l0_eq, show ((W : Int) ≤ 8) by omega, show ((g : Int) < W) by omega]
    · obtain ⟨xp, hxp⟩ := plane_ok (g := g) hsa hsb ha hb
      simp (disch := omega) [evalPure2, prod_eval hsa hsb ha hb hW, hxp, zs_eval, replVec_l0, leafRow, h8, hgW, c32,
        LVec.ofInt_eq_ofBitVec, toInt?_ofBitVec, toInt_ofNat32, show ((W : Int) ≤ 8) by omega,
        show ¬ ((g : Int) < W) by omega]
  · obtain ⟨xp, hxp⟩ := plane_ok (g := g) hsa hsb ha hb
    by_cases hg0 : g = 0
    · subst hg0
      simp (disch := omega) [evalPure2, prod_eval hsa hsb ha hb hW, leafRow, h8, c32, LVec.ofInt_eq_ofBitVec,
        toInt?_ofBitVec, toInt_ofNat32, hxp, zs_eval, replVec_l0, ofNat32_ne0, show ¬ ((W : Int) ≤ 8) by omega]
    · simp (disch := omega) [evalPure2, prod_eval hsa hsb ha hb hW, leafRow, h8, hg0, c32, LVec.ofInt_eq_ofBitVec,
        toInt?_ofBitVec, toInt_ofNat32, hxp, zs_eval, replVec_l0, ofNat32_ne0, show ¬ ((W : Int) ≤ 8) by omega]

/-! ### CSA levels -/

theorem row_eval {S : SvState} {n : String} {y : LVec} {lo w : Nat} {x : BitVec w}
    (hy : SvState.lookup S n = some y) (hx : y.extract lo w = LVec.ofBitVec x) :
    evalPure2 S (sl n lo w) = .ok (LVec.ofBitVec x) := by
  simp [sl, evalPure2, readSignal, hy, hx]

theorem xor3_eval {S : SvState} {a b c : Expr2} {w : Nat} {x y z : BitVec w}
    (ha : evalPure2 S a = .ok (LVec.ofBitVec x)) (hb : evalPure2 S b = .ok (LVec.ofBitVec y))
    (hc : evalPure2 S c = .ok (LVec.ofBitVec z)) :
    evalPure2 S (xor3 a b c) = .ok (LVec.ofBitVec (x ^^^ y ^^^ z)) :=
  evalPure2_xor_ofBitVec (evalPure2_xor_ofBitVec ha hb) hc

theorem majS_eval {S : SvState} {a b c : Expr2} {w : Nat} {x y z : BitVec w}
    (ha : evalPure2 S a = .ok (LVec.ofBitVec x)) (hb : evalPure2 S b = .ok (LVec.ofBitVec y))
    (hc : evalPure2 S c = .ok (LVec.ofBitVec z)) :
    evalPure2 S (majS a b c) = .ok (LVec.ofBitVec (majB x y z)) := by
  have hm : evalPure2 S (maj3 a b c) = _ := evalPure2_or_ofBitVec (evalPure2_or_ofBitVec
    (evalPure2_and_ofBitVec ha hb) (evalPure2_and_ofBitVec ha hc)) (evalPure2_and_ofBitVec hb hc)
  have hl : evalPure2 S (c32 1) = .ok (LVec.ofBitVec (BitVec.ofInt 32 1)) := by
    rw [c32, LVec.ofInt_eq_ofBitVec]; rfl
  simp only [majS, evalPure2_binary, hm, hl, Pure2.res_ok_bind, Pure2.res_pure_eq, evalBinOp, SvGolf.LVec.shl_ofBitVec]
  rfl

/-- Rows `c*n + r`, `r < n`, of a packed signal are the known `f r`. -/
def Known (P c n : Nat) (y : LVec) (f : Nat → BitVec P) : Prop :=
  ∀ r, r < n → y.extract ((c * n + r) * P) P = LVec.ofBitVec (f r)

/-- The outputs of a CSA level from rows `fs`. -/
def lvOut {P : Nat} (fs : Nat → BitVec P) (r : Nat) : BitVec P :=
  let q := r / 2
  let u := fs (q * 4) ^^^ fs (q * 4 + 1) ^^^ fs (q * 4 + 2)
  let v := majB (fs (q * 4)) (fs (q * 4 + 1)) (fs (q * 4 + 2))
  if r % 2 = 0 then u ^^^ v ^^^ fs (q * 4 + 3) else majB u v (fs (q * 4 + 3))

theorem lvOut_sum {P : Nat} (fs : Nat → BitVec P) (n : Nat) :
    bsum (n * 2) (lvOut fs) = bsum (n * 4) fs := by
  apply bsum_level; intro q _
  have h0 : (q * 2) / 2 = q := by omega
  have h1 : (q * 2 + 1) / 2 = q := by omega
  simp only [lvOut, h0, h1, show (q * 2) % 2 = 0 by omega, show (q * 2 + 1) % 2 = 1 by omega, ite_true,
    show (1 : Nat) ≠ 0 by omega, ite_false]
  exact csa42_pair rfl rfl rfl rfl

/-- One CSA level at a fixpoint. -/
theorem lv_fix {S : SvState} {s u v d : String} {W c n : Nat} {ys yu yv yd : LVec}
    {fs : Nat → BitVec (2 * W + 2)}
    (hfx : ∀ p ∈ (List.range n).flatMap (lvProcs s u v d W (n * 4) n (n * 2) c), commitNba2 S (combUpd S p) = S)
    (hs : SvState.lookup S s = some ys) (hu : SvState.lookup S u = some yu) (hv : SvState.lookup S v = some yv)
    (hd : SvState.lookup S d = some yd)
    (wu : (c + 1) * n * (2 * W + 2) ≤ yu.width) (wv : (c + 1) * n * (2 * W + 2) ≤ yv.width)
    (wd : (c + 1) * (n * 2) * (2 * W + 2) ≤ yd.width)
    (hk : Known (2 * W + 2) c (n * 4) ys fs) :
    Known (2 * W + 2) c (n * 2) yd (lvOut fs) := by
  intro r hr
  obtain ⟨q, hq, hrq⟩ : ∃ q, q < n ∧ (r = q * 2 ∨ r = q * 2 + 1) := ⟨r / 2, by omega, by omega⟩
  have hmem := fun p (hp : p ∈ lvProcs s u v d W (n * 4) n (n * 2) c q) =>
    hfx p (List.mem_flatMap.mpr ⟨q, List.mem_range.mpr hq, hp⟩)
  have hrow : ∀ m, m < 4 → evalPure2 S (rowE s W (c * (n * 4) + q * 4 + m)) =
      .ok (LVec.ofBitVec (fs (q * 4 + m))) := fun m hm => by
    have := hk (q * 4 + m) (by omega)
    rw [← Nat.add_assoc] at this
    exact row_eval hs this
  have hrow0 := hrow 0 (by omega)
  simp only [Nat.add_zero] at hrow0
  have eU := xor3_eval hrow0 (hrow 1 (by omega)) (hrow 2 (by omega))
  have eV := majS_eval hrow0 (hrow 1 (by omega)) (hrow 2 (by omega))
  have fit1 := fitRow (R := c + 1) (M := n) (c := c) (x := q) (2 * W + 2) (by omega) hq
  have h2 : (c + 1) * n * (2 * W + 2) = c * n * (2 * W + 2) + n * (2 * W + 2) := by
    rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
  have fU := fix_slice (hmem (lvU s u W (n * 4) n c q) (by simp [lvProcs])) eU hu (by omega)
  have fV := fix_slice (hmem (lvV s v W (n * 4) n c q) (by simp [lvProcs])) eV hv (by omega)
  simp only [LVec.resizeU_ofBitVec, BitVec.setWidth_eq] at fU fV
  have e3 := hrow 3 (by omega)
  have rU := row_eval hu fU
  have rV := row_eval hv fV
  have fit2 := fitRow (R := c + 1) (M := n * 2) (c := c) (x := q * 2 + 1) (2 * W + 2) (by omega) (by omega)
  have h3 : (c + 1) * (n * 2) * (2 * W + 2) = c * (n * 2) * (2 * W + 2) + n * 2 * (2 * W + 2) := by
    rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
  have hm : (c * (n * 2) + q * 2) * (2 * W + 2) + (2 * W + 2) ≤ (c * (n * 2) + (q * 2 + 1)) * (2 * W + 2) := by
    have : c * (n * 2) + (q * 2 + 1) = (c * (n * 2) + q * 2) + 1 := by omega
    rw [this, Nat.add_mul (c * (n * 2) + q * 2) 1, Nat.one_mul]; exact Nat.le_refl _
  rcases hrq with rfl | rfl
  · have f0 := fix_slice (hmem (lvT0 s u v d W (n * 4) n (n * 2) c q) (by simp [lvProcs]))
      (xor3_eval rU rV e3) hd (by omega)
    simp only [LVec.resizeU_ofBitVec, BitVec.setWidth_eq] at f0
    rw [f0, lvOut]
    simp only [show q * 2 / 2 = q by omega, show q * 2 % 2 = 0 by omega, ite_true]
  · have f1 := fix_slice (hmem (lvT1 s u v d W (n * 4) n (n * 2) c q) (by simp [lvProcs]))
      (majS_eval rU rV e3) hd (by
        have : c * (n * 2) + (q * 2 + 1) = c * (n * 2) + q * 2 + 1 := by omega
        rw [this] at fit2; omega)
    simp only [LVec.resizeU_ofBitVec, BitVec.setWidth_eq] at f1
    rw [← Nat.add_assoc, f1, lvOut]
    simp only [show (q * 2 + 1) / 2 = q by omega, show (q * 2 + 1) % 2 = 1 by omega, show (1 : Nat) ≠ 0 by omega,
      ite_false]

/-! ### One cell at the fixpoint -/

theorem winA_le {N W i : Nat} (m : Nat) (hm : m ≤ 3) (hi : i < N) :
    (i * N + m) * W + W ≤ (N * N + 3) * W := by
  have h1 : (i + 1) * N ≤ N * N := Nat.mul_le_mul_right N (by omega)
  rw [Nat.add_mul, Nat.one_mul] at h1
  have h : i * N + m + 1 ≤ N * N + 3 := by omega
  have h2 := Nat.mul_le_mul_right W h
  rw [Nat.add_mul (i * N + m) 1 W, Nat.one_mul] at h2
  exact h2

theorem winB_le {N W j : Nat} (m : Nat) (hm : m ≤ 3) (hj : j < N) :
    (m * N + j) * W + W ≤ (N * N + 3 * N) * W := by
  have h1 : m * N ≤ 3 * N := Nat.mul_le_mul_right N hm
  have h3 : N ≤ N * N := Nat.le_mul_self N
  have h : m * N + j + 1 ≤ N * N + 3 * N := by omega
  have h2 := Nat.mul_le_mul_right W h
  rw [Nat.add_mul (m * N + j) 1 W, Nat.one_mul] at h2
  exact h2

theorem cell_lt {N i j : Nat} (hi : i < N) (hj : j < N) : i * N + j < N * N := by
  have h1 : (i + 1) * N ≤ N * N := Nat.mul_le_mul_right N (by omega)
  rw [Nat.add_mul, Nat.one_mul] at h1; omega

theorem cell_width {N i j : Nat} (hi : i < N) (hj : j < N) (n P : Nat) :
    (i * N + j + 1) * n * P ≤ N * N * n * P :=
  Nat.mul_le_mul_right P (Nat.mul_le_mul_right n (cell_lt hi hj))

/-- **One cell of the settled wires**: the two `t4` rows plus `K` are the cell's chunk sum. -/
theorem cell_fix {N W AccW : Nat} {ins : MIns} {reg : MRegs} {w : MWires} (hfx : Fix N W AccW ins reg w)
    {SA : BitVec ((N * N + 3) * W)} {SB : BitVec ((N * N + 3 * N) * W)}
    (hsa : w.sa = .ofBitVec SA) (hsb : w.sb = .ofBitVec SB) (hW : 1 ≤ W) (hW127 : W ≤ 127)
    {i j : Nat} (hi : i < N) (hj : j < N) :
    ∃ x0 x1 : BitVec (2 * W + 2),
      w.t4.extract ((i * N + j) * 2 * (2 * W + 2)) (2 * W + 2) = .ofBitVec x0 ∧
      w.t4.extract (((i * N + j) * 2 + 1) * (2 * W + 2)) (2 * W + 2) = .ofBitVec x1 ∧
      x0 + x1 + (kB W).setWidth (2 * W + 2) = BitVec.ofInt (2 * W + 2)
        (isum 4 (fun kk => (SA.extractLsb' ((i * N + kk) * W) W).toInt * (SB.extractLsb' ((kk * N + j) * W) W).toInt)) := by
  obtain ⟨hwd, hf⟩ := hfx
  obtain ⟨-, -, w0, wu1, wv1, wt2, wt1, wu2, wv2, wt3, wu3, wv3, wt4, wu4, wv4, -⟩ := hwd
  let a : Nat → BitVec W := fun kk => SA.extractLsb' ((i * N + kk) * W) W
  let b : Nat → BitVec W := fun kk => SB.extractLsb' ((kk * N + j) * W) W
  let f0 : Nat → BitVec (2 * W + 2) := fun r => leafRow (a (r % 4)) (b (r % 4)) (r / 4)
  have hsa' : SvState.lookup (MS ins reg w) "sa" = some (.ofBitVec SA) := by rw [MS_sa, hsa]
  have hsb' : SvState.lookup (MS ins reg w) "sb" = some (.ofBitVec SB) := by rw [MS_sb, hsb]
  have k0 : Known (2 * W + 2) (i * N + j) 32 w.t0 f0 := by
    intro r hr
    have hg : r / 4 < 8 := by omega
    have hk : r % 4 < 4 := Nat.mod_lt _ (by omega)
    have hp := hf _ (cell_mem hi hj (leaf_mem (AccW := AccW) (j := j) hg hk))
    have he := leaf_eval (j := j) hsa' hsb' (winA_le (r % 4) (by omega) hi) (winB_le (r % 4) (by omega) hj) hg hW hW127
    have hfit := fitRow (R := N * N) (M := 32) (c := i * N + j) (x := r) (2 * W + 2) (cell_lt hi hj) hr
    have hr' : (i * N + j) * 32 + r / 4 * 4 + r % 4 = (i * N + j) * 32 + r := by omega
    have := fix_slice hp he (MS_t0 ins reg w) (by rw [hr', w0]; exact hfit)
    rw [hr', LVec.resizeU_ofBitVec, BitVec.setWidth_eq] at this
    exact this
  have cw := cell_width hi hj
  have k1 := lv_fix (n := 8) (fun p hp => hf p (fam1 N W AccW i j hi hj p hp)) (MS_t0 ins reg w) (MS_u1 ins reg w)
    (MS_v1 ins reg w) (MS_t1 ins reg w) (by rw [wu1]; exact cw 8 _) (by rw [wv1]; exact cw 8 _)
    (by rw [wt1]; exact cw 16 _) k0
  have k2 := lv_fix (n := 4) (fun p hp => hf p (fam2 N W AccW i j hi hj p hp)) (MS_t1 ins reg w) (MS_u2 ins reg w)
    (MS_v2 ins reg w) (MS_t2 ins reg w) (by rw [wu2]; exact cw 4 _) (by rw [wv2]; exact cw 4 _)
    (by rw [wt2]; exact cw 8 _) k1
  have k3 := lv_fix (n := 2) (fun p hp => hf p (fam3 N W AccW i j hi hj p hp)) (MS_t2 ins reg w) (MS_u3 ins reg w)
    (MS_v3 ins reg w) (MS_t3 ins reg w) (by rw [wu3]; exact cw 2 _) (by rw [wv3]; exact cw 2 _)
    (by rw [wt3]; exact cw 4 _) k2
  have k4 := lv_fix (n := 1) (fun p hp => hf p (fam4 N W AccW i j hi hj p hp)) (MS_t3 ins reg w) (MS_u4 ins reg w)
    (MS_v4 ins reg w) (MS_t4 ins reg w) (by rw [wu4]; simpa using cw 1 _) (by rw [wv4]; simpa using cw 1 _)
    (by rw [wt4]; exact cw 2 _) k3
  refine ⟨_, _, by simpa using k4 0 (by omega), k4 1 (by omega), ?_⟩
  have hs : bsum 2 (lvOut (lvOut (lvOut (lvOut f0)))) = bsum 32 f0 :=
    (lvOut_sum _ 1).trans ((lvOut_sum _ 2).trans ((lvOut_sum _ 4).trans (lvOut_sum f0 8)))
  rw [bsum_two] at hs
  rw [hs, cell_leaf_sum hW a b f0 (fun g kk hg hk => by
    simp only [f0]; congr 2 <;> omega), kB_val hW, ← BitVec.ofInt_add, Int.sub_add_cancel]

/-! ### `sa`, `sb` -/

def padA (N W : Nat) (A : BitVec (N * N * W)) : BitVec ((N * N + 3) * W) := A.setWidth ((N * N + 3) * W)
def padB (N W : Nat) (B : BitVec (N * N * W)) : BitVec ((N * N + 3 * N) * W) := B.setWidth ((N * N + 3 * N) * W)

theorem pad_bits {m n p : Nat} (A : BitVec n) (h : m + n = p) :
    LVec.ofBitVec ((BitVec.replicate m 0#1 ++ A).setWidth p) = LVec.ofBitVec (A.setWidth p) := by
  apply ofBitVec_eq_bits _ _ rfl; intro k hk
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_append, BitVec.getLsbD_replicate]
  by_cases h1 : k < n
  · simp [h1]
  · simp [h1, BitVec.getLsbD_of_ge A k (by omega)]

theorem cond_eval {N : Nat} (hN256 : N ≤ 256) {ins : MIns} {reg : MRegs} {w : MWires} {bs : Bool}
    (hs : ins.s = knownBit bs) :
    evalPure2 (MS ins reg w) (condSel N) = .ok (LVec.ofBitVec (BitVec.ofBool (bs || decide (N ≤ 4)))) := by
  have hlor : (SymBinOp.lor == SymBinOp.land) = false := by decide
  have hN := toInt_ofNat32 (show N < 2 ^ 31 by omega)
  cases bs <;> by_cases h4 : N ≤ 4 <;>
    simp [evalPure2, readSignal, hs, hlor, c32, LVec.ofInt_eq_ofBitVec, toInt?_ofBitVec, hN, h4,
      show ((N : Int) ≤ 4) ↔ N ≤ 4 by omega, knownBit]
theorem sa_fix {N W AccW : Nat} (hN256 : N ≤ 256) {ins : MIns} {reg : MRegs} {w : MWires}
    (hfx : Fix N W AccW ins reg w) {bs : Bool} (hs : ins.s = knownBit bs)
    {A : BitVec (N * N * W)} {X : BitVec ((N * N + 3) * W)}
    (hsrc : ((bs || decide (N ≤ 4)) = true ∧ ins.a = .ofBitVec A ∧ X = padA N W A) ∨
      ((bs || decide (N ≤ 4)) = false ∧ reg.ash = .ofBitVec X)) :
    w.sa = .ofBitVec X := by
  have hp := hfx.2 (pSa N W) (by simp [mmProcs])
  have hw := hfx.1.1
  have hc := cond_eval (reg := reg) (w := w) hN256 hs
  have hf : evalPure2 (MS ins reg w) (.ident "a_sh") = .ok reg.ash := by simp [evalPure2, readSignal]
  have ht : evalPure2 (MS ins reg w) (.concat #[zs (3 * W), .ident "A"]) =
      .ok ((LVec.ofBitVec 0#(3 * W)).concat ins.a) := by simp [evalPure2, readSignal, replVec_l0]
  have hev := evalPure2_ternary_ofBool hc ht hf
  have := fix_ident hp hev (MS_sa ins reg w)
  rcases hsrc with ⟨hb, ha, rfl⟩ | ⟨hb, hx⟩
  · rw [this, hb]; simp only [↓reduceIte]; rw [ha, LVec.concat_ofBitVec, hw, LVec.resizeU_ofBitVec, padA]
    apply ofBitVec_eq_bits _ _ rfl; intro k hk
    simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_append, BitVec.getLsbD_zero]
    by_cases h1 : k < N * N * W
    · simp [h1]
    · simp [h1, BitVec.getLsbD_of_ge A k (by omega)]
  · rw [this, hb, hx, hw]; simp

theorem sb_fix {N W AccW : Nat} (hN256 : N ≤ 256) {ins : MIns} {reg : MRegs} {w : MWires}
    (hfx : Fix N W AccW ins reg w) {bs : Bool} (hs : ins.s = knownBit bs)
    {B : BitVec (N * N * W)} {X : BitVec ((N * N + 3 * N) * W)}
    (hsrc : ((bs || decide (N ≤ 4)) = true ∧ ins.b = .ofBitVec B ∧ X = padB N W B) ∨
      ((bs || decide (N ≤ 4)) = false ∧ reg.bsh = .ofBitVec X)) :
    w.sb = .ofBitVec X := by
  have hp := hfx.2 (pSb N W) (by simp [mmProcs])
  have hw := hfx.1.2.1
  have hc := cond_eval (reg := reg) (w := w) hN256 hs
  have hf : evalPure2 (MS ins reg w) (.ident "b_sh") = .ok reg.bsh := by simp [evalPure2, readSignal]
  have ht : evalPure2 (MS ins reg w) (.concat #[zs (3 * N * W), .ident "B"]) =
      .ok ((LVec.ofBitVec 0#(3 * N * W)).concat ins.b) := by simp [evalPure2, readSignal, replVec_l0]
  have hev := evalPure2_ternary_ofBool hc ht hf
  have := fix_ident hp hev (MS_sb ins reg w)
  rcases hsrc with ⟨hb, ha, rfl⟩ | ⟨hb, hx⟩
  · rw [this, hb]; simp only [↓reduceIte]; rw [ha, LVec.concat_ofBitVec, hw, LVec.resizeU_ofBitVec, padB]
    apply ofBitVec_eq_bits _ _ rfl; intro k hk
    simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_append, BitVec.getLsbD_zero]
    by_cases h1 : k < N * N * W
    · simp [h1]
    · simp [h1, BitVec.getLsbD_of_ge B k (by omega)]
  · rw [this, hb, hx, hw]; simp

/-! ### `K` and `sm` -/

theorem one_concat (n : Nat) : (0#n ++ 1#1) = (1#(n + 1) : BitVec (n + 1)) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_append]
  
theorem kE_eval (W : Nat) (S : SvState) (hW : 1 ≤ W) (hW127 : W ≤ 127) :
    evalPure2 S (kE W) = .ok (.ofBitVec (kB W)) := by
  have hW' := toInt_ofNat32 (show W < 2 ^ 31 by omega)
  by_cases h8 : W ≤ 8
  · simp (disch := omega) [kE, evalPure2, c32, LVec.ofInt_eq_ofBitVec, toInt?_ofBitVec, hW', l1_eq, replVec_l0, h8,
      evalBinOp, SvGolf.LVec.shl_ofBitVec, show ((W : Int) ≤ 8) by omega, one_concat, kB,
      Nat.mod_eq_of_lt (show W < 4294967296 by omega), show (4294967295 + W) % 4294967296 = W - 1 by omega]
  · simp (disch := omega) [kE, evalPure2, c32, LVec.ofInt_eq_ofBitVec, toInt?_ofBitVec, hW', l1_eq, replVec_l0, h8,
      evalBinOp, SvGolf.LVec.shl_ofBitVec, show ¬ ((W : Int) ≤ 8) by omega, kB]
theorem sm_fix {N W AccW : Nat} {ins : MIns} {reg : MRegs} {w : MWires} (hfx : Fix N W AccW ins reg w)
    (hW : 1 ≤ W) (hW127 : W ≤ 127) {i j : Nat} (hi : i < N) (hj : j < N) {x0 x1 : BitVec (2 * W + 2)}
    (h0 : reg.r0.extract ((i * N + j) * (2 * W + 2)) (2 * W + 2) = .ofBitVec x0)
    (h1 : reg.r1.extract ((i * N + j) * (2 * W + 2)) (2 * W + 2) = .ofBitVec x1) :
    w.sm.extract ((i * N + j) * (2 * W + 2)) (2 * W + 2) = .ofBitVec (x0 + x1 + (kB W).setWidth (2 * W + 2)) := by
  have hp := hfx.2 (pSm N W i j) (cell_mem hi hj (by simp [cellProcs]))
  have hw := hfx.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have e0 := evalPure2_resize_ofBitVec (2 * W + 3) (row_eval (MS_r0 ins reg w) h0)
  have e1 := evalPure2_resize_ofBitVec (2 * W + 3) (row_eval (MS_r1 ins reg w) h1)
  have eK := kE_eval W (MS ins reg w) hW hW127
  have ev := evalPure2_resize_ofBitVec (2 * W + 2) (evalPure2_add_ofBitVec (xor3_eval e0 e1 eK) (majS_eval e0 e1 eK))
  have hfit : (i * N + j) * (2 * W + 2) + (2 * W + 2) ≤ w.sm.width := by
    rw [hw]; have := fitRow (R := N * N) (M := 1) (c := i * N + j) (x := 0) (2 * W + 2) (cell_lt hi hj) (by omega)
    simpa using this
  have := fix_slice hp ev (MS_sm ins reg w) hfit
  rw [this, LVec.resizeU_ofBitVec, BitVec.setWidth_eq]
  exact congrArg LVec.ofBitVec (sm_add (P := 2 * W + 2) x0 x1 (kB W))

end Submission
end

/-! ===== Cycle ===== -/
section
open LeanModels.Sv SvGolf SvGolf.Cycle

namespace Submission
set_option linter.unusedSimpArgs false

/-! # One clock cycle of `mmD` (adapted from record f3d94dfa1c6a, Section 3b) -/

/-! ### Processes by kind -/

theorem cell_kind {N W AccW i j : Nat} {p : Process2} (hp : p ∈ cellProcs N W AccW i j) :
    p = pR N W i j ∨ p = pC N W AccW i j ∨ ∃ t e, p = .assign t e := by
  simp only [cellProcs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp | hp | hp | rfl | rfl | rfl
  · obtain ⟨g, -, hp⟩ := List.mem_flatMap.mp hp
    obtain ⟨kk, -, rfl⟩ := List.mem_map.mp hp
    exact .inr (.inr ⟨_, _, rfl⟩)
  all_goals first
    | (obtain ⟨q, -, hp⟩ := List.mem_flatMap.mp hp
       simp only [lvProcs, List.mem_cons, List.not_mem_nil, or_false] at hp
       rcases hp with rfl | rfl | rfl | rfl <;> exact .inr (.inr ⟨_, _, rfl⟩))
    | exact .inl rfl
    | exact .inr (.inl rfl)
    | exact .inr (.inr ⟨_, _, rfl⟩)

theorem mm_kind {N W AccW : Nat} {p : Process2} (hp : p ∈ mmProcs N W AccW) :
    p = pCtrl N ∨ p = pShift N W ∨ (∃ i j, i < N ∧ j < N ∧ (p = pR N W i j ∨ p = pC N W AccW i j)) ∨
      ∃ t e, p = .assign t e := by
  simp only [mmProcs, List.mem_cons] at hp
  rcases hp with rfl | rfl | rfl | rfl | hp
  · exact .inr (.inr (.inr ⟨_, _, rfl⟩))
  · exact .inr (.inr (.inr ⟨_, _, rfl⟩))
  · exact .inl rfl
  · exact .inr (.inl rfl)
  · obtain ⟨i, hi, hp⟩ := List.mem_flatMap.mp hp
    obtain ⟨j, hj, hp⟩ := List.mem_flatMap.mp hp
    rcases cell_kind hp with rfl | rfl | h
    · exact .inr (.inr (.inl ⟨i, j, List.mem_range.mp hi, List.mem_range.mp hj, .inl rfl⟩))
    · exact .inr (.inr (.inl ⟨i, j, List.mem_range.mp hi, List.mem_range.mp hj, .inr rfl⟩))
    · exact .inr (.inr (.inr h))

/-! ### Evaluated control values (record f3d94dfa1c6a) -/

def scmpLe4 (N : Nat) : LVec := SvGolf.Cycle.scmpVal .le (LVec.ofInt 32 N) (LVec.ofInt 32 4)
def scmpGt4 (N : Nat) : LVec := SvGolf.Cycle.scmpVal .gt (LVec.ofInt 32 N) (LVec.ofInt 32 4)

def lorL (a b : LVec) : LVec :=
  LVec.ofLogic (if (a.condTrue || b.condTrue) = true then .l1
    else if (a.isKnownZero && b.isKnownZero) = true then .l0 else .lx)

def landL (a b : LVec) : LVec :=
  LVec.ofLogic (if (a.isKnownZero || b.isKnownZero) = true then .l0
    else if (a.condTrue && b.condTrue) = true then .l1 else .lx)

theorem toInt?_ofInt (w : Nat) (z : Int) :
    (LVec.ofInt w z).toInt? = some (BitVec.ofInt w z).toInt := by
  rw [LVec.ofInt_eq_ofBitVec, toInt?_ofBitVec]

theorem scmpLe4_eq (N : Nat) :
    scmpLe4 N = LVec.ofLogic (if (BitVec.ofInt 32 (N : Int)).toInt ≤ (BitVec.ofInt 32 4).toInt then .l1 else .l0) := by
  simp [scmpLe4, SvGolf.Cycle.scmpVal, toInt?_ofInt]

theorem scmpGt4_eq (N : Nat) :
    scmpGt4 N = LVec.ofLogic (if (BitVec.ofInt 32 (N : Int)).toInt > (BitVec.ofInt 32 4).toInt then .l1 else .l0) := by
  simp [scmpGt4, SvGolf.Cycle.scmpVal, toInt?_ofInt]

abbrev wr (n : String) (old v : LVec) : String × Nat × LVec := (n, 0, v.resizeU old.width)

def shA (W : Nat) (v : LVec) : LVec :=
  (v.shr ((LVec.ofInt 32 2).mul (LVec.ofInt 32 (W : Int)))).shr ((LVec.ofInt 32 2).mul (LVec.ofInt 32 (W : Int)))

def shB (N W : Nat) (v : LVec) : LVec :=
  (v.shr (((LVec.ofInt 32 2).mul (LVec.ofInt 32 (N : Int))).mul (LVec.ofInt 32 (W : Int)))).shr
    (((LVec.ofInt 32 2).mul (LVec.ofInt 32 (N : Int))).mul (LVec.ofInt 32 (W : Int)))

def ctrlQ (N : Nat) (ins : MIns) (reg : MRegs) : NbaQueue2 :=
  if ins.r.condTrue then
    [wr "busy" reg.bz ⟨#[.l0]⟩, wr "drain" reg.dr ⟨#[.l0]⟩, wr "done" reg.dn ⟨#[.l0]⟩, wr "k" reg.k (LVec.ofBitVec 0#32)]
  else if ins.s.condTrue then
    [wr "done" reg.dn ⟨#[.l0]⟩, wr "k" reg.k (LVec.ofBitVec 4#32)] ++
    (if (scmpLe4 N).condTrue then
      [wr "busy" reg.bz ⟨#[.l0]⟩, wr "drain" reg.dr ⟨#[.l1]⟩]
    else
      [wr "busy" reg.bz ⟨#[.l1]⟩, wr "drain" reg.dr ⟨#[.l0]⟩])
  else if (landL reg.bz (scmpGt4 N)).condTrue then
    [wr "k" reg.k (reg.k.add (LVec.ofBitVec 4#32))] ++
    (if (LVec.ofLogic ((reg.k.add (LVec.ofBitVec 4#32)).ge (LVec.ofInt 32 (N : Int)))).condTrue then
      [wr "busy" reg.bz ⟨#[.l0]⟩, wr "drain" reg.dr ⟨#[.l1]⟩]
    else [])
  else if reg.dr.condTrue then
    [wr "drain" reg.dr ⟨#[.l0]⟩, wr "done" reg.dn ⟨#[.l1]⟩]
  else []

def shQ (N W : Nat) (reg : MRegs) (w : MWires) : NbaQueue2 :=
  [wr "a_sh" reg.ash (shA W w.sa), wr "b_sh" reg.bsh (shB N W w.sb)]

def sxAccV (AccW : Nat) (s4 : LVec) (lo sw : Nat) : LVec :=
  LVec.concatMany #[LVec.replVec AccW (LVec.concatMany #[s4.extract (lo + sw - 1) 1]), s4.extract lo sw]

def addCV (N W AccW i j : Nat) (c s4 : LVec) : LVec :=
  (((c.extract ((i * N + j) * AccW) AccW).resizeU (AccW + (2 * W + 2))).add
    (sxAccV AccW s4 ((i * N + j) * (2 * W + 2)) (2 * W + 2))).resizeU AccW

def setCV (N W AccW i j : Nat) (s4 : LVec) : LVec :=
  (sxAccV AccW s4 ((i * N + j) * (2 * W + 2)) (2 * W + 2)).resizeU AccW

def rQ (N W : Nat) (w : MWires) (i j : Nat) : NbaQueue2 :=
  [("r0", (i * N + j) * (2 * W + 2), (w.t4.extract ((i * N + j) * 2 * (2 * W + 2)) (2 * W + 2)).resizeU (2 * W + 2)),
   ("r1", (i * N + j) * (2 * W + 2), (w.t4.extract (((i * N + j) * 2 + 1) * (2 * W + 2)) (2 * W + 2)).resizeU (2 * W + 2))]

def cQ (N W AccW : Nat) (ins : MIns) (reg : MRegs) (w : MWires) (i j : Nat) : NbaQueue2 :=
  let loC := (i * N + j) * AccW
  if (landL ins.s (scmpGt4 N)).condTrue then
    [("C", loC, (LVec.ofBitVec 0#AccW).resizeU AccW)]
  else if (landL reg.bz (scmpGt4 N)).condTrue then
    [("C", loC, (addCV N W AccW i j reg.c w.sm).resizeU AccW)]
  else if reg.dr.condTrue then
    if (scmpLe4 N).condTrue then
      [("C", loC, (setCV N W AccW i j w.sm).resizeU AccW)]
    else
      [("C", loC, (addCV N W AccW i j reg.c w.sm).resizeU AccW)]
  else []

theorem ctrl_run (N F : Nat) (hF : 30 ≤ F) (ins : MIns) (reg : MRegs) (w : MWires) :
    runEdgeProcess2 F (MS ins reg w) [] (pCtrl N) = .ok (MS ins reg w, ctrlQ N ins reg) := by
  obtain ⟨f, rfl⟩ : ∃ f, F = f + 30 := ⟨F - 30, by omega⟩
  have hland : (SymBinOp.land == SymBinOp.land) = true := by decide
  unfold ctrlQ
  by_cases h1 : ins.r.condTrue = true
  · simp [pCtrl, nb, runEdgeProcess2, execStmt2, execStmts2, evalExpr2, resolveLhs2, readSignal, wr, h1]
  · simp only [h1, ↓reduceIte]
    by_cases h2 : ins.s.condTrue = true
    · simp only [h2, ↓reduceIte]
      by_cases h3 : (scmpLe4 N).condTrue = true
      · simp only [h3, ↓reduceIte]; simp [scmpLe4_eq] at h3
        simp [pCtrl, nb, c32, condLe4, runEdgeProcess2, execStmt2, execStmts2, evalExpr2,
          toInt?_ofInt, resolveLhs2, readSignal, wr, h1, h2, h3]
      · simp only [h3, ↓reduceIte]; simp [scmpLe4_eq] at h3
        simp [pCtrl, nb, c32, condLe4, runEdgeProcess2, execStmt2, execStmts2,
          evalExpr2, evalBinOp, toInt?_ofInt, resolveLhs2, readSignal, wr, h1, h2, h3]
    · simp only [h2, ↓reduceIte]
      by_cases h4 : (landL reg.bz (scmpGt4 N)).condTrue = true
      · simp only [h4, ↓reduceIte]; simp [scmpGt4_eq, landL] at h4
        by_cases h5 : (LVec.ofLogic ((reg.k.add (LVec.ofBitVec 4#32)).ge (LVec.ofInt 32 (N : Int)))).condTrue = true
        · simp only [h5, ↓reduceIte]
          simp [pCtrl, nb, c32, condGt4, hland, runEdgeProcess2, execStmt2,
            execStmts2, evalExpr2, evalBinOp, toInt?_ofInt, resolveLhs2, readSignal, wr, h1, h2, h4, h5]
        · simp only [h5, ↓reduceIte]
          simp [pCtrl, nb, c32, condGt4, hland, runEdgeProcess2, execStmt2,
            execStmts2, evalExpr2, evalBinOp, toInt?_ofInt, resolveLhs2, readSignal, wr, h1, h2, h4, h5]
      · simp only [h4, ↓reduceIte]; simp [scmpGt4_eq, landL] at h4
        by_cases h6 : reg.dr.condTrue = true
        · simp only [h6, ↓reduceIte]
          simp [pCtrl, nb, c32, condGt4, hland, runEdgeProcess2, execStmt2, execStmts2, evalExpr2,
            toInt?_ofInt, resolveLhs2, readSignal, wr, h1, h2, h4, h6]
        · simp only [h6, ↓reduceIte]
          simp [pCtrl, nb, c32, condGt4, hland, runEdgeProcess2, execStmt2, execStmts2, evalExpr2,
            toInt?_ofInt, resolveLhs2, readSignal, wr, h1, h2, h4, h6]

theorem shift_run (N W F : Nat) (hF : 30 ≤ F) (ins : MIns) (reg : MRegs) (w : MWires) :
    runEdgeProcess2 F (MS ins reg w) [] (pShift N W) = .ok (MS ins reg w, shQ N W reg w) := by
  obtain ⟨f, rfl⟩ : ∃ f, F = f + 30 := ⟨F - 30, by omega⟩
  simp [pShift, amtA, amtB, c32, shQ, shA, shB, runEdgeProcess2, execStmt2, execStmts2, evalExpr2, evalBinOp,
    resolveLhs2, readSignal, wr]

theorem r_run (N W i j F : Nat) (hF : 30 ≤ F) (ins : MIns) (reg : MRegs) (w : MWires) :
    runEdgeProcess2 F (MS ins reg w) [] (pR N W i j) = .ok (MS ins reg w, rQ N W w i j) := by
  obtain ⟨f, rfl⟩ : ∃ f, F = f + 30 := ⟨F - 30, by omega⟩
  simp [pR, rQ, runEdgeProcess2, execStmt2, execStmts2, evalExpr2, resolveLhs2, readSignal]

theorem c_run (N W AccW i j F : Nat) (hF : 30 ≤ F) (ins : MIns) (reg : MRegs) (w : MWires) :
    runEdgeProcess2 F (MS ins reg w) [] (pC N W AccW i j) = .ok (MS ins reg w, cQ N W AccW ins reg w i j) := by
  obtain ⟨f, rfl⟩ : ∃ f, F = f + 30 := ⟨F - 30, by omega⟩
  have hland : (SymBinOp.land == SymBinOp.land) = true := by decide
  unfold cQ
  by_cases h1 : (landL ins.s (scmpGt4 N)).condTrue = true <;>
    by_cases h2 : (landL reg.bz (scmpGt4 N)).condTrue = true <;>
    by_cases h3 : reg.dr.condTrue = true <;>
    by_cases h4 : (scmpLe4 N).condTrue = true
  all_goals
    simp only [h1, h2, h3, h4, ↓reduceIte]
    simp [scmpLe4_eq, scmpGt4_eq, landL] at h1 h2 h4
    simp [pC, smSx, addC, sxAccV, addCV, setCV, condGt4, condLe4, c32, hland, runEdgeProcess2,
      execStmt2, execStmts2, evalExpr2, evalExprs2, evalBinOp, toInt?_ofInt,
      resolveLhs2, readSignal, h1, h2, h3, h4]

/-! ### The edge queue -/

def cellQ (N W AccW : Nat) (ins : MIns) (reg : MRegs) (w : MWires) : NbaQueue2 :=
  (List.range N).flatMap fun i => (List.range N).flatMap fun j => rQ N W w i j ++ cQ N W AccW ins reg w i j

def edgeQ (N W AccW : Nat) (ins : MIns) (reg : MRegs) (w : MWires) : NbaQueue2 :=
  ctrlQ N ins reg ++ (shQ N W reg w ++ cellQ N W AccW ins reg w)

theorem runQ_assign (F : Nat) (st : SvState) (t : Lhs2) (e : Expr2) : runQ F st (.assign t e) = [] := by
  cases F <;> rfl

theorem flatMap_assigns {F : Nat} {st : SvState} {l : List Process2} (h : ∀ p ∈ l, ∃ t e, p = .assign t e) :
    l.flatMap (runQ F st) = [] := by
  rw [List.flatMap_eq_nil_iff]; intro p hp
  obtain ⟨t, e, rfl⟩ := h p hp; exact runQ_assign F st t e

theorem cell_runQ (N W AccW i j F : Nat) (hF : 30 ≤ F) (ins : MIns) (reg : MRegs) (w : MWires) :
    (cellProcs N W AccW i j).flatMap (runQ F (MS ins reg w)) = rQ N W w i j ++ cQ N W AccW ins reg w i j := by
  have hl : ∀ (s u v d : String) (sN uN dN c n : Nat),
      ((List.range n).flatMap (lvProcs s u v d W sN uN dN c)).flatMap (runQ F (MS ins reg w)) = [] := by
    intro s u v d sN uN dN c n
    refine flatMap_assigns fun p hp => ?_
    obtain ⟨q, -, hp⟩ := List.mem_flatMap.mp hp
    simp only [lvProcs, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> exact ⟨_, _, rfl⟩
  have h0 : ((List.range 8).flatMap (fun g => (List.range 4).map (pLeaf N W i j g))).flatMap
      (runQ F (MS ins reg w)) = [] := by
    refine flatMap_assigns fun p hp => ?_
    obtain ⟨g, -, hp⟩ := List.mem_flatMap.mp hp
    obtain ⟨kk, -, rfl⟩ := List.mem_map.mp hp
    exact ⟨_, _, rfl⟩
  simp only [cellProcs, List.flatMap_append, h0, hl, List.flatMap_cons, List.flatMap_nil, List.nil_append,
    runQ_of (r_run N W i j F hF ins reg w), runQ_of (c_run N W AccW i j F hF ins reg w), List.append_nil]
  rfl

theorem mm_edgeQ (N W AccW F : Nat) (hF : 30 ≤ F) (ins : MIns) (reg : MRegs) (w : MWires) :
    (mmD N W AccW).processes.toList.flatMap (runQ F (MS ins reg w)) = edgeQ N W AccW ins reg w := by
  rw [mm_procs]
  simp only [mmProcs, List.flatMap_cons, edgeQ, cellQ, List.flatMap_assoc, pSa, pSb, runQ_assign,
    runQ_of (ctrl_run N F hF ins reg w), runQ_of (shift_run N W F hF ins reg w), List.nil_append,
    cell_runQ N W AccW _ _ F hF ins reg w]

def regNames : List String := ["done", "C", "k", "busy", "drain", "a_sh", "b_sh", "r0", "r1"]

theorem ctrlQ_names (N : Nat) (ins : MIns) (reg : MRegs) : ∀ u ∈ ctrlQ N ins reg, u.1 ∈ regNames := by
  intro u hu; unfold ctrlQ at hu
  split at hu
  · simp [wr] at hu; rcases hu with rfl | rfl | rfl | rfl <;> simp [regNames]
  · split at hu
    · split at hu <;> (simp [wr] at hu; rcases hu with rfl | rfl | rfl | rfl <;> simp [regNames])
    · split at hu
      · split at hu <;> (simp [wr] at hu; first | (rcases hu with rfl | rfl | rfl <;> simp [regNames]) | (subst hu; simp [regNames]))
      · split at hu
        · simp [wr] at hu; rcases hu with rfl | rfl <;> simp [regNames]
        · simp at hu

theorem edgeQ_names (N W AccW : Nat) (ins : MIns) (reg : MRegs) (w : MWires) :
    ∀ u ∈ edgeQ N W AccW ins reg w, u.1 ∈ regNames := by
  intro u hu
  simp only [edgeQ, cellQ, List.mem_append, List.mem_flatMap, List.mem_range] at hu
  rcases hu with hu | hu | ⟨i, -, j, -, hu | hu⟩
  · exact ctrlQ_names N ins reg u hu
  · simp [shQ, wr] at hu; rcases hu with rfl | rfl <;> simp [regNames]
  · simp [rQ] at hu; rcases hu with rfl | rfl <;> simp [regNames]
  · unfold cQ at hu
    split at hu
    · simp at hu; rw [hu]; simp [regNames]
    · split at hu
      · simp at hu; rw [hu]; simp [regNames]
      · split at hu
        · split at hu <;> (simp at hu; rw [hu]; simp [regNames])
        · simp at hu

theorem commit_regs {ins : MIns} {reg : MRegs} {w : MWires} {Q : NbaQueue2} (hQ : ∀ u ∈ Q, u.1 ∈ regNames) :
    commitNba2 (MS ins reg w) Q =
      MS ins
        ⟨nbaFold "done" Q reg.dn, nbaFold "C" Q reg.c, nbaFold "k" Q reg.k,
         nbaFold "busy" Q reg.bz, nbaFold "drain" Q reg.dr,
         nbaFold "a_sh" Q reg.ash, nbaFold "b_sh" Q reg.bsh,
         nbaFold "r0" Q reg.r0, nbaFold "r1" Q reg.r1⟩ w := by
  rw [commitNba2_eq_map_of_names (by rw [MS_keys]; decide) hQ]
  simp [MS, regNames]

noncomputable def nextRegs (N W AccW : Nat) (ins : MIns) (reg : MRegs) : MRegs :=
  let Q := edgeQ N W AccW ins reg (wSet N W AccW ins reg)
  ⟨nbaFold "done" Q reg.dn, nbaFold "C" Q reg.c, nbaFold "k" Q reg.k,
   nbaFold "busy" Q reg.bz, nbaFold "drain" Q reg.dr,
   nbaFold "a_sh" Q reg.ash, nbaFold "b_sh" Q reg.bsh,
   nbaFold "r0" Q reg.r0, nbaFold "r1" Q reg.r1⟩

noncomputable def mmNext (N W AccW : Nat) (ins : MIns) (reg : MRegs) : SvState :=
  let reg' := nextRegs N W AccW ins reg
  MS ins reg' (wSet N W AccW ins reg')

theorem wdRegs_nextRegs (N W AccW : Nat) (ins : MIns) (reg : MRegs) (hw : WdRegs N W AccW reg) :
    WdRegs N W AccW (nextRegs N W AccW ins reg) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hw
  simp [WdRegs, nextRegs, Ranked.nbaFold_width, h1, h2, h3, h4, h5, h6, h7, h8, h9]

def appIns (e : SvState) (ins : MIns) : MIns :=
  ⟨appIn e "clk" ins.ck, appIn e "rst" ins.r, appIn e "start" ins.s, appIn e "A" ins.a, appIn e "B" ins.b⟩

theorem apply_mm (N W AccW : Nat) (e : SvState) (ins : MIns) (reg : MRegs) (w : MWires) :
    applyInputs2 (mmD N W AccW) e (MS ins reg w) = MS (appIns e ins) reg w := by
  unfold applyInputs2
  rw [← Array.foldl_toList]
  cases h1 : SvState.lookup e "clk" <;> cases h2 : SvState.lookup e "rst" <;>
    cases h3 : SvState.lookup e "start" <;> cases h4 : SvState.lookup e "A" <;>
    cases h5 : SvState.lookup e "B" <;>
    simp [mmD, mmDecls, MS, appIns, appIn, h1, h2, h3, h4, h5, SvState.set]

theorem mmD_get_mem {N W AccW idx : Nat} {p : Process2}
    (hp : (mmD N W AccW).processes[idx]? = some p) : p ∈ mmProcs N W AccW := by
  have := List.mem_of_getElem? (by rwa [← Array.getElem?_toList] at hp)
  simpa [mmD] using this

/-- **One clock cycle of `mmD`**, under every schedule and fuel `F ≥ 212`. -/
theorem mm_cycle (N W AccW : Nat) (σ : ScheduleOracle) (e : SvState) (ins : MIns) (reg : MRegs) (w : MWires)
    (hw : WdWires N W w) (kk F : Nat) (hF : 212 ≤ F) :
    ∃ kk', cycleStep2 (mmD N W AccW) σ F e (MS ins reg w) kk =
      .ok (mmNext N W AccW (appIns e ins) reg, kk') := by
  refine SvGolf.Cycle.cycleStep2_mixed σ e _ kk (S1 := MS (appIns e ins) reg (wSet N W AccW (appIns e ins) reg))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro j
    rw [apply_mm]
    exact settle_wSet (appIns e ins) reg w hw σ F hF j
  · refine SvGolf.Cycle.resetIndices_nil_of (List.all_eq_true.mpr fun p hp => ?_)
    rw [mm_procs] at hp
    rcases mm_kind hp with rfl | rfl | ⟨i, j, -, -, rfl | rfl⟩ | ⟨t, e, rfl⟩ <;> rfl
  · intro idx p hp he
    rcases mm_kind (mmD_get_mem hp) with rfl | rfl | ⟨i, j, -, -, rfl | rfl⟩ | ⟨t, e, rfl⟩
    · exact ⟨_, _, rfl, by simp [pCtrl, nb, Stmt2.nbaOnly, Stmt2.optNbaOnly, Stmt2.listNbaOnly]⟩
    · exact ⟨_, _, rfl, by simp [pShift, Stmt2.nbaOnly, Stmt2.optNbaOnly, Stmt2.listNbaOnly]⟩
    · exact ⟨_, _, rfl, by simp [pR, Stmt2.nbaOnly, Stmt2.optNbaOnly, Stmt2.listNbaOnly]⟩
    · exact ⟨_, _, rfl, by simp [pC, Stmt2.nbaOnly, Stmt2.optNbaOnly, Stmt2.listNbaOnly]⟩
    · cases he
  · intro idx p hp he
    rcases mm_kind (mmD_get_mem hp) with rfl | rfl | ⟨i, j, -, -, rfl | rfl⟩ | ⟨t, e, rfl⟩
    · exact ⟨_, ctrl_run N F (by omega) _ _ _⟩
    · exact ⟨_, shift_run N W F (by omega) _ _ _⟩
    · exact ⟨_, r_run N W i j F (by omega) _ _ _⟩
    · exact ⟨_, c_run N W AccW i j F (by omega) _ _ _⟩
    · cases he
  · exact ffDisjB_of_pairwise (by rw [mm_procs]; exact SvGolf.Cycle.procDisj_of_winDisj (mm_winDisj N W AccW))
  · rw [MS_keys]; decide
  · intro j
    rw [SvGolf.Cycle.flatMap_ffUpd_all, mm_edgeQ N W AccW F (by omega), commit_regs (edgeQ_names N W AccW _ _ _)]
    exact settle_wSet (appIns e ins) (nextRegs N W AccW (appIns e ins) reg) _ (wd_wSet N W AccW _ _) σ F hF j

end Submission
end

/-! ===== Trans ===== -/
section
open LeanModels.Sv SvGolf SvGolf.Cycle

namespace Submission
set_option linter.unusedSimpArgs false

/-! # Arithmetic invariants and cycle transitions (adapted from record f3d94dfa1c6a, Sections 2, 4, 4b) -/

attribute [local simp] condTrue_knownBit

theorem knownBit_false_eq : knownBit false = ⟨#[.l0]⟩ := by decide
theorem knownBit_true_eq : knownBit true = ⟨#[.l1]⟩ := by decide

@[simp] theorem width_knownBit' (b : Bool) : (knownBit b).width = 1 := by simp [knownBit]

theorem isKnownZero_knownBit (b : Bool) : (knownBit b).isKnownZero = !b := by
  cases b
  · rw [knownBit_false_eq, LVec.isKnownZero, ← Array.all_toList]; rfl
  · rw [knownBit_true_eq, LVec.isKnownZero, ← Array.all_toList]; rfl

theorem int_bmod_eq_self {x : Int} {m : Nat} (h1 : -((m / 2 : Nat) : Int) ≤ x) (h2 : x < (((m + 1) / 2 : Nat) : Int)) :
    x.bmod m = x := by
  unfold Int.bmod
  have hm : (m : Int) > 0 := by omega
  have hmod : x % (m : Int) = if 0 ≤ x then x else x + m := by
    split
    · exact Int.emod_eq_of_lt (by omega) (by omega)
    · have h0 : 0 ≤ x + m := by omega
      have hlt : x + m < m := by omega
      rw [← Int.add_emod_right, Int.emod_eq_of_lt h0 hlt]
  rw [hmod]
  split <;> dsimp only <;> split <;> omega

theorem scmpLe4_known {N : Nat} (hN256 : N ≤ 256) : scmpLe4 N = knownBit (decide (N ≤ 4)) := by
  rw [scmpLe4_eq]
  have h1 : (BitVec.ofInt 32 (N : Int)).toInt = (N : Int) := by
    rw [BitVec.toInt_ofInt, int_bmod_eq_self] <;> (simp only [Nat.reducePow]; omega)
  have h2 : (BitVec.ofInt 32 4).toInt = 4 := by decide
  rw [h1, h2]
  by_cases h : N ≤ 4
  · simp [h, show (N : Int) ≤ 4 by omega, knownBit_true_eq, LVec.ofLogic]
  · simp [h, show ¬ ((N : Int) ≤ 4) by omega, knownBit_false_eq, LVec.ofLogic]

theorem scmpGt4_known {N : Nat} (hN256 : N ≤ 256) : scmpGt4 N = knownBit (decide (4 < N)) := by
  rw [scmpGt4_eq]
  have h1 : (BitVec.ofInt 32 (N : Int)).toInt = (N : Int) := by
    rw [BitVec.toInt_ofInt, int_bmod_eq_self] <;> (simp only [Nat.reducePow]; omega)
  have h2 : (BitVec.ofInt 32 4).toInt = 4 := by decide
  rw [h1, h2]
  by_cases h : 4 < N
  · simp [h, show (4 : Int) < N by omega, knownBit_true_eq, LVec.ofLogic]
  · simp [h, show ¬ ((4 : Int) < N) by omega, knownBit_false_eq, LVec.ofLogic]

theorem landL_knownBit (a b : Bool) : landL (knownBit a) (knownBit b) = knownBit (a && b) := by
  unfold landL
  cases a <;> cases b <;>
    (simp only [condTrue_knownBit, isKnownZero_knownBit]; simp [LVec.ofLogic, knownBit_true_eq, knownBit_false_eq])

/-! ### Partial sums -/

def psum (N W : Nat) {n : Nat} (A B : BitVec n) (t i j : Nat) : Int :=
  (List.range t).foldl (fun acc k =>
    acc + Tasks.Matmul.entry W A (i * N + k) * Tasks.Matmul.entry W B (k * N + j)) 0

def chunk4 (N W : Nat) {n : Nat} (A B : BitVec n) (t i j : Nat) : Int :=
  Tasks.Matmul.entry W A (i * N + t) * Tasks.Matmul.entry W B (t * N + j) +
  Tasks.Matmul.entry W A (i * N + (t + 1)) * Tasks.Matmul.entry W B ((t + 1) * N + j) +
  Tasks.Matmul.entry W A (i * N + (t + 2)) * Tasks.Matmul.entry W B ((t + 2) * N + j) +
  Tasks.Matmul.entry W A (i * N + (t + 3)) * Tasks.Matmul.entry W B ((t + 3) * N + j)

def accC (N W AccW : Nat) {n : Nat} (A B : BitVec n) (t : Nat) : LVec :=
  LVec.ofBitVec (packBV AccW (N * N) fun r => BitVec.ofInt AccW (psum N W A B t (r / N) (r % N)))

theorem psum_succ (N W : Nat) {n : Nat} (A B : BitVec n) (t i j : Nat) :
    psum N W A B (t + 1) i j =
      psum N W A B t i j + Tasks.Matmul.entry W A (i * N + t) * Tasks.Matmul.entry W B (t * N + j) := by
  simp [psum, List.range_succ, List.foldl_append]

theorem psum_add4 (N W : Nat) {n : Nat} (A B : BitVec n) (t i j : Nat) :
    psum N W A B (t + 4) i j = psum N W A B t i j + chunk4 N W A B t i j := by
  have h1 : psum N W A B (t + 1) i j = _ := psum_succ N W A B t i j
  have h2 : psum N W A B (t + 2) i j = _ := psum_succ N W A B (t + 1) i j
  have h3 : psum N W A B (t + 3) i j = _ := psum_succ N W A B (t + 2) i j
  have h4 : psum N W A B (t + 4) i j = _ := psum_succ N W A B (t + 3) i j
  rw [h4, h3, h2, h1]; unfold chunk4; omega

theorem product_eq (N W AccW : Nat) {n : Nat} (a b : BitVec n) :
    Tasks.Matmul.product N W AccW a b =
      packBV AccW (N * N) fun r => BitVec.ofInt AccW (Tasks.Matmul.dot N W a b (r / N) (r % N)) :=
  (packBV_eq_ofNat ..).symm

theorem accC_N (N W AccW : Nat) {n : Nat} (A B : BitVec n) :
    accC N W AccW A B N = LVec.ofBitVec (Tasks.Matmul.product N W AccW A B) := by
  rw [product_eq]; rfl

theorem entry_B_zero {N W : Nat} (B : BitVec (N * N * W)) {k j : Nat} (hk : N ≤ k) :
    Tasks.Matmul.entry W B (k * N + j) = 0 := by
  have h : N * N * W ≤ (k * N + j) * W := by
    have h1 : N * N ≤ k * N + j := by have := Nat.mul_le_mul_right N hk; omega
    exact Nat.mul_le_mul_right W h1
  have e : B.extractLsb' ((k * N + j) * W) W = 0#W := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [BitVec.getLsbD_extractLsb', BitVec.getLsbD_of_ge B ((k * N + j) * W + i) (by omega)]
  simp [Tasks.Matmul.entry, e]

theorem psum_ge (N W : Nat) (A B : BitVec (N * N * W)) (i j : Nat) :
    ∀ d, psum N W A B (N + d) i j = psum N W A B N i j
  | 0 => rfl
  | d + 1 => by
    rw [← Nat.add_assoc, psum_succ, psum_ge N W A B i j d, entry_B_zero B (by omega), Int.mul_zero, Int.add_zero]

theorem accC_ge (N W AccW : Nat) (A B : BitVec (N * N * W)) {t : Nat} (ht : N ≤ t) :
    accC N W AccW A B t = LVec.ofBitVec (Tasks.Matmul.product N W AccW A B) := by
  obtain ⟨d, rfl⟩ : ∃ d, t = N + d := ⟨t - N, by omega⟩
  rw [← accC_N]; simp only [accC, psum_ge]

theorem extractLsb'_setWidth_of_le {n n' : Nat} (h : n ≤ n') (x : BitVec n) (s l : Nat) :
    (x.setWidth n').extractLsb' s l = x.extractLsb' s l := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  by_cases hs : s + i < n
  · simp [hi, hs, show s + i < n' by omega]
  · simp [hi, BitVec.getLsbD_of_ge x (s + i) (by omega)]

/-! ### Exact chunk sums -/

theorem mul_toInt_bounds {W : Nat} (hW : 1 ≤ W) (a b : BitVec W) :
    -(2 ^ (2 * W - 2) : Int) ≤ a.toInt * b.toInt ∧ a.toInt * b.toInt ≤ 2 ^ (2 * W - 2) := by
  have ha1 : -(2 ^ (W - 1) : Int) ≤ a.toInt := BitVec.le_toInt a
  have ha2 : a.toInt < (2 ^ (W - 1) : Int) := BitVec.toInt_lt
  have hb1 : -(2 ^ (W - 1) : Int) ≤ b.toInt := BitVec.le_toInt b
  have hb2 : b.toInt < (2 ^ (W - 1) : Int) := BitVec.toInt_lt
  have hp1 : ((2 ^ (W - 1) : Nat) : Int) = (2 : Int) ^ (W - 1) := by push_cast; rfl
  have hp2 : ((2 ^ (2 * W - 2) : Nat) : Int) = (2 : Int) ^ (2 * W - 2) := by push_cast; rfl
  have hna : a.toInt.natAbs ≤ 2 ^ (W - 1) := by omega
  have hnb : b.toInt.natAbs ≤ 2 ^ (W - 1) := by omega
  have hnab : (a.toInt * b.toInt).natAbs ≤ 2 ^ (2 * W - 2) := by
    rw [Int.natAbs_mul]
    calc a.toInt.natAbs * b.toInt.natAbs
        ≤ 2 ^ (W - 1) * 2 ^ (W - 1) := Nat.mul_le_mul hna hnb
      _ = 2 ^ (2 * W - 2) := by rw [← Nat.pow_add]; congr 1; omega
  omega

theorem toInt_ofInt_sum4 {W : Nat} (hW : 1 ≤ W) (a0 b0 a1 b1 a2 b2 a3 b3 : BitVec W) :
    (BitVec.ofInt (2 * W + 2)
      (a0.toInt * b0.toInt + a1.toInt * b1.toInt + a2.toInt * b2.toInt + a3.toInt * b3.toInt)).toInt =
      a0.toInt * b0.toInt + a1.toInt * b1.toInt + a2.toInt * b2.toInt + a3.toInt * b3.toInt := by
  have h0 := mul_toInt_bounds hW a0 b0
  have h1 := mul_toInt_bounds hW a1 b1
  have h2 := mul_toInt_bounds hW a2 b2
  have h3 := mul_toInt_bounds hW a3 b3
  have hpos : (1 : Int) ≤ 2 ^ (2 * W - 2) := by exact_mod_cast Nat.one_le_two_pow
  have hpow : (2 ^ (2 * W + 1) : Int) = 8 * 2 ^ (2 * W - 2) := by
    rw [show 2 * W + 1 = (2 * W - 2) + 3 by omega, Int.pow_add]
    have h8 : (2 : Int) ^ 3 = 8 := by decide
    rw [h8]; omega
  have hd : 2 ^ (2 * W + 2) / 2 = 2 ^ (2 * W + 1) := by
    rw [show 2 * W + 2 = (2 * W + 1) + 1 by omega, Nat.pow_succ, Nat.mul_div_cancel _ (by omega)]
  have hd2 : (2 ^ (2 * W + 2) + 1) / 2 = 2 ^ (2 * W + 1) := by
    rw [show 2 * W + 2 = (2 * W + 1) + 1 by omega, Nat.pow_succ]; omega
  have hpc : ((2 ^ (2 * W + 1) : Nat) : Int) = (2 : Int) ^ (2 * W + 1) := by push_cast; rfl
  rw [BitVec.toInt_ofInt, int_bmod_eq_self]
  · rw [hd, hpc]; omega
  · rw [hd2, hpc]; omega

theorem toInt_chunk4 {N W : Nat} (hW : 1 ≤ W) (A B : BitVec (N * N * W)) (t i j : Nat) :
    (BitVec.ofInt (2 * W + 2) (chunk4 N W A B t i j)).toInt = chunk4 N W A B t i j := by
  exact toInt_ofInt_sum4 hW
    (A.extractLsb' ((i * N + t) * W) W) (B.extractLsb' ((t * N + j) * W) W)
    (A.extractLsb' ((i * N + (t + 1)) * W) W) (B.extractLsb' (((t + 1) * N + j) * W) W)
    (A.extractLsb' ((i * N + (t + 2)) * W) W) (B.extractLsb' (((t + 2) * N + j) * W) W)
    (A.extractLsb' ((i * N + (t + 3)) * W) W) (B.extractLsb' (((t + 3) * N + j) * W) W)

/-- The chunk sum of the shifted padded operands is `chunk4`. -/
theorem isum_chunk4 {N W : Nat} (A B : BitVec (N * N * W)) (t i j : Nat) (hi : i < N) (hj : j < N) :
    isum 4 (fun kk => ((padA N W A >>> (t * W)).extractLsb' ((i * N + kk) * W) W).toInt *
      ((padB N W B >>> (t * (N * W))).extractLsb' ((kk * N + j) * W) W).toInt) = chunk4 N W A B t i j := by
  have hpA : N * N * W ≤ (N * N + 3) * W := Nat.mul_le_mul_right W (by omega)
  have hpB : N * N * W ≤ (N * N + 3 * N) * W := Nat.mul_le_mul_right W (by omega)
  have eA : ∀ kk, t * W + (i * N + kk) * W = (i * N + (t + kk)) * W := fun kk => by
    rw [← Nat.add_mul]; congr 1; omega
  have eB : ∀ kk, t * (N * W) + (kk * N + j) * W = ((t + kk) * N + j) * W := fun kk => by
    simp only [Nat.add_mul, Nat.mul_assoc]; omega
  simp only [isum_succ, isum_zero, Lib.extractLsb'_ushiftRight, padA, padB, extractLsb'_setWidth_of_le hpA,
    extractLsb'_setWidth_of_le hpB, eA, eB, chunk4, Tasks.Matmul.entry, Int.zero_add, Nat.add_zero]

/-! ### The pair invariant on `(r0, r1)` -/

/-- `(r0, r1)` hold, per cell, two rows whose sum with `K` is the chunk `t..t+3`. -/
def PairSum (N W : Nat) (A B : BitVec (N * N * W)) (t : Nat) (r0 r1 : LVec) : Prop :=
  ∀ i j, i < N → j < N → ∃ x0 x1 : BitVec (2 * W + 2),
    r0.extract ((i * N + j) * (2 * W + 2)) (2 * W + 2) = .ofBitVec x0 ∧
    r1.extract ((i * N + j) * (2 * W + 2)) (2 * W + 2) = .ofBitVec x1 ∧
    x0 + x1 + (kB W).setWidth (2 * W + 2) = BitVec.ofInt (2 * W + 2) (chunk4 N W A B t i j)

theorem sm_of_pairSum {N W AccW t : Nat} {A B : BitVec (N * N * W)} {ins : MIns} {reg : MRegs}
    (hW : 1 ≤ W) (hW127 : W ≤ 127) (hp : PairSum N W A B t reg.r0 reg.r1) {i j : Nat} (hi : i < N) (hj : j < N) :
    (wSet N W AccW ins reg).sm.extract ((i * N + j) * (2 * W + 2)) (2 * W + 2) =
      LVec.ofBitVec (BitVec.ofInt (2 * W + 2) (chunk4 N W A B t i j)) := by
  obtain ⟨x0, x1, h0, h1, hs⟩ := hp i j hi hj
  rw [sm_fix (wSet_fix N W AccW ins reg) hW hW127 hi hj h0 h1, hs]

theorem rm_div {N i j : Nat} (hj : j < N) : (i * N + j) / N = i := by
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hj, Nat.zero_add]

theorem rm_mod {N i j : Nat} (hj : j < N) : (i * N + j) % N = j := by
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]

theorem ofBitVec_sext {W : Nat} (hW : 1 ≤ W) (m : Nat) (x : BitVec W) :
    LVec.ofBitVec (BitVec.replicate m (x.extractLsb' (W - 1) 1) ++ x) =
      LVec.ofBitVec (x.signExtend (m + W)) := by
  have hx : x.extractLsb' 0 W = x := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
  have h := LVec.ofBitVec_replicate_append_eq_signExtend (p := W - 1) (lo := 0) (W := W) hW x m (by omega)
  simpa [hx] using h

theorem setWidth_signExtend_add_sw {AccW sw : Nat} (x : BitVec sw) :
    (x.signExtend (AccW + sw)).setWidth AccW = BitVec.ofInt AccW x.toInt := by
  rw [Lib.setWidth_signExtend_of_le _ (Nat.le_add_right AccW sw), signExtend_eq_ofInt_toInt]

theorem setWidth_add_signExtend_sw {AccW sw : Nat} (c : BitVec AccW) (x : BitVec sw) :
    (c.setWidth (AccW + sw) + x.signExtend (AccW + sw)).setWidth AccW =
      c + BitVec.ofInt AccW x.toInt := by
  rw [BitVec.setWidth_add _ _ (Nat.le_add_right AccW sw),
    BitVec.setWidth_setWidth_of_le _ (Nat.le_add_right AccW sw), BitVec.setWidth_eq,
    setWidth_signExtend_add_sw]

theorem setCV_of_pairSum {N W AccW i j t : Nat} (hW : 1 ≤ W) (hW127 : W ≤ 127) {A B : BitVec (N * N * W)}
    {ins : MIns} {reg : MRegs} (hp : PairSum N W A B t reg.r0 reg.r1) (hi : i < N) (hj : j < N) :
    setCV N W AccW i j (wSet N W AccW ins reg).sm =
      LVec.ofBitVec (BitVec.ofInt AccW (chunk4 N W A B t i j)) := by
  have hs4 := sm_of_pairSum (AccW := AccW) (ins := ins) hW hW127 hp hi hj
  have hs4b : (wSet N W AccW ins reg).sm.extract ((i * N + j) * (2 * W + 2) + (2 * W + 2) - 1) 1 =
      LVec.ofBitVec ((BitVec.ofInt (2 * W + 2) (chunk4 N W A B t i j)).extractLsb' (2 * W + 2 - 1) 1) := by
    have h1 := LVec.extract_extract (wSet N W AccW ins reg).sm (lo := (i * N + j) * (2 * W + 2)) (w := 2 * W + 2)
      (lo' := 2 * W + 2 - 1) (w' := 1) (by omega)
    rw [hs4, LVec.extract_ofBitVec _ (by omega)] at h1
    rw [show (i * N + j) * (2 * W + 2) + (2 * W + 2) - 1 = (i * N + j) * (2 * W + 2) + (2 * W + 2 - 1) by omega, ← h1]
  simp only [setCV, sxAccV, hs4, hs4b, LVec.concatMany_singleton, LVec.concatMany_cons_cons,
    LVec.replVec_ofBitVec, LVec.concat_ofBitVec, ofBitVec_sext (by omega : 1 ≤ 2 * W + 2),
    LVec.resizeU_ofBitVec, setWidth_signExtend_add_sw, toInt_chunk4 hW]

theorem addCV_of_pairSum {N W AccW i j t : Nat} (hW : 1 ≤ W) (hW127 : W ≤ 127) {A B : BitVec (N * N * W)}
    {ins : MIns} {reg : MRegs} (hp : PairSum N W A B t reg.r0 reg.r1) (hi : i < N) (hj : j < N) :
    addCV N W AccW i j (accC N W AccW A B t) (wSet N W AccW ins reg).sm =
      LVec.ofBitVec (BitVec.ofInt AccW (psum N W A B (t + 4) i j)) := by
  have hs4 := sm_of_pairSum (AccW := AccW) (ins := ins) hW hW127 hp hi hj
  have hs4b : (wSet N W AccW ins reg).sm.extract ((i * N + j) * (2 * W + 2) + (2 * W + 2) - 1) 1 =
      LVec.ofBitVec ((BitVec.ofInt (2 * W + 2) (chunk4 N W A B t i j)).extractLsb' (2 * W + 2 - 1) 1) := by
    have h1 := LVec.extract_extract (wSet N W AccW ins reg).sm (lo := (i * N + j) * (2 * W + 2)) (w := 2 * W + 2)
      (lo' := 2 * W + 2 - 1) (w' := 1) (by omega)
    rw [hs4, LVec.extract_ofBitVec _ (by omega)] at h1
    rw [show (i * N + j) * (2 * W + 2) + (2 * W + 2) - 1 = (i * N + j) * (2 * W + 2) + (2 * W + 2 - 1) by omega, ← h1]
  have hC := rowMajor_le (K := AccW) (cell_lt hi hj)
  have hrm := cell_lt hi hj
  simp (disch := omega) only [addCV, sxAccV, accC, hs4, hs4b, LVec.extract_ofBitVec, extractLsb'_packBV,
    rm_div hj, rm_mod hj, LVec.concatMany_singleton, LVec.concatMany_cons_cons,
    LVec.replVec_ofBitVec, LVec.concat_ofBitVec, ofBitVec_sext (by omega : 1 ≤ 2 * W + 2),
    LVec.resizeU_ofBitVec, LVec.add_ofBitVec, setWidth_add_signExtend_sw, toInt_chunk4 hW,
    ← BitVec.ofInt_add, psum_add4]

/-! ### Register folds (record f3d94dfa1c6a, Section 4b) -/

theorem nbaFold_append (s : String) (q1 q2 : NbaQueue2) (v : LVec) :
    nbaFold s (q1 ++ q2) v = nbaFold s q2 (nbaFold s q1 v) := by
  simp [nbaFold, List.foldl_append]

theorem nbaFold_disj (s : String) : ∀ (q : NbaQueue2) (v : LVec),
    (∀ u ∈ q, u.1 ≠ s) → nbaFold s q v = v
  | [], _, _ => rfl
  | u :: q, v, h => by
    rw [nbaFold_cons, ite_eq_right (h u List.mem_cons_self)]
    exact nbaFold_disj s q v fun w hw => h w (List.mem_cons_of_mem _ hw)

theorem ctrlQ_not (N : Nat) (ins : MIns) (reg : MRegs) :
    ∀ u ∈ ctrlQ N ins reg, u.1 ≠ "r0" ∧ u.1 ≠ "r1" ∧ u.1 ≠ "C" ∧ u.1 ≠ "a_sh" ∧ u.1 ≠ "b_sh" := by
  intro u hu; unfold ctrlQ at hu
  split at hu
  · simp [wr] at hu; rcases hu with rfl | rfl | rfl | rfl <;> simp
  · split at hu
    · split at hu <;> (simp [wr] at hu; rcases hu with rfl | rfl | rfl | rfl <;> simp)
    · split at hu
      · split at hu <;> (simp [wr] at hu; first | (rcases hu with rfl | rfl | rfl <;> simp) | (subst hu; simp))
      · split at hu
        · simp [wr] at hu; rcases hu with rfl | rfl <;> simp
        · simp at hu

theorem cellQ_not (N W AccW : Nat) (ins : MIns) (reg : MRegs) (w : MWires) :
    ∀ u ∈ cellQ N W AccW ins reg w,
      u.1 ≠ "done" ∧ u.1 ≠ "k" ∧ u.1 ≠ "busy" ∧ u.1 ≠ "drain" ∧ u.1 ≠ "a_sh" ∧ u.1 ≠ "b_sh" := by
  intro u hu
  simp only [cellQ, List.mem_flatMap, List.mem_range, List.mem_append] at hu
  obtain ⟨i, -, j, -, hu | hu⟩ := hu
  · simp [rQ] at hu; rcases hu with rfl | rfl <;> simp
  · unfold cQ at hu
    split at hu
    · simp at hu; rw [hu]; simp
    · split at hu
      · simp at hu; rw [hu]; simp
      · split at hu
        · split at hu <;> (simp at hu; rw [hu]; simp)
        · simp at hu

theorem nbaFold_edgeQ_ctrl (N W AccW : Nat) (ins : MIns) (reg : MRegs) (w : MWires)
    (s : String) (hs : s = "done" ∨ s = "k" ∨ s = "busy" ∨ s = "drain") (v : LVec) :
    nbaFold s (edgeQ N W AccW ins reg w) v = nbaFold s (ctrlQ N ins reg) v := by
  rw [edgeQ, nbaFold_append, nbaFold_append, nbaFold_disj s (shQ N W reg w), nbaFold_disj s (cellQ N W AccW ins reg w)]
  · intro u hu
    have h := cellQ_not N W AccW ins reg w u hu
    rcases hs with rfl | rfl | rfl | rfl <;> simp [h]
  · intro u hu
    simp [shQ, wr] at hu
    rcases hu with rfl | rfl <;> rcases hs with rfl | rfl | rfl | rfl <;> simp

theorem nbaFold_edgeQ_sh (N W AccW : Nat) (ins : MIns) (reg : MRegs) (w : MWires)
    (s : String) (hs : s = "a_sh" ∨ s = "b_sh") (v : LVec) :
    nbaFold s (edgeQ N W AccW ins reg w) v = nbaFold s (shQ N W reg w) v := by
  rw [edgeQ, nbaFold_append, nbaFold_append, nbaFold_disj s (ctrlQ N ins reg), nbaFold_disj s (cellQ N W AccW ins reg w)]
  · intro u hu
    have h := cellQ_not N W AccW ins reg w u hu
    rcases hs with rfl | rfl <;> simp [h]
  · intro u hu
    have h := ctrlQ_not N ins reg u hu
    rcases hs with rfl | rfl <;> simp [h]

theorem nbaFold_edgeQ_cell (N W AccW : Nat) (ins : MIns) (reg : MRegs) (w : MWires)
    (s : String) (hs : s = "r0" ∨ s = "r1" ∨ s = "C") (v : LVec) :
    nbaFold s (edgeQ N W AccW ins reg w) v = nbaFold s (cellQ N W AccW ins reg w) v := by
  rw [edgeQ, nbaFold_append, nbaFold_append, nbaFold_disj s (ctrlQ N ins reg), nbaFold_disj s (shQ N W reg w)]
  · intro u hu
    simp [shQ, wr] at hu
    rcases hu with rfl | rfl <;> rcases hs with rfl | rfl | rfl <;> simp
  · intro u hu
    have h := ctrlQ_not N ins reg u hu
    rcases hs with rfl | rfl | rfl <;> simp [h]

theorem nbaFold_insertEntries_rowMajor {N E : Nat} (s : String) {f : Nat → Nat → NbaQueue2}
    (g : Nat → LVec) (h : ∀ i j, i < N → j < N →
      ∀ v, nbaFold s (f i j) v = v.insertAt ((i * N + j) * E) (g (i * N + j))) :
    ∀ v, nbaFold s ((List.range N).flatMap fun i => (List.range N).flatMap (f i)) v =
      LVec.insertEntries E g (N * N) v := by
  suffices ∀ M, M ≤ N → ∀ v,
      nbaFold s ((List.range M).flatMap fun i => (List.range N).flatMap (f i)) v =
        LVec.insertEntries E g (M * N) v from this N (Nat.le_refl _)
  intro M; induction M with
  | zero => intro _ v; simp [nbaFold, LVec.insertEntries]
  | succ M ih =>
    intro hM v
    rw [List.range_succ, List.flatMap_append, nbaFold_append, ih (by omega)]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    have hinner : ∀ K, K ≤ N → ∀ u,
        nbaFold s ((List.range K).flatMap (f M)) u =
          (List.range K).foldl (fun acc j => acc.insertAt ((M * N + j) * E) (g (M * N + j))) u := by
      intro K; induction K with
      | zero => intro _ u; rfl
      | succ K ihK =>
        intro hK u
        rw [List.range_succ, List.flatMap_append, nbaFold_append, ihK (by omega)]
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.foldl_append, List.foldl_cons, List.foldl_nil]
        exact h M K (by omega) (by omega) _
    rw [hinner N (Nat.le_refl _), Nat.succ_mul]
    unfold LVec.insertEntries
    rw [List.range_add, List.foldl_append, List.foldl_map]

theorem nbaFold_noop_rowMajor {N : Nat} (s : String) {f : Nat → Nat → NbaQueue2}
    (h : ∀ i j, i < N → j < N → ∀ v, nbaFold s (f i j) v = v) :
    ∀ v, nbaFold s ((List.range N).flatMap fun i => (List.range N).flatMap (f i)) v = v := by
  suffices ∀ M, M ≤ N → ∀ v,
      nbaFold s ((List.range M).flatMap fun i => (List.range N).flatMap (f i)) v = v from this N (Nat.le_refl _)
  intro M; induction M with
  | zero => intro _ v; rfl
  | succ M ih =>
    intro hM v
    rw [List.range_succ, List.flatMap_append, nbaFold_append, ih (by omega)]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    suffices ∀ K, K ≤ N → ∀ u, nbaFold s ((List.range K).flatMap (f M)) u = u from this N (Nat.le_refl _) v
    intro K; induction K with
    | zero => intro _ u; rfl
    | succ K ihK =>
      intro hK u
      rw [List.range_succ, List.flatMap_append, nbaFold_append, ihK (by omega)]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      exact h M K (by omega) (by omega) u

theorem resizeU_self (v : LVec) : v.resizeU v.width = v := by
  apply LVec.ext_getElem?; intro i
  simp only [LVec.resizeU, LVec.width, Array.getElem?_ofFn]
  by_cases hi : i < v.bits.size <;> simp [hi]

/-- Row `c` of the next `r0` is `t4` row `2c` of the settled wires. -/
theorem nextRegs_r0 {N W AccW : Nat} (ins : MIns) (reg : MRegs) (hw : WdRegs N W AccW reg) {i j : Nat}
    (hi : i < N) (hj : j < N) :
    (nextRegs N W AccW ins reg).r0.extract ((i * N + j) * (2 * W + 2)) (2 * W + 2) =
      (wSet N W AccW ins reg).t4.extract ((i * N + j) * 2 * (2 * W + 2)) (2 * W + 2) := by
  simp only [nextRegs]
  rw [nbaFold_edgeQ_cell N W AccW ins reg _ "r0" (.inl rfl), cellQ]
  have h1 : ∀ i j, i < N → j < N → ∀ v,
      nbaFold "r0" (rQ N W (wSet N W AccW ins reg) i j ++ cQ N W AccW ins reg (wSet N W AccW ins reg) i j) v =
        v.insertAt ((i * N + j) * (2 * W + 2))
          ((wSet N W AccW ins reg).t4.extract ((i * N + j) * 2 * (2 * W + 2)) (2 * W + 2)) := by
    intro i j _ _ v
    rw [nbaFold_append, nbaFold_disj "r0" (cQ ..) _ (fun u hu => by
      unfold cQ at hu
      split at hu
      · simp at hu; rw [hu]; simp
      · split at hu
        · simp at hu; rw [hu]; simp
        · split at hu
          · split at hu <;> (simp at hu; rw [hu]; simp)
          · simp at hu)]
    have hre := resizeU_self ((wSet N W AccW ins reg).t4.extract ((i * N + j) * 2 * (2 * W + 2)) (2 * W + 2))
    simp only [LVec.width_extract] at hre
    simp [nbaFold, rQ, hre]
  rw [nbaFold_insertEntries_rowMajor (E := 2 * W + 2) "r0"
    (fun r => (wSet N W AccW ins reg).t4.extract (r * 2 * (2 * W + 2)) (2 * W + 2)) h1]
  exact LVec.extract_insertEntries (fun _ => by simp) _ (N * N) (by rw [hw.2.2.2.2.2.2.2.1]; exact Nat.le_refl _) _ (cell_lt hi hj)

theorem nextRegs_r1 {N W AccW : Nat} (ins : MIns) (reg : MRegs) (hw : WdRegs N W AccW reg) {i j : Nat}
    (hi : i < N) (hj : j < N) :
    (nextRegs N W AccW ins reg).r1.extract ((i * N + j) * (2 * W + 2)) (2 * W + 2) =
      (wSet N W AccW ins reg).t4.extract (((i * N + j) * 2 + 1) * (2 * W + 2)) (2 * W + 2) := by
  simp only [nextRegs]
  rw [nbaFold_edgeQ_cell N W AccW ins reg _ "r1" (.inr (.inl rfl)), cellQ]
  have h1 : ∀ i j, i < N → j < N → ∀ v,
      nbaFold "r1" (rQ N W (wSet N W AccW ins reg) i j ++ cQ N W AccW ins reg (wSet N W AccW ins reg) i j) v =
        v.insertAt ((i * N + j) * (2 * W + 2))
          ((wSet N W AccW ins reg).t4.extract (((i * N + j) * 2 + 1) * (2 * W + 2)) (2 * W + 2)) := by
    intro i j _ _ v
    rw [nbaFold_append, nbaFold_disj "r1" (cQ ..) _ (fun u hu => by
      unfold cQ at hu
      split at hu
      · simp at hu; rw [hu]; simp
      · split at hu
        · simp at hu; rw [hu]; simp
        · split at hu
          · split at hu <;> (simp at hu; rw [hu]; simp)
          · simp at hu)]
    have hre := resizeU_self ((wSet N W AccW ins reg).t4.extract (((i * N + j) * 2 + 1) * (2 * W + 2)) (2 * W + 2))
    simp only [LVec.width_extract] at hre
    simp [nbaFold, rQ, hre]
  rw [nbaFold_insertEntries_rowMajor (E := 2 * W + 2) "r1"
    (fun r => (wSet N W AccW ins reg).t4.extract ((r * 2 + 1) * (2 * W + 2)) (2 * W + 2)) h1]
  exact LVec.extract_insertEntries (fun _ => by simp) _ (N * N) (by rw [hw.2.2.2.2.2.2.2.2]; exact Nat.le_refl _) _ (cell_lt hi hj)

/-- **The next `(r0, r1)` hold the chunk** the edge sampled. -/
theorem next_pairSum {N W AccW t : Nat} (hN256 : N ≤ 256) (hW : 1 ≤ W) (hW127 : W ≤ 127)
    (A B : BitVec (N * N * W)) {ins : MIns} {reg : MRegs} {bs : Bool} (hw : WdRegs N W AccW reg)
    (hs : ins.s = knownBit bs)
    (hsrc : (bs || decide (N ≤ 4)) = true ∧ t = 0 ∧ ins.a = .ofBitVec A ∧ ins.b = .ofBitVec B ∨
            (bs || decide (N ≤ 4)) = false ∧ reg.ash = .ofBitVec (padA N W A >>> (t * W)) ∧
              reg.bsh = .ofBitVec (padB N W B >>> (t * (N * W)))) :
    PairSum N W A B t (nextRegs N W AccW ins reg).r0 (nextRegs N W AccW ins reg).r1 := by
  have hfx := wSet_fix N W AccW ins reg
  have hsa : (wSet N W AccW ins reg).sa = .ofBitVec (padA N W A >>> (t * W)) := by
    refine sa_fix hN256 hfx hs (A := A) ?_
    rcases hsrc with ⟨hb, rfl, ha, -⟩ | ⟨hb, hx, -⟩
    · exact .inl ⟨hb, ha, by simp⟩
    · exact .inr ⟨hb, hx⟩
  have hsb : (wSet N W AccW ins reg).sb = .ofBitVec (padB N W B >>> (t * (N * W))) := by
    refine sb_fix hN256 hfx hs (B := B) ?_
    rcases hsrc with ⟨hb, rfl, -, hb'⟩ | ⟨hb, -, hx⟩
    · exact .inl ⟨hb, hb', by simp⟩
    · exact .inr ⟨hb, hx⟩
  intro i j hi hj
  obtain ⟨x0, x1, h0, h1, hsum⟩ := cell_fix hfx hsa hsb hW hW127 hi hj
  refine ⟨x0, x1, by rw [nextRegs_r0 ins reg hw hi hj, h0], by rw [nextRegs_r1 ins reg hw hi hj, h1], ?_⟩
  rw [hsum, isum_chunk4 A B t i j hi hj]

theorem toNat_mul_lt {w a b : Nat} (ha : a < 2 ^ w) (hb : b < 2 ^ w) (hab : a * b < 2 ^ w) :
    (BitVec.ofNat w a * BitVec.ofNat w b).toNat = a * b := by
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb,
    Nat.mod_eq_of_lt hab]

theorem toNat_mul3_lt {w a b c : Nat} (ha : a < 2 ^ w) (hb : b < 2 ^ w) (hc : c < 2 ^ w)
    (hab : a * b < 2 ^ w) (habc : a * b * c < 2 ^ w) :
    (BitVec.ofNat w a * BitVec.ofNat w b * BitVec.ofNat w c).toNat = a * b * c := by
  rw [BitVec.toNat_mul, toNat_mul_lt ha hb hab, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc, Nat.mod_eq_of_lt habc]

theorem shA_ofBitVec {W n : Nat} (hW127 : W ≤ 127) (v : BitVec n) :
    shA W (.ofBitVec v) = .ofBitVec (v >>> (4 * W)) := by
  have h2' : LVec.ofInt 32 2 = LVec.ofBitVec 2#32 := by decide
  have hyW : (BitVec.ofNat 32 2 * BitVec.ofNat 32 W).toNat = 2 * W :=
    toNat_mul_lt (by decide) (by simp only [Nat.reducePow]; omega) (by simp only [Nat.reducePow]; omega)
  simp only [shA, h2', LVec.ofInt_eq_ofBitVec, BitVec.ofInt_natCast, LVec.mul_ofBitVec,
    LVec.shr_ofBitVec, hyW, ← BitVec.shiftRight_add]
  congr 2; omega

theorem shB_ofBitVec {N W n : Nat} (hN256 : N ≤ 256) (hW127 : W ≤ 127) (v : BitVec n) :
    shB N W (.ofBitVec v) = .ofBitVec (v >>> (4 * (N * W))) := by
  have h2' : LVec.ofInt 32 2 = LVec.ofBitVec 2#32 := by decide
  have h2NW : 2 * N * W < 2 ^ 32 := by
    have : 2 * N * W ≤ 2 * 256 * 127 := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hN256) hW127
    simp only [Nat.reducePow]; omega
  have hyNW : (BitVec.ofNat 32 2 * BitVec.ofNat 32 N * BitVec.ofNat 32 W).toNat = 2 * N * W :=
    toNat_mul3_lt (by decide) (by simp only [Nat.reducePow]; omega) (by simp only [Nat.reducePow]; omega)
      (by simp only [Nat.reducePow]; omega) h2NW
  simp only [shB, h2', LVec.ofInt_eq_ofBitVec, BitVec.ofInt_natCast, LVec.mul_ofBitVec,
    LVec.shr_ofBitVec, hyNW, ← BitVec.shiftRight_add]
  congr 2; rw [Nat.mul_assoc]; omega

theorem ge_four_iff {t N : Nat} (ht : t < N) (hN256 : N ≤ 256) :
    BitVec.ofNat 32 N ≤ BitVec.ofNat 32 t + 4#32 ↔ N ≤ t + 4 := by
  rw [BitVec.le_def, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  simp only [Nat.reducePow]; omega

/-- The shift registers are rewritten every edge from the selected operands `sa`/`sb`. -/
theorem next_shift {N W AccW : Nat} (hN256 : N ≤ 256) (hW127 : W ≤ 127) (A B : BitVec (N * N * W))
    {ins : MIns} {reg : MRegs} {bs : Bool} {t : Nat} (hw : WdRegs N W AccW reg) (hs : ins.s = knownBit bs)
    (hsrc : (bs || decide (N ≤ 4)) = true ∧ t = 0 ∧ ins.a = .ofBitVec A ∧ ins.b = .ofBitVec B ∨
            (bs || decide (N ≤ 4)) = false ∧ reg.ash = .ofBitVec (padA N W A >>> (t * W)) ∧
              reg.bsh = .ofBitVec (padB N W B >>> (t * (N * W)))) :
    (nextRegs N W AccW ins reg).ash = .ofBitVec (padA N W A >>> ((t + 4) * W)) ∧
    (nextRegs N W AccW ins reg).bsh = .ofBitVec (padB N W B >>> ((t + 4) * (N * W))) := by
  have hfx := wSet_fix N W AccW ins reg
  have hsa : (wSet N W AccW ins reg).sa = .ofBitVec (padA N W A >>> (t * W)) := by
    refine sa_fix hN256 hfx hs (A := A) ?_
    rcases hsrc with ⟨hb, rfl, ha, -⟩ | ⟨hb, hx, -⟩
    · exact .inl ⟨hb, ha, by simp⟩
    · exact .inr ⟨hb, hx⟩
  have hsb : (wSet N W AccW ins reg).sb = .ofBitVec (padB N W B >>> (t * (N * W))) := by
    refine sb_fix hN256 hfx hs (B := B) ?_
    rcases hsrc with ⟨hb, rfl, -, hb'⟩ | ⟨hb, -, hx⟩
    · exact .inl ⟨hb, hb', by simp⟩
    · exact .inr ⟨hb, hx⟩
  obtain ⟨-, -, -, -, -, whash, whbsh, -, -⟩ := hw
  have eA : t * W + 4 * W = (t + 4) * W := by rw [← Nat.add_mul]
  have eB : t * (N * W) + 4 * (N * W) = (t + 4) * (N * W) := by rw [← Nat.add_mul]
  constructor
  · simp only [nextRegs]; rw [nbaFold_edgeQ_sh N W AccW ins reg _ "a_sh" (.inl rfl)]
    simp [shQ, hsa, shA_ofBitVec hW127, wr, whash, nbaFold, LVec.resizeU_ofBitVec, BitVec.setWidth_eq,
      LVec.insertAt_zero_of_width_eq, ← BitVec.shiftRight_add, eA]
  · simp only [nextRegs]; rw [nbaFold_edgeQ_sh N W AccW ins reg _ "b_sh" (.inr rfl)]
    simp [shQ, hsb, shB_ofBitVec hN256 hW127, wr, whbsh, nbaFold, LVec.resizeU_ofBitVec, BitVec.setWidth_eq,
      LVec.insertAt_zero_of_width_eq, ← BitVec.shiftRight_add, eB]

/-! ### Cycle transitions on `nextRegs` -/

theorem next_reset {N W AccW : Nat} {ins : MIns} {reg : MRegs}
    (hr : ins.r = knownBit true) (hw : WdRegs N W AccW reg) :
    (nextRegs N W AccW ins reg).dn = knownBit false ∧
    (nextRegs N W AccW ins reg).bz = knownBit false ∧
    (nextRegs N W AccW ins reg).dr = knownBit false := by
  have hl0 : (⟨#[.l0]⟩ : LVec) = knownBit false := knownBit_false_eq.symm
  obtain ⟨hdn, -, -, hbz, hdr, -, -, -, -⟩ := hw
  simp only [nextRegs]
  rw [nbaFold_edgeQ_ctrl N W AccW ins reg _ "done" (.inl rfl),
      nbaFold_edgeQ_ctrl N W AccW ins reg _ "busy" (.inr (.inr (.inl rfl))),
      nbaFold_edgeQ_ctrl N W AccW ins reg _ "drain" (.inr (.inr (.inr rfl)))]
  simp [ctrlQ, hr, wr, hdn, hbz, hdr, nbaFold, LVec.resizeU_one_l0, hl0,
    LVec.insertAt_zero_of_width_eq]

theorem next_idle {N W AccW : Nat} (hN256 : N ≤ 256) {ins : MIns} {reg : MRegs}
    (hr : ins.r = knownBit false) (hs : ins.s = knownBit false)
    (hbz : reg.bz = knownBit false) (hdr : reg.dr = knownBit false) :
    (nextRegs N W AccW ins reg).dn = reg.dn ∧
    (nextRegs N W AccW ins reg).c = reg.c ∧
    (nextRegs N W AccW ins reg).bz = knownBit false ∧
    (nextRegs N W AccW ins reg).dr = knownBit false := by
  simp only [nextRegs]
  rw [nbaFold_edgeQ_ctrl N W AccW ins reg _ "done" (.inl rfl),
      nbaFold_edgeQ_cell N W AccW ins reg _ "C" (.inr (.inr rfl)),
      nbaFold_edgeQ_ctrl N W AccW ins reg _ "busy" (.inr (.inr (.inl rfl))),
      nbaFold_edgeQ_ctrl N W AccW ins reg _ "drain" (.inr (.inr (.inr rfl)))]
  have hc0 : ctrlQ N ins reg = [] := by
    simp [ctrlQ, hr, hs, hbz, hdr, scmpGt4_known hN256, landL_knownBit]
  have hC : nbaFold "C" (cellQ N W AccW ins reg (wSet N W AccW ins reg)) reg.c = reg.c := by
    rw [cellQ]
    refine nbaFold_noop_rowMajor "C" (fun i j _ _ v => ?_) reg.c
    simp [rQ, cQ, hs, hbz, hdr, scmpGt4_known hN256, landL_knownBit, nbaFold]
  rw [hc0, hC]
  simp [hbz, hdr, nbaFold]

theorem next_start_le4 {N W AccW : Nat} (hN4 : N ≤ 4) (hW : 1 ≤ W) (hW127 : W ≤ 127)
    (A B : BitVec (N * N * W)) {ins : MIns} {reg : MRegs}
    (hr : ins.r = knownBit false) (hs : ins.s = knownBit true)
    (ha : ins.a = .ofBitVec A) (hb : ins.b = .ofBitVec B) (hw : WdRegs N W AccW reg) :
    (nextRegs N W AccW ins reg).dn = knownBit false ∧
    (nextRegs N W AccW ins reg).bz = knownBit false ∧
    (nextRegs N W AccW ins reg).dr = knownBit true ∧
    PairSum N W A B 0 (nextRegs N W AccW ins reg).r0 (nextRegs N W AccW ins reg).r1 := by
  have hN256 : N ≤ 256 := by omega
  have hl0 : (⟨#[.l0]⟩ : LVec) = knownBit false := knownBit_false_eq.symm
  have hl1 : (⟨#[.l1]⟩ : LVec) = knownBit true := knownBit_true_eq.symm
  have hw0 := hw
  obtain ⟨hdn, -, -, hbz, hdr, -, -, -, -⟩ := hw0
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [nextRegs]; rw [nbaFold_edgeQ_ctrl N W AccW ins reg _ "done" (.inl rfl)]
    simp [ctrlQ, hr, hs, scmpLe4_known hN256, hN4, wr, hdn, nbaFold, LVec.resizeU_one_l0,
      hl0, LVec.insertAt_zero_of_width_eq]
  · simp only [nextRegs]; rw [nbaFold_edgeQ_ctrl N W AccW ins reg _ "busy" (.inr (.inr (.inl rfl)))]
    simp [ctrlQ, hr, hs, scmpLe4_known hN256, hN4, wr, hbz, nbaFold, LVec.resizeU_one_l0,
      hl0, LVec.insertAt_zero_of_width_eq]
  · simp only [nextRegs]; rw [nbaFold_edgeQ_ctrl N W AccW ins reg _ "drain" (.inr (.inr (.inr rfl)))]
    simp [ctrlQ, hr, hs, scmpLe4_known hN256, hN4, wr, hdr, nbaFold, LVec.resizeU_one_l1,
      hl1, LVec.insertAt_zero_of_width_eq]
  · exact next_pairSum hN256 hW hW127 A B hw hs (.inl ⟨by simp, rfl, ha, hb⟩)

theorem next_start_gt4 {N W AccW : Nat} (hN4 : 4 < N) (hN256 : N ≤ 256) (hW : 1 ≤ W) (hW127 : W ≤ 127)
    (A B : BitVec (N * N * W)) {ins : MIns} {reg : MRegs}
    (hr : ins.r = knownBit false) (hs : ins.s = knownBit true)
    (ha : ins.a = .ofBitVec A) (hb : ins.b = .ofBitVec B) (hw : WdRegs N W AccW reg) :
    (nextRegs N W AccW ins reg).dn = knownBit false ∧
    (nextRegs N W AccW ins reg).bz = knownBit true ∧
    (nextRegs N W AccW ins reg).dr = knownBit false ∧
    (nextRegs N W AccW ins reg).k = .ofBitVec (BitVec.ofNat 32 4) ∧
    (nextRegs N W AccW ins reg).ash = .ofBitVec (padA N W A >>> (4 * W)) ∧
    (nextRegs N W AccW ins reg).bsh = .ofBitVec (padB N W B >>> (4 * (N * W))) ∧
    (nextRegs N W AccW ins reg).c = accC N W AccW A B 0 ∧
    PairSum N W A B 0 (nextRegs N W AccW ins reg).r0 (nextRegs N W AccW ins reg).r1 := by
  have hnot4 : ¬ (N ≤ 4) := by omega
  have hl0 : (⟨#[.l0]⟩ : LVec) = knownBit false := knownBit_false_eq.symm
  have hl1 : (⟨#[.l1]⟩ : LVec) = knownBit true := knownBit_true_eq.symm
  have hw0 := hw
  obtain ⟨hdn, hc, hk, hbz, hdr, -, -, -, -⟩ := hw0
  have hsh := next_shift (t := 0) hN256 hW127 A B hw hs (.inl ⟨by simp, rfl, ha, hb⟩)
  simp only [Nat.zero_add] at hsh
  refine ⟨?_, ?_, ?_, ?_, hsh.1, hsh.2, ?_, ?_⟩
  · simp only [nextRegs]; rw [nbaFold_edgeQ_ctrl N W AccW ins reg _ "done" (.inl rfl)]
    simp [ctrlQ, hr, hs, scmpLe4_known hN256, hnot4, wr, hdn, nbaFold, LVec.resizeU_one_l0,
      hl0, LVec.insertAt_zero_of_width_eq]
  · simp only [nextRegs]; rw [nbaFold_edgeQ_ctrl N W AccW ins reg _ "busy" (.inr (.inr (.inl rfl)))]
    simp [ctrlQ, hr, hs, scmpLe4_known hN256, hnot4, wr, hbz, nbaFold, LVec.resizeU_one_l1,
      hl1, LVec.insertAt_zero_of_width_eq]
  · simp only [nextRegs]; rw [nbaFold_edgeQ_ctrl N W AccW ins reg _ "drain" (.inr (.inr (.inr rfl)))]
    simp [ctrlQ, hr, hs, scmpLe4_known hN256, hnot4, wr, hdr, nbaFold, LVec.resizeU_one_l0,
      hl0, LVec.insertAt_zero_of_width_eq]
  · simp only [nextRegs]; rw [nbaFold_edgeQ_ctrl N W AccW ins reg _ "k" (.inr (.inl rfl))]
    simp [ctrlQ, hr, hs, scmpLe4_known hN256, hnot4, wr, hk, nbaFold,
      LVec.resizeU_ofBitVec, BitVec.setWidth_eq, LVec.insertAt_zero_of_width_eq]
  · simp only [nextRegs]; rw [nbaFold_edgeQ_cell N W AccW ins reg _ "C" (.inr (.inr rfl)), cellQ]
    have h1 : ∀ i j, i < N → j < N → ∀ v,
        nbaFold "C" (rQ N W (wSet N W AccW ins reg) i j ++ cQ N W AccW ins reg (wSet N W AccW ins reg) i j) v =
          v.insertAt ((i * N + j) * AccW) (LVec.ofBitVec (BitVec.ofInt AccW (psum N W A B 0 ((i * N + j) / N) ((i * N + j) % N)))) := by
      intro i j _ _ v
      simp [rQ, cQ, hs, scmpGt4_known hN256, hN4, landL_knownBit, nbaFold, psum,
        LVec.resizeU_ofBitVec, BitVec.setWidth_eq]
    rw [nbaFold_insertEntries_rowMajor (E := AccW) "C"
      (fun r => LVec.ofBitVec (BitVec.ofInt AccW (psum N W A B 0 (r / N) (r % N)))) h1,
      LVec.insertEntries_ofBitVec _ _ hc]
    rfl
  · exact next_pairSum hN256 hW hW127 A B hw hs (.inl ⟨by simp, rfl, ha, hb⟩)

theorem next_busy_gt4 {N W AccW j : Nat} (hN4 : 4 < N) (hN256 : N ≤ 256) (hW : 1 ≤ W) (hW127 : W ≤ 127)
    (hj1 : 1 ≤ j) (hjN : 4 * j < N)
    (A B : BitVec (N * N * W)) {ins : MIns} {reg : MRegs}
    (hr : ins.r = knownBit false) (hs : ins.s = knownBit false)
    (hdn : reg.dn = knownBit false) (hbz : reg.bz = knownBit true) (hdr : reg.dr = knownBit false)
    (hk : reg.k = .ofBitVec (BitVec.ofNat 32 (4 * j)))
    (hash : reg.ash = .ofBitVec (padA N W A >>> (4 * j * W)))
    (hbsh : reg.bsh = .ofBitVec (padB N W B >>> (4 * j * (N * W))))
    (hc : reg.c = accC N W AccW A B (4 * (j - 1)))
    (hp : PairSum N W A B (4 * (j - 1)) reg.r0 reg.r1)
    (hw : WdRegs N W AccW reg) :
    (nextRegs N W AccW ins reg).dn = knownBit false ∧
    (nextRegs N W AccW ins reg).bz = knownBit (decide (¬ N ≤ 4 * j + 4)) ∧
    (nextRegs N W AccW ins reg).dr = knownBit (decide (N ≤ 4 * j + 4)) ∧
    (nextRegs N W AccW ins reg).k = .ofBitVec (BitVec.ofNat 32 (4 * (j + 1))) ∧
    (nextRegs N W AccW ins reg).ash = .ofBitVec (padA N W A >>> (4 * (j + 1) * W)) ∧
    (nextRegs N W AccW ins reg).bsh = .ofBitVec (padB N W B >>> (4 * (j + 1) * (N * W))) ∧
    (nextRegs N W AccW ins reg).c = accC N W AccW A B (4 * j) ∧
    PairSum N W A B (4 * j) (nextRegs N W AccW ins reg).r0 (nextRegs N W AccW ins reg).r1 := by
  have hl0 : (⟨#[.l0]⟩ : LVec) = knownBit false := knownBit_false_eq.symm
  have hl1 : (⟨#[.l1]⟩ : LVec) = knownBit true := knownBit_true_eq.symm
  have hge : (LVec.ofLogic ((reg.k.add (LVec.ofBitVec 4#32)).ge (LVec.ofInt 32 (N : Int)))).condTrue =
      decide (N ≤ 4 * j + 4) := by
    rw [hk, LVec.ofInt_eq_ofBitVec, BitVec.ofInt_natCast, LVec.add_ofBitVec, LVec.ge_ofBitVec,
      LVec.ofLogic_ofBool, condTrue_knownBit]
    exact decide_eq_decide.mpr (ge_four_iff hjN hN256)
  have h4j : 4 * (j - 1) + 4 = 4 * j := by omega
  have h4j1 : 4 * j + 4 = 4 * (j + 1) := by omega
  have hsrc : (false || decide (N ≤ 4)) = false ∧ reg.ash = .ofBitVec (padA N W A >>> (4 * j * W)) ∧
      reg.bsh = .ofBitVec (padB N W B >>> (4 * j * (N * W))) := ⟨by simp; omega, hash, hbsh⟩
  have hsh := next_shift hN256 hW127 A B hw hs (.inr hsrc)
  rw [h4j1] at hsh
  have hw0 := hw
  obtain ⟨whdn, whc, whk, whbz, whdr, -, -, -, -⟩ := hw0
  refine ⟨?_, ?_, ?_, ?_, hsh.1, hsh.2, ?_, next_pairSum hN256 hW hW127 A B hw hs (.inr hsrc)⟩
  · simp only [nextRegs]; rw [nbaFold_edgeQ_ctrl N W AccW ins reg _ "done" (.inl rfl)]
    by_cases hf : N ≤ 4 * j + 4 <;>
      simp [ctrlQ, hr, hs, hbz, hdn, scmpGt4_known hN256, hN4, landL_knownBit, hge, hf, wr, nbaFold]
  · simp only [nextRegs]; rw [nbaFold_edgeQ_ctrl N W AccW ins reg _ "busy" (.inr (.inr (.inl rfl)))]
    by_cases hf : N ≤ 4 * j + 4 <;>
      simp [ctrlQ, hr, hs, hbz, scmpGt4_known hN256, hN4, landL_knownBit, hge, hf, wr, whbz, nbaFold,
        LVec.resizeU_one_l0, hl0, LVec.insertAt_zero_of_width_eq]
  · simp only [nextRegs]; rw [nbaFold_edgeQ_ctrl N W AccW ins reg _ "drain" (.inr (.inr (.inr rfl)))]
    by_cases hf : N ≤ 4 * j + 4 <;>
      simp [ctrlQ, hr, hs, hbz, hdr, scmpGt4_known hN256, hN4, landL_knownBit, hge, hf, wr, whdr, nbaFold,
        LVec.resizeU_one_l1, hl1, LVec.insertAt_zero_of_width_eq]
  · simp only [nextRegs]; rw [nbaFold_edgeQ_ctrl N W AccW ins reg _ "k" (.inr (.inl rfl))]
    by_cases hf : N ≤ 4 * j + 4 <;>
      (simp only [ctrlQ, hr, hs, hbz, scmpGt4_known hN256, hN4, landL_knownBit, hge, hf,
        decide_true, decide_false, Bool.true_and, condTrue_knownBit, Bool.false_eq_true, ↓reduceIte]
       simp [hk, wr, nbaFold, LVec.add_ofBitVec, LVec.resizeU_ofBitVec, BitVec.setWidth_eq,
         LVec.insertAt_zero_of_width_eq, BitVec.ofNat_add_ofNat, h4j1])
  · simp only [nextRegs]; rw [nbaFold_edgeQ_cell N W AccW ins reg _ "C" (.inr (.inr rfl)), cellQ]
    have h1 : ∀ i j', i < N → j' < N → ∀ v,
        nbaFold "C" (rQ N W (wSet N W AccW ins reg) i j' ++ cQ N W AccW ins reg (wSet N W AccW ins reg) i j') v =
          v.insertAt ((i * N + j') * AccW) (LVec.ofBitVec (BitVec.ofInt AccW (psum N W A B (4 * j) ((i * N + j') / N) ((i * N + j') % N)))) := by
      intro i j' hi hj' v
      have hadd := addCV_of_pairSum (AccW := AccW) (ins := ins) hW hW127 hp hi hj'
      rw [h4j] at hadd
      simp [rQ, cQ, hs, hbz, hc, scmpGt4_known hN256, hN4, landL_knownBit,
        nbaFold, hadd, LVec.resizeU_ofBitVec, BitVec.setWidth_eq, rm_div hj', rm_mod hj']
    rw [nbaFold_insertEntries_rowMajor (E := AccW) "C"
      (fun r => LVec.ofBitVec (BitVec.ofInt AccW (psum N W A B (4 * j) (r / N) (r % N)))) h1,
      LVec.insertEntries_ofBitVec _ _ whc]
    rfl

theorem next_drain {N W AccW t : Nat} (hN256 : N ≤ 256) (hW : 1 ≤ W) (hW127 : W ≤ 127)
    (ht : N ≤ t + 4) (ht0 : N ≤ 4 → t = 0)
    (A B : BitVec (N * N * W)) {ins : MIns} {reg : MRegs}
    (hr : ins.r = knownBit false) (hs : ins.s = knownBit false)
    (hbz : reg.bz = knownBit false) (hdr : reg.dr = knownBit true)
    (hc : 4 < N → reg.c = accC N W AccW A B t)
    (hp : PairSum N W A B t reg.r0 reg.r1)
    (hw : WdRegs N W AccW reg) :
    (nextRegs N W AccW ins reg).dn = knownBit true ∧
    (nextRegs N W AccW ins reg).bz = knownBit false ∧
    (nextRegs N W AccW ins reg).dr = knownBit false ∧
    (nextRegs N W AccW ins reg).c = .ofBitVec (Tasks.Matmul.product N W AccW A B) := by
  have hl0 : (⟨#[.l0]⟩ : LVec) = knownBit false := knownBit_false_eq.symm
  have hl1 : (⟨#[.l1]⟩ : LVec) = knownBit true := knownBit_true_eq.symm
  obtain ⟨whdn, whc, -, -, whdr, -, -, -, -⟩ := hw
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [nextRegs]; rw [nbaFold_edgeQ_ctrl N W AccW ins reg _ "done" (.inl rfl)]
    simp [ctrlQ, hr, hs, hbz, hdr, scmpGt4_known hN256, landL_knownBit, wr, whdn, nbaFold,
      LVec.resizeU_one_l1, hl1, LVec.insertAt_zero_of_width_eq]
  · simp only [nextRegs]; rw [nbaFold_edgeQ_ctrl N W AccW ins reg _ "busy" (.inr (.inr (.inl rfl)))]
    simp [ctrlQ, hr, hs, hbz, hdr, scmpGt4_known hN256, landL_knownBit, wr, nbaFold]
  · simp only [nextRegs]; rw [nbaFold_edgeQ_ctrl N W AccW ins reg _ "drain" (.inr (.inr (.inr rfl)))]
    simp [ctrlQ, hr, hs, hbz, hdr, scmpGt4_known hN256, landL_knownBit, wr, whdr, nbaFold,
      LVec.resizeU_one_l0, hl0, LVec.insertAt_zero_of_width_eq]
  · simp only [nextRegs]; rw [nbaFold_edgeQ_cell N W AccW ins reg _ "C" (.inr (.inr rfl)), cellQ]
    rw [← accC_ge N W AccW A B ht]
    have h1 : ∀ i j', i < N → j' < N → ∀ v,
        nbaFold "C" (rQ N W (wSet N W AccW ins reg) i j' ++ cQ N W AccW ins reg (wSet N W AccW ins reg) i j') v =
          v.insertAt ((i * N + j') * AccW) (LVec.ofBitVec (BitVec.ofInt AccW (psum N W A B (t + 4) ((i * N + j') / N) ((i * N + j') % N)))) := by
      intro i j' hi hj' v
      by_cases hle4 : N ≤ 4
      · obtain rfl := ht0 hle4
        have hset := setCV_of_pairSum (AccW := AccW) (ins := ins) hW hW127 hp hi hj'
        have hp4 : psum N W A B (0 + 4) i j' = chunk4 N W A B 0 i j' := by
          rw [psum_add4]; simp [psum]
        simp [rQ, cQ, hs, hbz, hdr, scmpGt4_known hN256, scmpLe4_known hN256, hle4, landL_knownBit,
          nbaFold, hset, LVec.resizeU_ofBitVec, BitVec.setWidth_eq, rm_div hj', rm_mod hj', hp4]
      · have hgt4 : 4 < N := by omega
        have hadd := addCV_of_pairSum (AccW := AccW) (ins := ins) hW hW127 hp hi hj'
        simp [rQ, cQ, hs, hbz, hdr, hc hgt4, scmpGt4_known hN256, scmpLe4_known hN256, hle4, landL_knownBit,
          nbaFold, hadd, LVec.resizeU_ofBitVec, BitVec.setWidth_eq, rm_div hj', rm_mod hj']
    rw [nbaFold_insertEntries_rowMajor (E := AccW) "C"
      (fun r => LVec.ofBitVec (BitVec.ofInt AccW (psum N W A B (t + 4) (r / N) (r % N)))) h1,
      LVec.insertEntries_ofBitVec _ _ whc]
    rfl

end Submission
end

/-! ===== Rules ===== -/
section
open LeanModels.Sv SvGolf SvGolf.Cycle

namespace Submission
set_option linter.unusedSimpArgs false

/-! # txtask-v2 rules for `mmD`: clock discipline, no qualified case, Moore outputs, X-safety -/

theorem mm_procs_mem {N W AccW : Nat} {P : Process2 → Prop} (h : ∀ p ∈ mmProcs N W AccW, P p) :
    ∀ p ∈ (mmD N W AccW).processes.toList, P p := fun p hp => h p (by simpa [mmD] using hp)

theorem mm_disciplined (N W AccW : Nat) : Tasks.Matmul.task.Disciplined (mmD N W AccW) := by
  refine ⟨by simp [Tasks.Matmul.task, mmD, mmDecls, Design2.inputNames], mm_procs_mem ?_⟩
  refine mm_forall ?_ ?_ ?_ ?_ fun i j _ _ => cell_forall ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals try (intro q _ p hp; simp only [lvProcs, List.mem_cons, List.not_mem_nil, or_false] at hp
                 rcases hp with rfl | rfl | rfl | rfl)
  all_goals try intro g kk _ _
  all_goals simp [Tasks.Matmul.task, pSa, pSb, pCtrl, pShift, pLeaf, planeE, abitE, prodE, oneP, lvU, lvV, lvT0, lvT1,
    xor3, maj3, majS, pR, pSm, kE, oneQ, smSx, addC, pC, sl, rowE, rowL, zs, c32, nb, amtA, amtB, condSel, condGt4,
    condLe4, condW8, Process2.isEdgePhase, edgeClock, asyncReset, processDataNames, stmtNames, stmtOptNames,
    stmtListNames, lhsNames, exprNames, exprListNames]

theorem mm_noq (N W AccW : Nat) : (mmD N W AccW).processes.toList.any Process2.hasQualifiedCase = false := by
  rw [List.any_eq_false]
  refine mm_procs_mem (P := fun p => ¬ p.hasQualifiedCase = true) ?_
  refine mm_forall ?_ ?_ ?_ ?_ fun i j _ _ => cell_forall ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals try (intro q _ p hp; simp only [lvProcs, List.mem_cons, List.not_mem_nil, or_false] at hp
                 rcases hp with rfl | rfl | rfl | rfl)
  all_goals try intro g kk _ _
  all_goals simp [pSa, pSb, pCtrl, pShift, pLeaf, lvU, lvV, lvT0, lvT1, pR, pSm, pC, nb,
    Process2.hasQualifiedCase, Stmt2.hasQualifiedCase, Stmt2.listHasQualifiedCase]

/-- **Rule 1 (`MooreOutDep`)**: no continuous assign writes `"done"` or `"C"`. -/
theorem mm_moore (N W AccW : Nat) : MooreOutDep (mmD N W AccW) [] := by
  refine ⟨fun n => n ≠ "done" ∧ n ≠ "C", ?_, ?_, ?_⟩
  · intro n hn _
    simp [mmD, mmDecls, Design2.inputNames] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl <;> decide
  · intro e he hS; clear hS
    simp only [combDeps, List.mem_flatMap] at he
    obtain ⟨p, hp, he⟩ := he
    revert e he
    refine mm_procs_mem (P := fun p => ∀ e ∈ processDeps p, e.1 ≠ "done" ∧ e.1 ≠ "C") ?_ p hp
    refine mm_forall ?_ ?_ ?_ ?_ fun i j _ _ => cell_forall ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals try (intro q _ p hp; simp only [lvProcs, List.mem_cons, List.not_mem_nil, or_false] at hp
                   rcases hp with rfl | rfl | rfl | rfl)
    all_goals try intro g kk _ _
    all_goals intro e he
    all_goals simp [pSa, pSb, pCtrl, pShift, pLeaf, lvU, lvV, lvT0, lvT1, pR, pSm, pC, rowL, processDeps,
      lhsTargets] at he
    all_goals (try rw [he]); (try simp)
  · intro o ho
    simp [mmD, mmDecls, Design2.outputNames] at ho
    rcases ho with rfl | rfl <;> simp

/-! ### Rule 3 -/

section sigW
variable (N W AccW : Nat)
@[simp] theorem sigW_clk : sigWidth (mmD N W AccW) "clk" = some (1) := by simp [sigWidth, mmD, mmDecls]
@[simp] theorem sigW_rst : sigWidth (mmD N W AccW) "rst" = some (1) := by simp [sigWidth, mmD, mmDecls]
@[simp] theorem sigW_start : sigWidth (mmD N W AccW) "start" = some (1) := by simp [sigWidth, mmD, mmDecls]
@[simp] theorem sigW_A : sigWidth (mmD N W AccW) "A" = some (N * N * W) := by simp [sigWidth, mmD, mmDecls]
@[simp] theorem sigW_B : sigWidth (mmD N W AccW) "B" = some (N * N * W) := by simp [sigWidth, mmD, mmDecls]
@[simp] theorem sigW_done : sigWidth (mmD N W AccW) "done" = some (1) := by simp [sigWidth, mmD, mmDecls]
@[simp] theorem sigW_C : sigWidth (mmD N W AccW) "C" = some (N * N * AccW) := by simp [sigWidth, mmD, mmDecls]
@[simp] theorem sigW_k : sigWidth (mmD N W AccW) "k" = some (32) := by simp [sigWidth, mmD, mmDecls]
@[simp] theorem sigW_busy : sigWidth (mmD N W AccW) "busy" = some (1) := by simp [sigWidth, mmD, mmDecls]
@[simp] theorem sigW_drain : sigWidth (mmD N W AccW) "drain" = some (1) := by simp [sigWidth, mmD, mmDecls]
@[simp] theorem sigW_ash : sigWidth (mmD N W AccW) "a_sh" = some ((N * N + 3) * W) := by simp [sigWidth, mmD, mmDecls]
@[simp] theorem sigW_sa : sigWidth (mmD N W AccW) "sa" = some ((N * N + 3) * W) := by simp [sigWidth, mmD, mmDecls]
@[simp] theorem sigW_bsh : sigWidth (mmD N W AccW) "b_sh" = some ((N * N + 3 * N) * W) := by simp [sigWidth, mmD, mmDecls]
@[simp] theorem sigW_sb : sigWidth (mmD N W AccW) "sb" = some ((N * N + 3 * N) * W) := by simp [sigWidth, mmD, mmDecls]
@[simp] theorem sigW_t0 : sigWidth (mmD N W AccW) "t0" = some (N * N * 32 * (2 * W + 2)) := by simp [sigWidth, mmD, mmDecls]
@[simp] theorem sigW_u1 : sigWidth (mmD N W AccW) "u1" = some (N * N * 8 * (2 * W + 2)) := by simp [sigWidth, mmD, mmDecls]
@[simp] theorem sigW_v1 : sigWidth (mmD N W AccW) "v1" = some (N * N * 8 * (2 * W + 2)) := by simp [sigWidth, mmD, mmDecls]
@[simp] theorem sigW_t2 : sigWidth (mmD N W AccW) "t2" = some (N * N * 8 * (2 * W + 2)) := by simp [sigWidth, mmD, mmDecls]
@[simp] theorem sigW_t1 : sigWidth (mmD N W AccW) "t1" = some (N * N * 16 * (2 * W + 2)) := by simp [sigWidth, mmD, mmDecls]
@[simp] theorem sigW_u2 : sigWidth (mmD N W AccW) "u2" = some (N * N * 4 * (2 * W + 2)) := by simp [sigWidth, mmD, mmDecls]
@[simp] theorem sigW_v2 : sigWidth (mmD N W AccW) "v2" = some (N * N * 4 * (2 * W + 2)) := by simp [sigWidth, mmD, mmDecls]
@[simp] theorem sigW_t3 : sigWidth (mmD N W AccW) "t3" = some (N * N * 4 * (2 * W + 2)) := by simp [sigWidth, mmD, mmDecls]
@[simp] theorem sigW_u3 : sigWidth (mmD N W AccW) "u3" = some (N * N * 2 * (2 * W + 2)) := by simp [sigWidth, mmD, mmDecls]
@[simp] theorem sigW_v3 : sigWidth (mmD N W AccW) "v3" = some (N * N * 2 * (2 * W + 2)) := by simp [sigWidth, mmD, mmDecls]
@[simp] theorem sigW_t4 : sigWidth (mmD N W AccW) "t4" = some (N * N * 2 * (2 * W + 2)) := by simp [sigWidth, mmD, mmDecls]
@[simp] theorem sigW_u4 : sigWidth (mmD N W AccW) "u4" = some (N * N * (2 * W + 2)) := by simp [sigWidth, mmD, mmDecls]
@[simp] theorem sigW_v4 : sigWidth (mmD N W AccW) "v4" = some (N * N * (2 * W + 2)) := by simp [sigWidth, mmD, mmDecls]
@[simp] theorem sigW_r0 : sigWidth (mmD N W AccW) "r0" = some (N * N * (2 * W + 2)) := by simp [sigWidth, mmD, mmDecls]
@[simp] theorem sigW_r1 : sigWidth (mmD N W AccW) "r1" = some (N * N * (2 * W + 2)) := by simp [sigWidth, mmD, mmDecls]
@[simp] theorem sigW_sm : sigWidth (mmD N W AccW) "sm" = some (N * N * (2 * W + 2)) := by simp [sigWidth, mmD, mmDecls]
@[simp] theorem sigWA_clk : Option.map Decl.width (Array.find? (fun dc => dc.name == "clk") (mmD N W AccW).decls) = some (1) := by simp [mmD, mmDecls]
@[simp] theorem sigWA_rst : Option.map Decl.width (Array.find? (fun dc => dc.name == "rst") (mmD N W AccW).decls) = some (1) := by simp [mmD, mmDecls]
@[simp] theorem sigWA_start : Option.map Decl.width (Array.find? (fun dc => dc.name == "start") (mmD N W AccW).decls) = some (1) := by simp [mmD, mmDecls]
@[simp] theorem sigWA_A : Option.map Decl.width (Array.find? (fun dc => dc.name == "A") (mmD N W AccW).decls) = some (N * N * W) := by simp [mmD, mmDecls]
@[simp] theorem sigWA_B : Option.map Decl.width (Array.find? (fun dc => dc.name == "B") (mmD N W AccW).decls) = some (N * N * W) := by simp [mmD, mmDecls]
@[simp] theorem sigWA_done : Option.map Decl.width (Array.find? (fun dc => dc.name == "done") (mmD N W AccW).decls) = some (1) := by simp [mmD, mmDecls]
@[simp] theorem sigWA_C : Option.map Decl.width (Array.find? (fun dc => dc.name == "C") (mmD N W AccW).decls) = some (N * N * AccW) := by simp [mmD, mmDecls]
@[simp] theorem sigWA_k : Option.map Decl.width (Array.find? (fun dc => dc.name == "k") (mmD N W AccW).decls) = some (32) := by simp [mmD, mmDecls]
@[simp] theorem sigWA_busy : Option.map Decl.width (Array.find? (fun dc => dc.name == "busy") (mmD N W AccW).decls) = some (1) := by simp [mmD, mmDecls]
@[simp] theorem sigWA_drain : Option.map Decl.width (Array.find? (fun dc => dc.name == "drain") (mmD N W AccW).decls) = some (1) := by simp [mmD, mmDecls]
@[simp] theorem sigWA_ash : Option.map Decl.width (Array.find? (fun dc => dc.name == "a_sh") (mmD N W AccW).decls) = some ((N * N + 3) * W) := by simp [mmD, mmDecls]
@[simp] theorem sigWA_sa : Option.map Decl.width (Array.find? (fun dc => dc.name == "sa") (mmD N W AccW).decls) = some ((N * N + 3) * W) := by simp [mmD, mmDecls]
@[simp] theorem sigWA_bsh : Option.map Decl.width (Array.find? (fun dc => dc.name == "b_sh") (mmD N W AccW).decls) = some ((N * N + 3 * N) * W) := by simp [mmD, mmDecls]
@[simp] theorem sigWA_sb : Option.map Decl.width (Array.find? (fun dc => dc.name == "sb") (mmD N W AccW).decls) = some ((N * N + 3 * N) * W) := by simp [mmD, mmDecls]
@[simp] theorem sigWA_t0 : Option.map Decl.width (Array.find? (fun dc => dc.name == "t0") (mmD N W AccW).decls) = some (N * N * 32 * (2 * W + 2)) := by simp [mmD, mmDecls]
@[simp] theorem sigWA_u1 : Option.map Decl.width (Array.find? (fun dc => dc.name == "u1") (mmD N W AccW).decls) = some (N * N * 8 * (2 * W + 2)) := by simp [mmD, mmDecls]
@[simp] theorem sigWA_v1 : Option.map Decl.width (Array.find? (fun dc => dc.name == "v1") (mmD N W AccW).decls) = some (N * N * 8 * (2 * W + 2)) := by simp [mmD, mmDecls]
@[simp] theorem sigWA_t2 : Option.map Decl.width (Array.find? (fun dc => dc.name == "t2") (mmD N W AccW).decls) = some (N * N * 8 * (2 * W + 2)) := by simp [mmD, mmDecls]
@[simp] theorem sigWA_t1 : Option.map Decl.width (Array.find? (fun dc => dc.name == "t1") (mmD N W AccW).decls) = some (N * N * 16 * (2 * W + 2)) := by simp [mmD, mmDecls]
@[simp] theorem sigWA_u2 : Option.map Decl.width (Array.find? (fun dc => dc.name == "u2") (mmD N W AccW).decls) = some (N * N * 4 * (2 * W + 2)) := by simp [mmD, mmDecls]
@[simp] theorem sigWA_v2 : Option.map Decl.width (Array.find? (fun dc => dc.name == "v2") (mmD N W AccW).decls) = some (N * N * 4 * (2 * W + 2)) := by simp [mmD, mmDecls]
@[simp] theorem sigWA_t3 : Option.map Decl.width (Array.find? (fun dc => dc.name == "t3") (mmD N W AccW).decls) = some (N * N * 4 * (2 * W + 2)) := by simp [mmD, mmDecls]
@[simp] theorem sigWA_u3 : Option.map Decl.width (Array.find? (fun dc => dc.name == "u3") (mmD N W AccW).decls) = some (N * N * 2 * (2 * W + 2)) := by simp [mmD, mmDecls]
@[simp] theorem sigWA_v3 : Option.map Decl.width (Array.find? (fun dc => dc.name == "v3") (mmD N W AccW).decls) = some (N * N * 2 * (2 * W + 2)) := by simp [mmD, mmDecls]
@[simp] theorem sigWA_t4 : Option.map Decl.width (Array.find? (fun dc => dc.name == "t4") (mmD N W AccW).decls) = some (N * N * 2 * (2 * W + 2)) := by simp [mmD, mmDecls]
@[simp] theorem sigWA_u4 : Option.map Decl.width (Array.find? (fun dc => dc.name == "u4") (mmD N W AccW).decls) = some (N * N * (2 * W + 2)) := by simp [mmD, mmDecls]
@[simp] theorem sigWA_v4 : Option.map Decl.width (Array.find? (fun dc => dc.name == "v4") (mmD N W AccW).decls) = some (N * N * (2 * W + 2)) := by simp [mmD, mmDecls]
@[simp] theorem sigWA_r0 : Option.map Decl.width (Array.find? (fun dc => dc.name == "r0") (mmD N W AccW).decls) = some (N * N * (2 * W + 2)) := by simp [mmD, mmDecls]
@[simp] theorem sigWA_r1 : Option.map Decl.width (Array.find? (fun dc => dc.name == "r1") (mmD N W AccW).decls) = some (N * N * (2 * W + 2)) := by simp [mmD, mmDecls]
@[simp] theorem sigWA_sm : Option.map Decl.width (Array.find? (fun dc => dc.name == "sm") (mmD N W AccW).decls) = some (N * N * (2 * W + 2)) := by simp [mmD, mmDecls]
@[simp] theorem width_l0 : (⟨#[.l0]⟩ : LVec).width = 1 := rfl
@[simp] theorem width_l1 : (⟨#[.l1]⟩ : LVec).width = 1 := rfl
end sigW

theorem rowFit {R M c x y : Nat} (P : Nat) (hc : c < R) (hx : x < M) (hy : y = c * M + x) :
    y * P + P ≤ R * M * P := hy ▸ fitRow P hc hx

theorem xs_leaf {N W AccW i j g kk : Nat} (hW : 1 ≤ W) (hi : i < N) (hj : j < N) (hk : kk < 4) :
    xsProc (mmD N W AccW) (pLeaf N W i j g kk) = true := by
  have hwa := winA_le (W := W) kk (by omega) hi
  have hwb := winB_le (W := W) kk (by omega) hj
  have hwa1 : (i * N + kk) * W + W - 1 + 1 ≤ (N * N + 3) * W := by omega
  have hwb1 : (kk * N + j) * W + W - 1 + 1 ≤ (N * N + 3 * N) * W := by omega
  simp (disch := first | omega | simp) [if_pos, xsProc, xsLhs, xsWidth, xsWidthList, binW, scmpOp, pLeaf, planeE, abitE,
    prodE, oneP, sl, rowL, zs, c32, condW8, LVec.allKnown_ofBitVec, LVec.ofInt_eq_ofBitVec,
    hwa, hwb, hwa1, hwb1]

theorem xs_lv1 {N W AccW c q : Nat} (hc : c < N * N) (hq : q < 8) :
    ∀ p ∈ lvProcs "t0" "u1" "v1" "t1" W 32 8 16 c q, xsProc (mmD N W AccW) p = true := by
  have h0 := rowFit (2 * W + 2) hc (show q * 4 < 32 by omega) (y := c * 32 + q * 4) rfl
  have h1 := rowFit (2 * W + 2) hc (show q * 4 + 1 < 32 by omega) (y := c * 32 + q * 4 + 1) (by omega)
  have h2 := rowFit (2 * W + 2) hc (show q * 4 + 2 < 32 by omega) (y := c * 32 + q * 4 + 2) (by omega)
  have h3 := rowFit (2 * W + 2) hc (show q * 4 + 3 < 32 by omega) (y := c * 32 + q * 4 + 3) (by omega)
  have hu := rowFit (2 * W + 2) hc (show q < 8 by omega) (y := c * 8 + q) rfl
  intro p hp; simp only [lvProcs, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl <;>
  simp (disch := first | omega | simp) [if_pos, xsProc, xsLhs, xsWidth, xsWidthList, binW, lvU, lvV, lvT0, lvT1, xor3, maj3,
    majS, sl, rowE, rowL, c32, LVec.allKnown_ofBitVec, LVec.ofInt_eq_ofBitVec,
    h0, h1, h2, h3, hu]

theorem xs_lv2 {N W AccW c q : Nat} (hc : c < N * N) (hq : q < 4) :
    ∀ p ∈ lvProcs "t1" "u2" "v2" "t2" W 16 4 8 c q, xsProc (mmD N W AccW) p = true := by
  have h0 := rowFit (2 * W + 2) hc (show q * 4 < 16 by omega) (y := c * 16 + q * 4) rfl
  have h1 := rowFit (2 * W + 2) hc (show q * 4 + 1 < 16 by omega) (y := c * 16 + q * 4 + 1) (by omega)
  have h2 := rowFit (2 * W + 2) hc (show q * 4 + 2 < 16 by omega) (y := c * 16 + q * 4 + 2) (by omega)
  have h3 := rowFit (2 * W + 2) hc (show q * 4 + 3 < 16 by omega) (y := c * 16 + q * 4 + 3) (by omega)
  have hu := rowFit (2 * W + 2) hc (show q < 4 by omega) (y := c * 4 + q) rfl
  intro p hp; simp only [lvProcs, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl <;>
  simp (disch := first | omega | simp) [if_pos, xsProc, xsLhs, xsWidth, xsWidthList, binW, lvU, lvV, lvT0, lvT1, xor3, maj3,
    majS, sl, rowE, rowL, c32, LVec.allKnown_ofBitVec, LVec.ofInt_eq_ofBitVec,
    h0, h1, h2, h3, hu]

theorem xs_lv3 {N W AccW c q : Nat} (hc : c < N * N) (hq : q < 2) :
    ∀ p ∈ lvProcs "t2" "u3" "v3" "t3" W 8 2 4 c q, xsProc (mmD N W AccW) p = true := by
  have h0 := rowFit (2 * W + 2) hc (show q * 4 < 8 by omega) (y := c * 8 + q * 4) rfl
  have h1 := rowFit (2 * W + 2) hc (show q * 4 + 1 < 8 by omega) (y := c * 8 + q * 4 + 1) (by omega)
  have h2 := rowFit (2 * W + 2) hc (show q * 4 + 2 < 8 by omega) (y := c * 8 + q * 4 + 2) (by omega)
  have h3 := rowFit (2 * W + 2) hc (show q * 4 + 3 < 8 by omega) (y := c * 8 + q * 4 + 3) (by omega)
  have hu := rowFit (2 * W + 2) hc (show q < 2 by omega) (y := c * 2 + q) rfl
  intro p hp; simp only [lvProcs, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl <;>
  simp (disch := first | omega | simp) [if_pos, xsProc, xsLhs, xsWidth, xsWidthList, binW, lvU, lvV, lvT0, lvT1, xor3, maj3,
    majS, sl, rowE, rowL, c32, LVec.allKnown_ofBitVec, LVec.ofInt_eq_ofBitVec,
    h0, h1, h2, h3, hu]

theorem xs_lv4 {N W AccW c q : Nat} (hc : c < N * N) (hq : q < 1) :
    ∀ p ∈ lvProcs "t3" "u4" "v4" "t4" W 4 1 2 c q, xsProc (mmD N W AccW) p = true := by
  have h0 := rowFit (2 * W + 2) hc (show q * 4 < 4 by omega) (y := c * 4 + q * 4) rfl
  have h1 := rowFit (2 * W + 2) hc (show q * 4 + 1 < 4 by omega) (y := c * 4 + q * 4 + 1) (by omega)
  have h2 := rowFit (2 * W + 2) hc (show q * 4 + 2 < 4 by omega) (y := c * 4 + q * 4 + 2) (by omega)
  have h3 := rowFit (2 * W + 2) hc (show q * 4 + 3 < 4 by omega) (y := c * 4 + q * 4 + 3) (by omega)
  have hu := rowFit (2 * W + 2) hc (show q < 1 by omega) (y := c * 1 + q) rfl
  simp only [Nat.mul_one] at hu
  intro p hp; simp only [lvProcs, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl <;>
  simp (disch := first | omega | simp) [if_pos, xsProc, xsLhs, xsWidth, xsWidthList, binW, lvU, lvV, lvT0, lvT1, xor3, maj3,
    majS, sl, rowE, rowL, c32, LVec.allKnown_ofBitVec, LVec.ofInt_eq_ofBitVec,
    h0, h1, h2, h3, hu]

theorem xs_tail {N W AccW i j : Nat} (hW : 1 ≤ W) (hi : i < N) (hj : j < N) :
    xsProc (mmD N W AccW) (pSm N W i j) = true ∧ xsProc (mmD N W AccW) (pC N W AccW i j) = true ∧
    xsProc (mmD N W AccW) (pR N W i j) = true := by
  have hc := cell_lt hi hj
  have hS := rowMajor_le (K := 2 * W + 2) hc
  have hS1 : (i * N + j) * (2 * W + 2) + (2 * W + 2) - 1 + 1 ≤ N * N * (2 * W + 2) := by omega
  have hC := rowMajor_le (K := AccW) hc
  have ht0 := rowFit (2 * W + 2) hc (show 0 < 2 by omega) (y := (i * N + j) * 2) (by omega)
  have ht1 := rowFit (2 * W + 2) hc (show 1 < 2 by omega) (y := (i * N + j) * 2 + 1) rfl
  refine ⟨?_, ?_, ?_⟩ <;>
  simp (disch := first | omega | simp) [if_pos, xsProc, xsStmt, xsStmts, xsOpt, xsLhs, xsWidth, xsWidthList, binW, scmpOp, sigWidth,
    pSm, pC, pR, kE, oneQ, smSx, addC, xor3, maj3, majS, sl, rowE, rowL, zs, c32, condW8, condGt4, condLe4,
    LVec.allKnown_ofBitVec, LVec.ofInt_eq_ofBitVec, hS, hS1, hC, ht0, ht1]

theorem xs_top {N W AccW : Nat} :
    xsProc (mmD N W AccW) (pSa N W) = true ∧ xsProc (mmD N W AccW) (pSb N W) = true ∧
    xsProc (mmD N W AccW) (pCtrl N) = true ∧ xsProc (mmD N W AccW) (pShift N W) = true := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  simp (disch := first | omega | (simp only [Nat.add_mul, Nat.mul_add, Nat.mul_assoc]; omega))
    [if_pos, xsProc, xsStmt, xsStmts, xsOpt, xsLhs, xsWidth, xsWidthList, binW, scmpOp, pSa, pSb, pCtrl,
    pShift, nb, amtA, amtB, zs, c32, condSel, condGt4, condLe4, LVec.width,
    LVec.allKnown_ofBitVec, LVec.ofInt_eq_ofBitVec]


/-- **Rule 3 (`XSafe`)**: every slice is in range and every bitwise/ternary op has matching widths. -/
theorem mm_xsafe (N W AccW : Nat) (hW : 1 ≤ W) : XSafe (mmD N W AccW) := by
  refine List.all_eq_true.mpr (mm_procs_mem ?_)
  refine mm_forall xs_top.1 xs_top.2.1 xs_top.2.2.1 xs_top.2.2.2 fun i j hi hj => cell_forall
    (fun g kk _ hk => xs_leaf hW hi hj hk) (fun q hq => xs_lv1 (cell_lt hi hj) hq)
    (fun q hq => xs_lv2 (cell_lt hi hj) hq) (fun q hq => xs_lv3 (cell_lt hi hj) hq)
    (fun q hq => xs_lv4 (cell_lt hi hj) hq) (xs_tail hW hi hj).2.2 (xs_tail hW hi hj).1 (xs_tail hW hi hj).2.1

end Submission
end

/-! ===== Model ===== -/
section
open LeanModels.Sv SvGolf SvGolf.Cycle

namespace Submission
set_option linter.unusedSimpArgs false

/-! # `PhaseModel`, txtask-v2 rules and `solution : Goal lat` (adapted from record f3d94dfa1c6a, Section 5) -/

def lat (N _W _AccW : Nat) : Nat := (N + 3) / 4

theorem MS_inj {ins ins' : MIns} {reg reg' : MRegs} {w w' : MWires}
    (h : MS ins reg w = MS ins' reg' w') : ins = ins' ∧ reg = reg' ∧ w = w' := by
  cases ins; cases ins'; cases reg; cases reg'; cases w; cases w'
  simp only [MS, List.cons.injEq, Prod.mk.injEq, true_and, and_true] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact ⟨rfl, rfl, rfl⟩

def I (N W AccW : Nat) (st : SvState) : Prop :=
  ∃ ins reg w, st = MS ins reg w ∧ WdRegs N W AccW reg ∧ WdWires N W w

theorem mmNext_I (N W AccW : Nat) (ins : MIns) (reg : MRegs) (hw : WdRegs N W AccW reg) :
    I N W AccW (mmNext N W AccW ins reg) :=
  ⟨ins, nextRegs N W AccW ins reg, wSet N W AccW ins (nextRegs N W AccW ins reg), rfl,
    wdRegs_nextRegs N W AccW ins reg hw, wd_wSet N W AccW ins _⟩

def DrainAt (N W AccW : Nat) (A B : BitVec (N * N * W)) (st : SvState) : Prop :=
  ∃ ins reg w t, st = MS ins reg w ∧ WdRegs N W AccW reg ∧ WdWires N W w ∧
    N ≤ t + 4 ∧ (N ≤ 4 → t = 0) ∧
    reg.dn = knownBit false ∧ reg.bz = knownBit false ∧ reg.dr = knownBit true ∧
    (4 < N → reg.c = accC N W AccW A B t) ∧ PairSum N W A B t reg.r0 reg.r1

def RunAt (N W AccW : Nat) (A B : BitVec (N * N * W)) (j : Nat) (st : SvState) : Prop :=
  ∃ ins reg w, st = MS ins reg w ∧ WdRegs N W AccW reg ∧ WdWires N W w ∧
    4 < N ∧ 1 ≤ j ∧ 4 * j < N ∧
    reg.dn = knownBit false ∧ reg.bz = knownBit true ∧ reg.dr = knownBit false ∧
    reg.k = .ofBitVec (BitVec.ofNat 32 (4 * j)) ∧
    reg.ash = .ofBitVec (padA N W A >>> (4 * j * W)) ∧
    reg.bsh = .ofBitVec (padB N W B >>> (4 * j * (N * W))) ∧
    reg.c = accC N W AccW A B (4 * (j - 1)) ∧ PairSum N W A B (4 * (j - 1)) reg.r0 reg.r1

def FinAt (N W AccW : Nat) (A B : BitVec (N * N * W)) (st : SvState) : Prop :=
  ∃ ins reg w, st = MS ins reg w ∧ WdRegs N W AccW reg ∧ WdWires N W w ∧
    reg.dn = knownBit true ∧ reg.c = .ofBitVec (Tasks.Matmul.product N W AccW A B) ∧
    reg.bz = knownBit false ∧ reg.dr = knownBit false

def Stp (N W AccW : Nat) (e prev st : SvState) : Prop :=
  ∃ ins reg w, prev = MS ins reg w ∧ WdRegs N W AccW reg ∧ WdWires N W w ∧
    st = mmNext N W AccW (appIns e ins) reg

theorem ops_appIns {N W AccW : Nat} {e : SvState} {x : Tasks.Matmul.task.Ops (N, W, AccW)}
    (h : HoldAll e (Tasks.Matmul.task.operands (N, W, AccW)) x) (ins : MIns) :
    (appIns e ins).a = .ofBitVec x.1 ∧ (appIns e ins).b = .ofBitVec x.2.1 := by
  simp only [Tasks.Matmul.task, HoldAll] at h; simp [appIns, appIn, h.1, h.2.1]

theorem mm_init (N W AccW : Nat) : I N W AccW (initState2 (mmD N W AccW)) := by
  refine ⟨⟨.xVec 1, .xVec 1, .xVec 1, .xVec (N * N * W), .xVec (N * N * W)⟩,
    ⟨.xVec 1, .xVec (N * N * AccW), .xVec 32, .xVec 1, .xVec 1,
     .xVec ((N * N + 3) * W), .xVec ((N * N + 3 * N) * W),
     .xVec (N * N * (2 * W + 2)), .xVec (N * N * (2 * W + 2))⟩,
    ⟨.xVec ((N * N + 3) * W), .xVec ((N * N + 3 * N) * W),
     .xVec (N * N * 32 * (2 * W + 2)),
     .xVec (N * N * 8 * (2 * W + 2)), .xVec (N * N * 8 * (2 * W + 2)), .xVec (N * N * 8 * (2 * W + 2)),
     .xVec (N * N * 16 * (2 * W + 2)),
     .xVec (N * N * 4 * (2 * W + 2)), .xVec (N * N * 4 * (2 * W + 2)), .xVec (N * N * 4 * (2 * W + 2)),
     .xVec (N * N * 2 * (2 * W + 2)), .xVec (N * N * 2 * (2 * W + 2)), .xVec (N * N * 2 * (2 * W + 2)),
     .xVec (N * N * (2 * W + 2)), .xVec (N * N * (2 * W + 2)), .xVec (N * N * (2 * W + 2))⟩,
    ?_, by simp [WdRegs], by simp [WdWires]⟩
  simp [initState2, mmD, mmDecls, MS]

def model (N W AccW : Nat) (hN : 1 ≤ N) (hN256 : N ≤ 256) (hW : 1 ≤ W) (hW127 : W ≤ 127) :
    Tasks.Matmul.task.PhaseModel (N, W, AccW) ((N + 3) / 4) (mmD N W AccW) where
  Shape := I N W AccW
  Step := Stp N W AccW
  init := mm_init N W AccW
  cycle := by
    rintro σ F e prev k st k' ⟨ins, reg, w, rfl, hwr, hww⟩ hc
    obtain ⟨kk', hnext⟩ := mm_cycle N W AccW σ e ins reg w hww k 212 (Nat.le_refl _)
    exact ⟨ins, reg, w, rfl, hwr, hww, (Prod.mk.inj (cycleStep2_det hc hnext)).1⟩
  shape := by
    rintro e prev st - ⟨ins, reg, w, -, hwr, -, rfl⟩
    exact mmNext_I N W AccW _ reg hwr
  Ready st := ∃ ins reg w, st = MS ins reg w ∧ WdRegs N W AccW reg ∧ WdWires N W w ∧
    reg.dn = knownBit false ∧ reg.bz = knownBit false ∧ reg.dr = knownBit false
  Busy x m st :=
    if m = 0 then DrainAt N W AccW x.1 x.2.1 st
    else ∃ j, j + m = (N + 3) / 4 ∧ RunAt N W AccW x.1 x.2.1 j st
  Fin x st := FinAt N W AccW x.1 x.2.1 st
  ready_done := by
    rintro st ⟨ins, reg, w, rfl, -, -, hdn, -, -⟩
    simp [BitIs, Tasks.Matmul.task, MS, SvState.lookup, hdn]
  busy_done := by
    rintro x m st hb
    by_cases hm : m = 0
    · simp only [hm, ↓reduceIte] at hb
      obtain ⟨ins, reg, w, t, rfl, -, -, -, -, hdn, -, -, -, -⟩ := hb
      simp [BitIs, Tasks.Matmul.task, MS, SvState.lookup, hdn]
    · simp only [hm, ↓reduceIte] at hb
      obtain ⟨j, -, ins, reg, w, rfl, -, -, -, -, -, hdn, -, -, -, -, -, -, -⟩ := hb
      simp [BitIs, Tasks.Matmul.task, MS, SvState.lookup, hdn]
  fin_done := by
    rintro ⟨A, B, ⟨⟩⟩ st ⟨ins, reg, w, rfl, -, -, hdn, hc, -, -⟩
    simp [BitIs, HoldAll, Tasks.Matmul.task, MS, SvState.lookup, hdn, hc]
  reset := by
    rintro e prev st - ⟨ins, reg, w, -, hwr, -, rfl⟩ hr
    have hr' : (appIns e ins).r = knownBit true := BitIs.appIn_eq hr ins.r
    obtain ⟨hdn, hbz, hdr⟩ := next_reset hr' hwr
    exact ⟨appIns e ins, nextRegs N W AccW (appIns e ins) reg, _, rfl,
      wdRegs_nextRegs N W AccW _ reg hwr, wd_wSet N W AccW _ _, hdn, hbz, hdr⟩
  start := by
    rintro e prev st ⟨A, B, ⟨⟩⟩ - ⟨ins, reg, w, -, hwr, -, rfl⟩ - hr hs hx
    have hr' : (appIns e ins).r = knownBit false := BitIs.appIn_eq hr ins.r
    have hs' : (appIns e ins).s = knownBit true := BitIs.appIn_eq hs ins.s
    obtain ⟨ha, hb⟩ := ops_appIns hx ins
    right
    refine ⟨(N + 3) / 4 - 1, by omega, ?_⟩
    by_cases h4 : N ≤ 4
    · have hlat : (N + 3) / 4 - 1 = 0 := by omega
      simp only [hlat, ↓reduceIte]
      obtain ⟨hdn, hbz, hdr, hp⟩ := next_start_le4 h4 hW hW127 A B hr' hs' ha hb hwr
      exact ⟨appIns e ins, nextRegs N W AccW (appIns e ins) reg, _, 0, rfl,
        wdRegs_nextRegs N W AccW _ reg hwr, wd_wSet N W AccW _ _, by omega, fun _ => rfl,
        hdn, hbz, hdr, fun h => absurd h (by omega), hp⟩
    · have hgt4 : 4 < N := by omega
      have hlat : (N + 3) / 4 - 1 ≠ 0 := by omega
      simp only [hlat, ↓reduceIte]
      obtain ⟨hdn, hbz, hdr, hk, hash, hbsh, hc, hp⟩ := next_start_gt4 hgt4 hN256 hW hW127 A B hr' hs' ha hb hwr
      exact ⟨1, by omega, appIns e ins, nextRegs N W AccW (appIns e ins) reg, _, rfl,
        wdRegs_nextRegs N W AccW _ reg hwr, wd_wSet N W AccW _ _, hgt4, by omega, by omega,
        hdn, hbz, hdr, hk, by simpa using hash, by simpa using hbsh, hc, hp⟩
  busy := by
    rintro e prev st ⟨A, B, ⟨⟩⟩ m - ⟨ins, reg, w, rfl, hwr, hww, rfl⟩ hb hr hs -
    have hr' : (appIns e ins).r = knownBit false := BitIs.appIn_eq hr ins.r
    have hs' : (appIns e ins).s = knownBit false := BitIs.appIn_eq hs ins.s
    by_cases hm : m = 0
    · simp only [hm, ↓reduceIte] at hb
      obtain ⟨ins', reg', w', t, heq, -, -, ht, ht0, -, hbz, hdr, hc, hp⟩ := hb
      obtain ⟨-, rfl, -⟩ := MS_inj heq
      obtain ⟨hdn', hbz', hdr', hc'⟩ := next_drain hN256 hW hW127 ht ht0 A B hr' hs' hbz hdr hc hp hwr
      left
      exact ⟨appIns e ins, nextRegs N W AccW (appIns e ins) reg, _, rfl,
        wdRegs_nextRegs N W AccW _ reg hwr, wd_wSet N W AccW _ _, hdn', hc', hbz', hdr'⟩
    · simp only [hm, ↓reduceIte] at hb
      obtain ⟨j, hjm, ins', reg', w', heq, -, -, hgt4, hj1, hjN, hdn, hbz, hdr, hk, hash, hbsh, hc, hp⟩ := hb
      obtain ⟨-, rfl, -⟩ := MS_inj heq
      obtain ⟨hdn', hbz', hdr', hk', hash', hbsh', hc', hp'⟩ :=
        next_busy_gt4 hgt4 hN256 hW hW127 hj1 hjN A B hr' hs' hdn hbz hdr hk hash hbsh hc hp hwr
      right
      refine ⟨m - 1, by omega, ?_⟩
      by_cases hm1 : m - 1 = 0
      · simp only [hm1, ↓reduceIte]
        have hreach : N ≤ 4 * j + 4 := by omega
        simp only [hreach, not_true_eq_false, decide_false, decide_true] at hbz' hdr'
        exact ⟨appIns e ins, nextRegs N W AccW (appIns e ins) reg, _, 4 * j, rfl,
          wdRegs_nextRegs N W AccW _ reg hwr, wd_wSet N W AccW _ _, hreach, fun h => absurd h (by omega),
          hdn', hbz', hdr', fun _ => hc', hp'⟩
      · simp only [hm1, ↓reduceIte]
        have hlt : ¬ (N ≤ 4 * j + 4) := by omega
        simp only [hlt, not_false_eq_true, decide_true, decide_false] at hbz' hdr'
        exact ⟨j + 1, by omega, appIns e ins, nextRegs N W AccW (appIns e ins) reg, _, rfl,
          wdRegs_nextRegs N W AccW _ reg hwr, wd_wSet N W AccW _ _, hgt4, by omega, by omega,
          hdn', hbz', hdr', hk', hash', hbsh', by simpa using hc', by simpa using hp'⟩
  hold_ready := by
    rintro e prev st - ⟨ins, reg, w, rfl, hwr, -, rfl⟩ ⟨ins', reg', w', heq, -, -, hdn, hbz, hdr⟩ hr hs
    obtain ⟨-, rfl, -⟩ := MS_inj heq
    have hr' : (appIns e ins).r = knownBit false := BitIs.appIn_eq hr ins.r
    have hs' : (appIns e ins).s = knownBit false := BitIs.appIn_eq hs ins.s
    obtain ⟨hdn', -, hbz', hdr'⟩ := next_idle (W := W) (AccW := AccW) hN256 hr' hs' hbz hdr
    exact ⟨appIns e ins, nextRegs N W AccW (appIns e ins) reg, _, rfl,
      wdRegs_nextRegs N W AccW _ reg hwr, wd_wSet N W AccW _ _, hdn'.trans hdn, hbz', hdr'⟩
  hold_fin := by
    rintro e prev st ⟨A, B, ⟨⟩⟩ - ⟨ins, reg, w, rfl, hwr, -, rfl⟩ ⟨ins', reg', w', heq, -, -, hdn, hc, hbz, hdr⟩ hr hs
    obtain ⟨-, rfl, -⟩ := MS_inj heq
    have hr' : (appIns e ins).r = knownBit false := BitIs.appIn_eq hr ins.r
    have hs' : (appIns e ins).s = knownBit false := BitIs.appIn_eq hs ins.s
    obtain ⟨hdn', hc', hbz', hdr'⟩ := next_idle (W := W) (AccW := AccW) hN256 hr' hs' hbz hdr
    exact ⟨appIns e ins, nextRegs N W AccW (appIns e ins) reg, _, rfl,
      wdRegs_nextRegs N W AccW _ reg hwr, wd_wSet N W AccW _ _, hdn'.trans hdn, hc'.trans hc, hbz', hdr'⟩

theorem mm_interface (N W AccW : Nat) : Tasks.Matmul.task.Interface (N, W, AccW) (mmD N W AccW) :=
  ⟨rfl, rfl, by
    show (["clk", "rst", "start", "A", "B", "done", "C", "k", "busy", "drain",
      "a_sh", "sa", "b_sh", "sb", "t0", "u1", "v1", "t2", "t1", "u2", "v2", "t3", "u3", "v3", "t4",
      "u4", "v4", "r0", "r1", "sm"] : List String).Nodup
    decide⟩

theorem mm_powerUp (N W AccW : Nat) (st : SvState) (h : PowerUp (mmD N W AccW) st) : I N W AccW st := by
  obtain ⟨ck, r1, rfl, -, -, h1⟩ := powerUp_cons.mp h
  obtain ⟨r, r2, rfl, -, -, h2⟩ := powerUp_cons.mp h1
  obtain ⟨s, r3, rfl, -, -, h3⟩ := powerUp_cons.mp h2
  obtain ⟨a, r4, rfl, -, -, h4⟩ := powerUp_cons.mp h3
  obtain ⟨b, r5, rfl, -, -, h5⟩ := powerUp_cons.mp h4
  obtain ⟨dn, r6, rfl, w6, -, h6⟩ := powerUp_cons.mp h5
  obtain ⟨c, r7, rfl, w7, -, h7⟩ := powerUp_cons.mp h6
  obtain ⟨k, r8, rfl, w8, -, h8⟩ := powerUp_cons.mp h7
  obtain ⟨bz, r9, rfl, w9, -, h9⟩ := powerUp_cons.mp h8
  obtain ⟨dr, r10, rfl, w10, -, h10⟩ := powerUp_cons.mp h9
  obtain ⟨ash, r11, rfl, w11, -, h11⟩ := powerUp_cons.mp h10
  obtain ⟨sa, r12, rfl, w12, -, h12⟩ := powerUp_cons.mp h11
  obtain ⟨bsh, r13, rfl, w13, -, h13⟩ := powerUp_cons.mp h12
  obtain ⟨sb, r14, rfl, w14, -, h14⟩ := powerUp_cons.mp h13
  obtain ⟨t0, r15, rfl, w15, -, h15⟩ := powerUp_cons.mp h14
  obtain ⟨u1, r16, rfl, w16, -, h16⟩ := powerUp_cons.mp h15
  obtain ⟨v1, r17, rfl, w17, -, h17⟩ := powerUp_cons.mp h16
  obtain ⟨t2, r18, rfl, w18, -, h18⟩ := powerUp_cons.mp h17
  obtain ⟨t1, r19, rfl, w19, -, h19⟩ := powerUp_cons.mp h18
  obtain ⟨u2, r20, rfl, w20, -, h20⟩ := powerUp_cons.mp h19
  obtain ⟨v2, r21, rfl, w21, -, h21⟩ := powerUp_cons.mp h20
  obtain ⟨t3, r22, rfl, w22, -, h22⟩ := powerUp_cons.mp h21
  obtain ⟨u3, r23, rfl, w23, -, h23⟩ := powerUp_cons.mp h22
  obtain ⟨v3, r24, rfl, w24, -, h24⟩ := powerUp_cons.mp h23
  obtain ⟨t4, r25, rfl, w25, -, h25⟩ := powerUp_cons.mp h24
  obtain ⟨u4, r26, rfl, w26, -, h26⟩ := powerUp_cons.mp h25
  obtain ⟨v4, r27, rfl, w27, -, h27⟩ := powerUp_cons.mp h26
  obtain ⟨r0, r28, rfl, w28, -, h28⟩ := powerUp_cons.mp h27
  obtain ⟨r1', r29, rfl, w29, -, h29⟩ := powerUp_cons.mp h28
  obtain ⟨sm, r30, rfl, w30, -, h30⟩ := powerUp_cons.mp h29
  obtain rfl := powerUp_nil.mp h30
  exact ⟨⟨ck, r, s, a, b⟩, ⟨dn, c, k, bz, dr, ash, bsh, r0, r1'⟩,
    ⟨sa, sb, t0, u1, v1, t2, t1, u2, v2, t3, u3, v3, t4, u4, v4, sm⟩, rfl,
    ⟨w6, w7, w8, w9, w10, w11, w13, w28, w29⟩,
    ⟨w12, w14, w15, w16, w17, w18, w19, w20, w21, w22, w23, w24, w25, w26, w27, w30⟩⟩

theorem mm_terminatesPU (N W AccW : Nat) : TerminatesPU (mmD N W AccW) := by
  refine TerminatesPU.of_invariant (I N W AccW) (mm_powerUp N W AccW) (fun σ => ⟨212, ?_⟩) (mm_noq N W AccW)
  rintro e _ kk ⟨ins, reg, w, rfl, hwr, hww⟩
  obtain ⟨kk', hcyc⟩ := mm_cycle N W AccW σ e ins reg w hww kk 212 (Nat.le_refl _)
  exact ⟨_, _, hcyc, mmNext_I N W AccW _ reg hwr⟩

/-- **The pipelined G4 4:2-CSA bit-plane matmul satisfies `Goal lat` (`lat = (N + 3) / 4`, `1` at `(4, 8, 32)`).** -/
theorem solution : Goal lat := by
  refine ⟨fun p hp => ?_, rfl⟩
  obtain ⟨N, W, AccW⟩ := p
  obtain ⟨hN, hN256, hW, hW127, hA, hA64⟩ :
    1 ≤ N ∧ N ≤ 256 ∧ 1 ≤ W ∧ W ≤ 127 ∧ 1 ≤ AccW ∧ AccW ≤ 64 := hp
  show Tasks.Matmul.task.SatisfiedAtV2 (N, W, AccW) (lat N W AccW) (design.sem N W AccW)
  rw [mm_sem_eq N W AccW hN hW hA hN256 hW127 hA64]
  exact Tasks.Matmul.task.satisfiedAtV2_of_phases
    (mm_interface N W AccW)
    (mm_disciplined N W AccW)
    (mm_terminatesPU N W AccW)
    (by show 1 ≤ (N + 3) / 4; omega)
    (model N W AccW hN hN256 hW hW127)
    (mm_powerUp N W AccW)
    (mm_moore N W AccW)
    (mm_xsafe N W AccW hW)

end Submission
end
