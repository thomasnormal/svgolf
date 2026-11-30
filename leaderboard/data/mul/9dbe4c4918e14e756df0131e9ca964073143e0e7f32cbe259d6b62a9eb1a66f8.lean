import Submission.Design
import SvGolf.Comb
import LeanModels.Sv.CombEqTactic
import LeanModels.Sv.CombLib

/-!
# Parametric proof for `play/mul/n1`

Builds on the 4:2 binary-heap carry-save multiplier (`H = (N + 1) / 2` two-row leaves) and proves
the hybrid final adder (lower `L = N - N / 16` late-carry ripple + `Q = (2 * N - L - 1) / 6`
6-bit mux-CLA bypass blocks + upper `T = 2 * N - L - 6 * Q` late-carry ripple tail) for every
`1 ≤ N < 2 ^ 20`.
-/

namespace MulClaArith
open LeanModels.Sv.CombLib

theorem bfVal_false {f : Nat → Bool} {n : Nat} (h : ∀ j < n, f j = false) : bfVal f n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [bfVal]
    rw [ih (fun j hj => h j (by omega)), h n (by omega)]
    simp

theorem csa_row (n : Nat) (x y z s cy sh : Nat → Bool)
    (hs : ∀ c < n + 1, s c = (x c ^^ y c ^^ z c))
    (hcy : ∀ c < n + 1, cy c = ((x c && y c) || (z c && (x c ^^ y c))))
    (hsh0 : sh 0 = false) (hsh : ∀ c, c + 1 < n + 1 → sh (c + 1) = cy c) :
    bfVal s (n + 1) + bfVal sh (n + 1) + 2 ^ (n + 1) * (cy n).toNat =
      bfVal x (n + 1) + bfVal y (n + 1) + bfVal z (n + 1) := by
  have key : ∀ m, m ≤ n + 1 →
      bfVal s m + 2 * bfVal cy m = bfVal x m + bfVal y m + bfVal z m := by
    intro m
    induction m with
    | zero => intro _; simp [bfVal]
    | succ m ih =>
      intro hm
      have ih := ih (by omega)
      have hfa := fullAdder_arith (x m) (y m) (z m)
      rw [← hs m (by omega), ← hcy m (by omega)] at hfa
      simp only [bfVal]
      have : 2 ^ m * ((s m).toNat + 2 * (cy m).toNat) =
          2 ^ m * ((x m).toNat + (y m).toNat + (z m).toNat) := by rw [hfa]
      generalize (s m).toNat = S0 at *
      generalize (cy m).toNat = C0 at *
      generalize (x m).toNat = X0 at *
      generalize (y m).toNat = Y0 at *
      generalize (z m).toNat = Z0 at *
      generalize 2 ^ m = P at *
      grind
  have hsh' : bfVal sh (n + 1) = 2 * bfVal cy n := by
    rw [bfVal_shift, hsh0]
    have : bfVal (fun j => sh (j + 1)) n = bfVal cy n :=
      bfVal_congr (fun j hj => hsh j (by omega))
    rw [this]; simp
  have hk := key (n + 1) (Nat.le_refl _)
  rw [hsh']
  simp only [bfVal, Nat.pow_succ] at hk ⊢
  generalize 2 ^ n = P at *
  generalize (cy n).toNat = C0 at *
  grind

theorem node_sum (n : Nat) (SL CL SR CR S C X Y : Nat → Bool)
    (hX : ∀ c < n + 1, X c = (SL c ^^ CL c ^^ SR c))
    (hY0 : Y 0 = false)
    (hY : ∀ c, c + 1 < n + 1 → Y (c + 1) = ((SL c && CL c) || (SR c && (SL c ^^ CL c))))
    (hS : ∀ c < n + 1, S c = (X c ^^ Y c ^^ CR c))
    (hC0 : C 0 = false)
    (hC : ∀ c, c + 1 < n + 1 → C (c + 1) = ((X c && Y c) || (CR c && (X c ^^ Y c)))) :
    ∃ q, bfVal S (n + 1) + bfVal C (n + 1) + 2 ^ (n + 1) * q =
      (bfVal SL (n + 1) + bfVal CL (n + 1)) + (bfVal SR (n + 1) + bfVal CR (n + 1)) := by
  have h1 := csa_row n SL CL SR X (fun c => (SL c && CL c) || (SR c && (SL c ^^ CL c))) Y
    hX (fun _ _ => rfl) hY0 hY
  have h2 := csa_row n X Y CR S (fun c => (X c && Y c) || (CR c && (X c ^^ Y c))) C
    hS (fun _ _ => rfl) hC0 hC
  refine ⟨(((SL n && CL n) || (SR n && (SL n ^^ CL n))).toNat) +
    ((X n && Y n) || (CR n && (X n ^^ Y n))).toNat, ?_⟩
  simp only [Nat.mul_add] at h1 h2 ⊢
  generalize 2 ^ (n + 1) = P at *
  omega

theorem lane_val {N : Nat} (hN : 1 ≤ N) (a : BitVec N) (ae : Nat → Bool)
    (h1 : ∀ k, k < 2 * N - 1 → ae k = false)
    (h2 : ∀ k, k < N → ae (2 * N - 1 + k) = a.getLsbD k)
    (h3 : ∀ k, k < N → ae (3 * N - 1 + k) = false)
    (r : Nat) (hr : r ≤ N) :
    bfVal (fun c => ae (c + (2 * N - 1 - r))) (2 * N) = a.toNat * 2 ^ r := by
  have hs1 := bfVal_split (fun c => ae (c + (2 * N - 1 - r))) r (2 * N - r)
  rw [show r + (2 * N - r) = 2 * N by omega] at hs1
  rw [hs1]
  have hlow : bfVal (fun c => ae (c + (2 * N - 1 - r))) r = 0 :=
    bfVal_false (fun j hj => h1 _ (by omega))
  rw [hlow]
  have hs2 := bfVal_split (fun j => ae (r + j + (2 * N - 1 - r))) N (N - r)
  rw [show N + (N - r) = 2 * N - r by omega] at hs2
  rw [hs2]
  have hmid : bfVal (fun j => ae (r + j + (2 * N - 1 - r))) N = a.toNat := by
    rw [← bfVal_bv a]
    exact bfVal_congr (fun j hj => by
      have : r + j + (2 * N - 1 - r) = 2 * N - 1 + j := by omega
      rw [this]; exact h2 j hj)
  have hhigh : bfVal (fun j => (fun j => ae (r + j + (2 * N - 1 - r))) (N + j)) (N - r) = 0 :=
    bfVal_false (fun j hj => by
      show ae (r + (N + j) + (2 * N - 1 - r)) = false
      have : r + (N + j) + (2 * N - 1 - r) = 3 * N - 1 + j := by omega
      rw [this]; exact h3 j (by omega))
  rw [hmid, hhigh]
  simp only [Nat.zero_add, Nat.mul_zero, Nat.add_zero]
  rw [Nat.mul_comm]

theorem lane_gated {N : Nat} (hN : 1 ≤ N) (a : BitVec N) (ae : Nat → Bool)
    (h1 : ∀ k, k < 2 * N - 1 → ae k = false)
    (h2 : ∀ k, k < N → ae (2 * N - 1 + k) = a.getLsbD k)
    (h3 : ∀ k, k < N → ae (3 * N - 1 + k) = false)
    (r : Nat) (g : Bool) (hg : g = true → r ≤ N) :
    bfVal (fun c => ae (c + (2 * N - 1 - r)) && g) (2 * N) = g.toNat * (a.toNat * 2 ^ r) := by
  rw [bfVal_and]
  cases g with
  | false => simp
  | true => simp only [Bool.toNat_true]; rw [lane_val hN a ae h1 h2 h3 r (hg rfl)]

def csum (V : Nat → Nat) : Nat → Nat → Nat
  | _, 0 => 0
  | s, n + 1 => csum V s n + V (s + n)

theorem csum_front (V : Nat → Nat) (n : Nat) : ∀ s, csum V s (n + 1) = V s + csum V (s + 1) n := by
  induction n with
  | zero => intro s; simp [csum]
  | succ n ih =>
    intro s
    have e : s + 1 + n = s + (n + 1) := by omega
    have e2 : csum V (s + 1) (n + 1) = csum V (s + 1) n + V (s + 1 + n) := rfl
    rw [csum, ih s, e2, e]
    omega

theorem csum_leaves2 (H : Nat) (a : Nat) (g : Nat → Bool) (V : Nat → Nat)
    (hV : ∀ j, j < H → V (H - 1 + j) =
      (g (2 * j)).toNat * (a * 2 ^ (2 * j)) + (g (2 * j + 1)).toNat * (a * 2 ^ (2 * j + 1))) :
    ∀ n, n ≤ H → csum V (H - 1) n = a * bfVal g (2 * n) := by
  intro n
  induction n with
  | zero => intro _; simp [csum, bfVal]
  | succ n ih =>
    intro hn
    have ih := ih (by omega)
    rw [csum, ih, hV n (by omega), show 2 * (n + 1) = 2 * n + 1 + 1 by omega]
    simp only [bfVal, Nat.pow_succ]
    generalize 2 ^ (2 * n) = P
    generalize (g (2 * n)).toNat = B0
    generalize (g (2 * n + 1)).toNat = B1
    generalize bfVal g (2 * n) = F
    grind

theorem heap_mul0 {N H : Nat} (hN : 1 ≤ N) (hH1 : N ≤ 2 * H) (hH2 : 2 * H ≤ N + 1)
    (a b : BitVec N) (p : BitVec (2 * N))
    (ae bb : Nat → Bool) (S C X Y : Nat → Nat → Bool) (R : Nat → Bool)
    (hae1 : ∀ k, k < 2 * N - 1 → ae k = false)
    (hae2 : ∀ k, k < N → ae (2 * N - 1 + k) = a.getLsbD k)
    (hae3 : ∀ k, k < N → ae (3 * N - 1 + k) = false)
    (hbb1 : ∀ k, k < N → bb k = b.getLsbD k)
    (hbb2 : ∀ k, N ≤ k → k < 2 * H → bb k = false)
    (hleafS : ∀ j, j < H → ∀ c, c < 2 * N →
      S (H - 1 + j) c = (ae (c + (2 * N - 1 - 2 * j)) && bb (2 * j)))
    (hleafC : ∀ j, j < H → ∀ c, c < 2 * N →
      C (H - 1 + j) c = (ae (c + (2 * N - 1 - (2 * j + 1))) && bb (2 * j + 1)))
    (hY0 : ∀ k, k < H - 1 → Y k 0 = false)
    (hC0 : ∀ k, k < H - 1 → C k 0 = false)
    (hX : ∀ k, k < H - 1 → ∀ c, c < 2 * N →
      X k c = (S (2 * k + 1) c ^^ C (2 * k + 1) c ^^ S (2 * k + 2) c))
    (hS : ∀ k, k < H - 1 → ∀ c, c < 2 * N → S k c = (X k c ^^ Y k c ^^ C (2 * k + 2) c))
    (hY : ∀ k, k < H - 1 → ∀ c, c < 2 * N - 1 →
      Y k (c + 1) = ((S (2 * k + 1) c && C (2 * k + 1) c) ||
        (S (2 * k + 2) c && (S (2 * k + 1) c ^^ C (2 * k + 1) c))))
    (hC : ∀ k, k < H - 1 → ∀ c, c < 2 * N - 1 →
      C k (c + 1) = ((X k c && Y k c) || (C (2 * k + 2) c && (X k c ^^ Y k c))))
    (hR0 : R 0 = false)
    (hp : ∀ c, c < 2 * N → p.getLsbD c = (S 0 c ^^ C 0 c ^^ R c))
    (hR : ∀ c, c < 2 * N → R (c + 1) =
      ((S 0 c && C 0 c) || (R c && (S 0 c ^^ C 0 c)))) :
    p = BitVec.ofNat (2 * N) (a.toNat * b.toNat) := by
  obtain ⟨n, hn⟩ : ∃ n, 2 * N = n + 1 := ⟨2 * N - 1, by omega⟩
  let V : Nat → Nat := fun m => bfVal (S m) (2 * N) + bfVal (C m) (2 * N)
  have hleaf : ∀ j, j < H → V (H - 1 + j) =
      (bb (2 * j)).toNat * (a.toNat * 2 ^ (2 * j)) +
        (bb (2 * j + 1)).toNat * (a.toNat * 2 ^ (2 * j + 1)) := by
    intro j hj
    have e1 : bfVal (S (H - 1 + j)) (2 * N) =
        bfVal (fun c => ae (c + (2 * N - 1 - 2 * j)) && bb (2 * j)) (2 * N) :=
      bfVal_congr (fun c hc => hleafS j hj c hc)
    have e2 : bfVal (C (H - 1 + j)) (2 * N) =
        bfVal (fun c => ae (c + (2 * N - 1 - (2 * j + 1))) && bb (2 * j + 1)) (2 * N) :=
      bfVal_congr (fun c hc => hleafC j hj c hc)
    show bfVal (S (H - 1 + j)) (2 * N) + bfVal (C (H - 1 + j)) (2 * N) = _
    rw [e1, e2, lane_gated hN a ae hae1 hae2 hae3 (2 * j) (bb (2 * j)) (fun hg => by
        by_cases h : N ≤ 2 * j
        · rw [hbb2 (2 * j) h (by omega)] at hg; exact absurd hg (by simp)
        · omega),
      lane_gated hN a ae hae1 hae2 hae3 (2 * j + 1) (bb (2 * j + 1)) (fun hg => by
        by_cases h : N ≤ 2 * j + 1
        · rw [hbb2 (2 * j + 1) h (by omega)] at hg; exact absurd hg (by simp)
        · omega)]
  have hbv : bfVal bb (2 * H) = b.toNat := by
    have hs := bfVal_split bb N (2 * H - N)
    rw [show N + (2 * H - N) = 2 * H by omega] at hs
    rw [hs]
    have h1 : bfVal bb N = b.toNat := by
      rw [← bfVal_bv b]; exact bfVal_congr (fun j hj => hbb1 j hj)
    have h2 : bfVal (fun j => bb (N + j)) (2 * H - N) = 0 :=
      bfVal_false (fun j hj => hbb2 (N + j) (by omega) (by omega))
    rw [h1, h2]; simp
  have hleaves : csum V (H - 1) H = a.toNat * b.toNat := by
    rw [csum_leaves2 H a.toNat bb V hleaf H (Nat.le_refl H), hbv]
  have hnode : ∀ k, k < H - 1 → ∃ q, V k + 2 ^ (2 * N) * q = V (2 * k + 1) + V (2 * k + 2) := by
    intro k hk
    obtain ⟨q, hq⟩ := node_sum n (S (2 * k + 1)) (C (2 * k + 1)) (S (2 * k + 2)) (C (2 * k + 2))
      (S k) (C k) (X k) (Y k)
      (fun c hc => hX k hk c (by omega)) (hY0 k hk)
      (fun c hc => hY k hk c (by omega))
      (fun c hc => hS k hk c (by omega))
      (hC0 k hk)
      (fun c hc => hC k hk c (by omega))
    rw [← hn] at hq
    exact ⟨q, by simp only [V]; omega⟩
  have hcut : ∀ t, t < H - 1 → ∃ q, csum V t (t + 1) + 2 ^ (2 * N) * q = csum V (t + 1) (t + 2) := by
    intro t ht
    obtain ⟨q, hq⟩ := hnode t ht
    refine ⟨q, ?_⟩
    have f1 : csum V t (t + 1) = V t + csum V (t + 1) t := csum_front V t t
    have f2 : csum V (t + 1) (t + 2) = csum V (t + 1) t + V (t + 1 + t) + V (t + 1 + (t + 1)) := rfl
    rw [f1, f2, show t + 1 + t = 2 * t + 1 by omega, show t + 1 + (t + 1) = 2 * t + 2 by omega]
    omega
  have hdown : ∀ d, d ≤ H - 1 → csum V (H - 1 - d) (H - 1 - d + 1) % 2 ^ (2 * N) =
      (a.toNat * b.toNat) % 2 ^ (2 * N) := by
    intro d
    induction d with
    | zero =>
      intro _
      rw [show H - 1 - 0 + 1 = H by omega, Nat.sub_zero, hleaves]
    | succ d ih =>
      intro hd
      have ih := ih (by omega)
      obtain ⟨q, hq⟩ := hcut (H - 1 - (d + 1)) (by omega)
      rw [show H - 1 - (d + 1) + 1 = H - 1 - d by omega,
        show H - 1 - (d + 1) + 2 = H - 1 - d + 1 by omega] at hq
      rw [← ih, ← hq, Nat.add_mul_mod_self_left, show H - 1 - (d + 1) + 1 = H - 1 - d by omega]
  have hroot := hdown (H - 1) (Nat.le_refl _)
  rw [Nat.sub_self, show (0 : Nat) + 1 = 1 from rfl] at hroot
  have hV0 : csum V 0 1 = V 0 := by simp [csum]
  rw [hV0] at hroot
  have hrip := ripple_row (2 * N) (S 0) (C 0) (fun c => S 0 c ^^ C 0 c) p.getLsbD R
    (fun _ _ => rfl) (fun c hc => hp c hc) (fun c hc => hR c hc)
  rw [hR0, bfVal_bv] at hrip
  simp only [Bool.toNat_false, Nat.add_zero] at hrip
  have hlt : p.toNat < 2 ^ (2 * N) := p.isLt
  have hpv : p.toNat = V 0 % 2 ^ (2 * N) := by
    have := sum_split hlt (t := V 0) (q := (R (2 * N)).toNat) (by simp only [V]; omega)
    exact this.1
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, hpv, hroot]

/-! ### Hybrid mux-CLA final adder equivalence to ripple carry -/

def mrip (s0 c0 : Nat → Bool) (b : Nat) (x0 : Bool) : Nat → Bool
  | 0 => x0
  | t + 1 => if (s0 (b + t) ^^ c0 (b + t)) = true then mrip s0 c0 b x0 t else s0 (b + t)

def mprop (s0 c0 : Nat → Bool) (b : Nat) : Nat → Bool
  | 0 => true
  | t + 1 => mprop s0 c0 b t && (s0 (b + t) ^^ c0 (b + t))

theorem mrip_chain (s0 c0 d : Nat → Bool) (b o K : Nat) (x0 : Bool) (h0 : d o = x0)
    (hs : ∀ t < K, d (o + t + 1) = (if (s0 (b + t) ^^ c0 (b + t)) = true then d (o + t) else s0 (b + t))) :
    ∀ t ≤ K, d (o + t) = mrip s0 c0 b x0 t := by
  intro t
  induction t with
  | zero => intro _; simpa [mrip] using h0
  | succ t ih =>
    intro ht
    show d (o + t + 1) = _
    rw [hs t (by omega), ih (by omega)]
    rfl

theorem mrip_add (s0 c0 : Nat → Bool) (b : Nat) :
    ∀ t, mrip s0 c0 0 false (b + t) = mrip s0 c0 b (mrip s0 c0 0 false b) t := by
  intro t
  induction t with
  | zero => rfl
  | succ t ih =>
    show mrip s0 c0 0 false (b + t + 1) = _
    simp only [mrip, Nat.zero_add, ih]

theorem mrip_mux (s0 c0 : Nat → Bool) (b : Nat) (x0 : Bool) :
    ∀ t, mrip s0 c0 b x0 t = (if mprop s0 c0 b t = true then x0 else mrip s0 c0 b false t) := by
  intro t
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [mrip, mprop, ih]
    by_cases h1 : (s0 (b + t) ^^ c0 (b + t)) = true <;>
      by_cases h2 : mprop s0 c0 b t = true <;>
      simp [h1, h2]

theorem mprop6_eq (s0 c0 : Nat → Bool) (b : Nat) :
    ((((s0 (b + 0) ^^ c0 (b + 0)) && (s0 (b + 1) ^^ c0 (b + 1))) &&
      ((s0 (b + 2) ^^ c0 (b + 2)) && (s0 (b + 3) ^^ c0 (b + 3)))) &&
     ((s0 (b + 4) ^^ c0 (b + 4)) && (s0 (b + 5) ^^ c0 (b + 5)))) = mprop s0 c0 b 6 := by
  simp only [mprop, Bool.true_and, Bool.and_assoc]

theorem heap_mul_cla {N H L Q T : Nat}
    (hN : 1 ≤ N) (hH1 : N ≤ 2 * H) (hH2 : 2 * H ≤ N + 1)
    (hPart : L + 6 * Q + T = 2 * N)
    (a b : BitVec N) (p : BitVec (2 * N))
    (ae bb : Nat → Bool) (S C X Y : Nat → Nat → Bool)
    (fp R bp cb ct : Nat → Bool) (bg cm : Nat → Nat → Bool)
    (hae1 : ∀ k, k < 2 * N - 1 → ae k = false)
    (hae2 : ∀ k, k < N → ae (2 * N - 1 + k) = a.getLsbD k)
    (hae3 : ∀ k, k < N → ae (3 * N - 1 + k) = false)
    (hbb1 : ∀ k, k < N → bb k = b.getLsbD k)
    (hbb2 : ∀ k, N ≤ k → k < 2 * H → bb k = false)
    (hleafS : ∀ j, j < H → ∀ c, c < 2 * N →
      S (H - 1 + j) c = (bb (2 * j) && ae (c + (2 * N - 1 - 2 * j))))
    (hleafC : ∀ j, j < H → ∀ c, c < 2 * N →
      C (H - 1 + j) c = (ae (c + (2 * N - 1 - (2 * j + 1))) && bb (2 * j + 1)))
    (hY0 : ∀ k, k < H - 1 → Y k 0 = false)
    (hC0 : ∀ k, k < H - 1 → C k 0 = false)
    (hX : ∀ k, k < H - 1 → ∀ c, c < 2 * N →
      X k c = ((S (2 * k + 2) c ^^ C (2 * k + 1) c) ^^ S (2 * k + 1) c))
    (hS : ∀ k, k < H - 1 → ∀ c, c < 2 * N → S k c = ((X k c ^^ C (2 * k + 2) c) ^^ Y k c))
    (hY : ∀ k, k < H - 1 → ∀ c, c < 2 * N - 1 →
      Y k (c + 1) = (if (S (2 * k + 2) c ^^ C (2 * k + 1) c) = true then S (2 * k + 1) c else C (2 * k + 1) c))
    (hC : ∀ k, k < H - 1 → ∀ c, c < 2 * N - 1 →
      C k (c + 1) = (if (Y k c ^^ C (2 * k + 2) c) = true then X k c else C (2 * k + 2) c))
    (hfp : ∀ c, c < 2 * N → fp c = (S 0 c ^^ C 0 c))
    (hR0 : R 0 = false)
    (hRlo : ∀ c, c < L → R (c + 1) = (if (C 0 c ^^ S 0 c) = true then R c else S 0 c))
    (hplo : ∀ c, c < L → p.getLsbD c = (S 0 c ^^ (C 0 c ^^ R c)))
    (hcb0 : cb 0 = R L)
    (hbg0 : ∀ j, j < Q → bg j 0 = false)
    (hbgs : ∀ j, j < Q → ∀ t, t < 6 →
      bg j (t + 1) = (if fp (L + 6 * j + t) = true then bg j t else S 0 (L + 6 * j + t)))
    (hbp : ∀ j, j < Q →
      bp j = ((((fp (L + 6 * j + 0) && fp (L + 6 * j + 1)) &&
                (fp (L + 6 * j + 2) && fp (L + 6 * j + 3))) &&
               (fp (L + 6 * j + 4) && fp (L + 6 * j + 5)))))
    (hcbs : ∀ j, j < Q → cb (j + 1) = (if bp j = true then cb j else bg j 6))
    (hcm0 : ∀ j, j < Q → cm j 0 = cb j)
    (hcms : ∀ j, j < Q → ∀ t, t < 5 →
      cm j (t + 1) = (if fp (L + 6 * j + t) = true then cm j t else S 0 (L + 6 * j + t)))
    (hpm : ∀ j, j < Q → ∀ t, t < 6 →
      p.getLsbD (L + 6 * j + t) = (S 0 (L + 6 * j + t) ^^ (C 0 (L + 6 * j + t) ^^ cm j t)))
    (hct0 : ct 0 = cb Q)
    (hcts : ∀ t, t < T → ct (t + 1) = (if (C 0 (L + 6 * Q + t) ^^ S 0 (L + 6 * Q + t)) = true then ct t else S 0 (L + 6 * Q + t)))
    (hphi : ∀ t, t < T → p.getLsbD (L + 6 * Q + t) = (S 0 (L + 6 * Q + t) ^^ (C 0 (L + 6 * Q + t) ^^ ct t))) :
    p = BitVec.ofNat (2 * N) (a.toNat * b.toNat) := by
  have hR_eq : ∀ c ≤ L, R c = mrip (S 0) (C 0) 0 false c := fun c hc => by
    have := mrip_chain (S 0) (C 0) R 0 0 L false hR0 (fun t ht => by
      simp only [Nat.zero_add]
      rw [hRlo t ht, Bool.xor_comm (C 0 t) (S 0 t)]) c hc
    simpa using this
  have hbg_eq : ∀ j < Q, ∀ t ≤ 6, bg j t = mrip (S 0) (C 0) (L + 6 * j) false t := fun j hj t ht => by
    have := mrip_chain (S 0) (C 0) (bg j) (L + 6 * j) 0 6 false (hbg0 j hj) (fun u hu => by
      simp only [Nat.zero_add]
      rw [hbgs j hj u hu, hfp (L + 6 * j + u) (by omega)]) t ht
    simpa using this
  have hbp_eq : ∀ j < Q, bp j = mprop (S 0) (C 0) (L + 6 * j) 6 := fun j hj => by
    rw [hbp j hj, hfp _ (by omega), hfp _ (by omega), hfp _ (by omega),
      hfp _ (by omega), hfp _ (by omega), hfp _ (by omega), mprop6_eq]
  have hcb_eq : ∀ j ≤ Q, cb j = mrip (S 0) (C 0) 0 false (L + 6 * j) := by
    intro j
    induction j with
    | zero =>
      intro _; rw [hcb0, hR_eq L (Nat.le_refl _)]; simp
    | succ j ih =>
      intro hj
      rw [hcbs j (by omega), hbp_eq j (by omega), hbg_eq j (by omega) 6 (Nat.le_refl _),
        ih (by omega), ← mrip_mux, ← mrip_add]
      congr 1
  have hcm_eq : ∀ j < Q, ∀ t ≤ 5, cm j t = mrip (S 0) (C 0) 0 false (L + 6 * j + t) := by
    intro j hj t ht
    have h1 := mrip_chain (S 0) (C 0) (cm j) (L + 6 * j) 0 5 (cb j) (hcm0 j hj) (fun u hu => by
      simp only [Nat.zero_add]
      rw [hcms j hj u hu, hfp (L + 6 * j + u) (by omega)]) t ht
    simpa [hcb_eq j (by omega), ← mrip_add] using h1
  have hct_eq : ∀ t ≤ T, ct t = mrip (S 0) (C 0) 0 false (L + 6 * Q + t) := by
    intro t ht
    have h1 := mrip_chain (S 0) (C 0) ct (L + 6 * Q) 0 T (cb Q) hct0 (fun u hu => by
      simp only [Nat.zero_add]
      rw [hcts u hu, Bool.xor_comm (C 0 _) (S 0 _)]) t ht
    simpa [hcb_eq Q (Nat.le_refl _), ← mrip_add] using h1
  refine heap_mul0 hN hH1 hH2 a b p ae bb S C X Y (mrip (S 0) (C 0) 0 false)
    hae1 hae2 hae3 hbb1 hbb2 ?_ hleafC hY0 hC0 ?_ ?_ ?_ ?_ rfl ?_ ?_
  · intro j hj c hc
    rw [hleafS j hj c hc]; exact Bool.and_comm _ _
  · intro k hk c hc
    rw [hX k hk c hc]
    generalize S (2 * k + 1) c = s1; generalize C (2 * k + 1) c = c1; generalize S (2 * k + 2) c = s2
    cases s1 <;> cases c1 <;> cases s2 <;> decide
  · intro k hk c hc
    rw [hS k hk c hc]
    generalize X k c = x; generalize Y k c = y; generalize C (2 * k + 2) c = c2
    cases x <;> cases y <;> cases c2 <;> decide
  · intro k hk c hc
    rw [hY k hk c hc]
    generalize S (2 * k + 1) c = s1; generalize C (2 * k + 1) c = c1; generalize S (2 * k + 2) c = s2
    cases s1 <;> cases c1 <;> cases s2 <;> decide
  · intro k hk c hc
    rw [hC k hk c hc]
    generalize X k c = x; generalize Y k c = y; generalize C (2 * k + 2) c = c2
    cases x <;> cases y <;> cases c2 <;> decide
  · intro c hc
    have hxor : ∀ u v r : Bool, (u ^^ (v ^^ r)) = (u ^^ v ^^ r) := by
      intro u v r; cases u <;> cases v <;> cases r <;> rfl
    by_cases h1 : c < L
    · rw [hplo c h1, hR_eq c (by omega), hxor]
    · by_cases h2 : c < L + 6 * Q
      · let j := (c - L) / 6
        let t := (c - L) % 6
        have hj : j < Q := by omega
        have ht : t < 6 := by omega
        have hc' : L + 6 * j + t = c := by omega
        have hpm' := hpm j hj t ht
        rw [hc'] at hpm'
        rw [hpm', hcm_eq j hj t (by omega), hc', hxor]
      · let t := c - (L + 6 * Q)
        have ht : t < T := by omega
        have hc' : L + 6 * Q + t = c := by omega
        have hphi' := hphi t ht
        rw [hc'] at hphi'
        rw [hphi', hct_eq t (by omega), hc', hxor]
  · intro c _
    show mrip (S 0) (C 0) 0 false (c + 1) = _
    simp only [mrip, Nat.zero_add]
    generalize S 0 c = s0; generalize C 0 c = c0; generalize mrip (S 0) (C 0) 0 false c = r
    cases s0 <;> cases c0 <;> cases r <;> decide

end MulClaArith

namespace Submission

open LeanModels.Sv LeanModels.Sv.CombView LeanModels.Sv.CombLib LeanModels.Sv.CombEq SvGolf

/-- Lexicographic rank for `play/mul/n1`:
  Plain sites: 0..7, 9..11 = stage 0; 8 (`cb[0]=R[L]`) = stage 4; 12 (`ct[0]=cb[Q]`) = stage 6.
  `g_lc` = stage 1; `g_node`/`g_col`/`g_car` = stage 2; `g_fpg`/`g_fin_lo`/`g_bg`/bp = stage 3;
  `cb[j+1]` = stage 4; `cm[j][0]`/`g_cm` = stage 5; `g_fin_hi` = stage 6; `g_sm` = stage 7. -/
def mulKey (N : Nat) : SiteId → Key
  | .plain p =>
      if p = 8 then (4, 0, 0)
      else if p = 12 then (6, 0, 0)
      else (0, 0, 0)
  | .fam "g_lc" _ _ => (1, 0, 0)
  | .fam "g_node" _ [k] => (2, (N + 1) / 2 - 1 - k.toNat, 0)
  | .fam "g_col" 0 [k, _] => (2, (N + 1) / 2 - 1 - k.toNat, 1)
  | .fam "g_col" _ [k, _] => (2, (N + 1) / 2 - 1 - k.toNat, 2)
  | .fam "g_car" 0 [k, _] => (2, (N + 1) / 2 - 1 - k.toNat, 1)
  | .fam "g_car" _ [k, _] => (2, (N + 1) / 2 - 1 - k.toNat, 2)
  | .fam "g_fpg" _ _ => (3, 0, 0)
  | .fam "g_fin_lo" 0 [c] => (3, c.toNat + 1, 1)
  | .fam "g_fin_lo" _ [c] => (3, c.toNat + 1, 0)
  | .fam "g_cla" p [j] =>
      if p = 0 then (3, 0, 0)
      else if p = 1 then (3, 1, 0)
      else if p = 3 then (4, j.toNat + 1, 0)
      else (5, 0, 0)
  | .fam "g_bg" _ [_, t] => (3, t.toNat + 1, 0)
  | .fam "g_cm" _ [_, t] => (5, t.toNat + 1, 0)
  | .fam "g_sm" _ _ => (7, 0, 0)
  | .fam "g_fin_hi" 0 [t] => (6, t.toNat + 1, 1)
  | .fam "g_fin_hi" _ [t] => (6, t.toNat + 1, 0)
  | .fam _ _ _ => (0, 0, 0)

set_option maxHeartbeats 1500000 in
theorem tree_struct (N : Nat) (hN : 1 ≤ N) (hR : N < 2 ^ 20) :
    CombDesign (design.sem N) ∧ Acyclic (design.sem N) ∧ SharedObl design.pdesign [N] := by
  have hQ0 : 0 ≤ (2 * (N : Int) - ((N : Int) - (N : Int) / 16) - 1) / 6 := by omega
  sv_structure (lexRank := mulKey N)
  all_goals (intros; sv_rowmajor; omega)

theorem tree_interface (N : Nat) (hN : 1 ≤ N) (hR : N < 2 ^ 20) (hc : CombDesign (design.sem N)) :
    SvGolf.Tasks.Mul.task.Interface N (design.sem N) := by
  sv_interface

theorem knownBit_congr {st : SvState} {n : String} {a b : Nat} (h : KnownBit st n a) (e : a = b) :
    KnownBit st n b := e ▸ h

set_option maxHeartbeats 1200000 in
theorem solution : Goal := by
  intro N hN
  have hN' : 1 ≤ N := hN.1
  have hR : N < 2 ^ 20 := hN.2
  obtain ⟨hc, ha, hso⟩ := tree_struct N hN' hR
  refine CombTask.satisfiedAt_of_comb (tree_interface N hN' hR hc) hc ha ?_
  intro st heqs hs v hv
  obtain ⟨x, y, ⟨⟩⟩ := v
  simp only [SvGolf.Tasks.Mul.task, HoldAll_cons, HoldAll_nil, and_true] at hv ⊢
  obtain ⟨hA, hB⟩ := hv
  sv_equations
  · obtain ⟨⟨vp, hvp, hvpw⟩, -⟩ := known_p_g_fin_lo_0 0 (by omega)
    have ba : ∀ i, i < N → st.boolAt "a" i = x.getLsbD i := fun i hi => SvState.boolAt_ofBitVec hA hi
    have bb : ∀ i, i < N → st.boolAt "b" i = y.getLsbD i := fun i hi => SvState.boolAt_ofBitVec hB hi
    have hkp : ∀ k, k < 2 * N → KnownBit st "p" k := by
      intro k hk
      by_cases h1 : k < N - N / 16
      · exact knownBit_congr (known_p_g_fin_lo_0 k (by omega)).2 (by omega)
      · by_cases h2 : k < (N - N / 16) + 6 * ((2 * N - (N - N / 16) - 1) / 6)
        · exact knownBit_congr (known_p_g_sm_0 ((k - (N - N / 16)) / 6) (by omega) ((k - (N - N / 16)) % 6) (by omega)).2 (by omega)
        · exact knownBit_congr (known_p_g_fin_hi_0 (k - ((N - N / 16) + 6 * ((2 * N - (N - N / 16) - 1) / 6))) (by omega)).2 (by omega)
    rw [hvp, SvState.lookup_eq_ofBitVec_bv (W := 2 * N) hvp (by omega) hkp]
    congr 2
    refine MulClaArith.heap_mul_cla
      (H := (N + 1) / 2)
      (L := N - N / 16)
      (Q := (2 * N - (N - N / 16) - 1) / 6)
      (T := 2 * N - (N - N / 16) - 6 * ((2 * N - (N - N / 16) - 1) / 6))
      hN' (by omega) (by omega) (by omega) x y
      (XF.bv (2 * N) (st.boolAt "p"))
      (st.boolAt "ae") (st.boolAt "bb")
      (st.cell "S" (2 * N)) (st.cell "C" (2 * N))
      (st.cell "X" (2 * N)) (st.cell "Y" (2 * N))
      (st.boolAt "fp") (st.boolAt "R") (st.boolAt "bp") (st.boolAt "cb") (st.boolAt "ct")
      (st.cell "bg" 7) (st.cell "cm" 6)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · sv_bridge eq_ae_plain_0
    · sv_bridge eq_ae_plain_1 with ba
    · sv_bridge eq_ae_plain_2
    · sv_bridge eq_bb_plain_3 with bb
    · intro k hk1 hk2
      sv_bridge (eq_bb_plain_4 (k - N) (by omega))
    · sv_bridge eq_S_g_lc_0
    · sv_bridge eq_C_g_lc_1
    · sv_bridge eq_Y_g_node_0
    · sv_bridge eq_C_g_node_1
    · sv_bridge eq_X_g_col_0
    · sv_bridge eq_S_g_col_1
    · sv_bridge eq_Y_g_car_0
    · sv_bridge eq_C_g_car_1
    · sv_bridge eq_fp_g_fpg_0
    · sv_bridge eq_R_plain_7
    · sv_bridge eq_R_g_fin_lo_1
    · sv_bridge eq_p_g_fin_lo_0 with XF.getLsbD_bv
    · sv_bridge eq_cb_plain_8
    · sv_bridge eq_bg_g_cla_0
    · sv_bridge eq_bg_g_bg_0
    · sv_bridge eq_bp_g_cla_1
    · sv_bridge eq_cb_g_cla_3
    · sv_bridge eq_cm_g_cla_4
    · sv_bridge eq_cm_g_cm_0
    · sv_bridge eq_p_g_sm_0 with XF.getLsbD_bv
    · sv_bridge eq_ct_plain_12
    · sv_bridge eq_ct_g_fin_hi_1
    · sv_bridge eq_p_g_fin_hi_0 with XF.getLsbD_bv
  all_goals first
    | sv_cover
    | (intros; omega)
    | (intros; rfl)
    | (refine inKnown_ofBitVec hA ?_; omega)
    | (refine inKnown_ofBitVec hB ?_; omega)
    | fail "unclosed obligation"

/--
info: 'Submission.solution' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms solution

end Submission
