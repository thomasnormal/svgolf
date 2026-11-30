import Submission.Design
import SvGolf.Comb
import LeanModels.Sv.CombEqTactic
import LeanModels.Sv.CombLib

/-!
# Parametric proof for `play/add/n2`

Hybrid adder for every `N ≥ 1`:
- Carry-select head of `H = N / 4` bits (`0 .. H-1`),
- `Q = (N - H) / 9` carry-lookahead middle blocks of 9 bits (`H .. H + 9*Q - 1`) with a free
  midpoint carry tap `cm[j][5] = bp[j][5] ? cb[j] : bg[j][5]`,
- Ripple tail of `R = (N - H) % 9` bits (`H + 9*Q .. N - 1`).
-/

namespace HybridAdd2Math

open LeanModels.Sv.CombLib

def rip (g p : Nat → Bool) (b : Nat) (x0 : Bool) : Nat → Bool
  | 0 => x0
  | t + 1 => g (b + t) || (p (b + t) && rip g p b x0 t)

def prop (p : Nat → Bool) (b : Nat) : Nat → Bool
  | 0 => true
  | t + 1 => prop p b t && p (b + t)

theorem chain_eq (g p d : Nat → Bool) (b o K : Nat) (x0 : Bool) (h0 : d o = x0)
    (hs : ∀ t < K, d (o + t + 1) = (g (b + t) || (p (b + t) && d (o + t)))) :
    ∀ t ≤ K, d (o + t) = rip g p b x0 t := by
  intro t
  induction t with
  | zero => intro _; simpa [rip] using h0
  | succ t ih =>
    intro ht
    show d (o + t + 1) = _
    rw [hs t (by omega), ih (by omega)]
    rfl

theorem prop_eq (p d : Nat → Bool) (b o K : Nat) (h0 : d o = true)
    (hs : ∀ t < K, d (o + t + 1) = (d (o + t) && p (b + t))) :
    ∀ t ≤ K, d (o + t) = prop p b t := by
  intro t
  induction t with
  | zero => intro _; simpa [prop] using h0
  | succ t ih =>
    intro ht
    show d (o + t + 1) = _
    rw [hs t (by omega), ih (by omega)]
    rfl

theorem rip_add (g p : Nat → Bool) (ci : Bool) (b : Nat) :
    ∀ t, rip g p 0 ci (b + t) = rip g p b (rip g p 0 ci b) t := by
  intro t
  induction t with
  | zero => rfl
  | succ t ih =>
    show rip g p 0 ci (b + t + 1) = _
    simp only [rip, Nat.zero_add, ih]

theorem rip_cla (g p : Nat → Bool) (b : Nat) (x0 : Bool) :
    ∀ t, rip g p b x0 t = (rip g p b false t || (prop p b t && x0)) := by
  intro t
  induction t with
  | zero => cases x0 <;> rfl
  | succ t ih =>
    simp only [rip, prop, ih]
    cases g (b + t) <;> cases p (b + t) <;> cases rip g p b false t <;>
      cases prop p b t <;> cases x0 <;> rfl

theorem rip_mux (g p : Nat → Bool) (b : Nat) (x0 : Bool) (K : Nat)
    (hdisj : ∀ u < K, g (b + u) = true → p (b + u) = false) :
    ∀ t ≤ K, rip g p b x0 t = (if prop p b t = true then x0 else rip g p b false t) := by
  intro t
  induction t with
  | zero => intro _; rfl
  | succ t ih =>
    intro ht
    have ih := ih (by omega)
    have hd := hdisj t (by omega)
    simp only [rip, prop, ih]
    by_cases hp : p (b + t) = true
    · have hg : g (b + t) = false := by
        cases hgv : g (b + t)
        · rfl
        · exact absurd (hd hgv) (by simp [hp])
      by_cases hmp : prop p b t = true <;> simp [hp, hg, hmp]
    · by_cases hmp : prop p b t = true <;> simp [hp, hmp]

theorem mux_rip (g p : Nat → Bool) (b : Nat) (x : Bool) (t : Nat) :
    (if x = true then rip g p b true t else rip g p b false t) = rip g p b x t := by
  cases x <;> rfl

def carry (H Q : Nat) (ch cm ct : Nat → Bool) (i : Nat) : Bool :=
  if i < H then ch i
  else if i < H + 9 * Q then cm (i - H)
  else ct (i - (H + 9 * Q))

theorem hybrid_carry (N H Q R : Nat) (hH : H = N / 4) (hQ : Q = (N - H) / 9) (hR : R = (N - H) % 9)
    (g p c0 c1 ch bg bp cb cm ct : Nat → Bool) (ci : Bool)
    (hdisj : ∀ i < N, g i = true → p i = false)
    (hc00 : c0 0 = false) (hc10 : c1 0 = true)
    (hc0s : ∀ t < H, c0 (t + 1) = (g t || (p t && c0 t)))
    (hc1s : ∀ t < H, c1 (t + 1) = (g t || (p t && c1 t)))
    (hch  : ∀ t < H, ch t = (if ci = true then c1 t else c0 t))
    (hcb0 : cb 0 = (if ci = true then c1 H else c0 H))
    (hbg0 : ∀ j < Q, bg (10 * j) = false)
    (hbgs : ∀ j < Q, ∀ t < 9, bg (10 * j + t + 1) = (if p (H + 9 * j + t) = true then bg (10 * j + t) else g (H + 9 * j + t)))
    (hbp0 : ∀ j < Q, bp (10 * j) = true)
    (hbps : ∀ j < Q, ∀ t < 9, bp (10 * j + t + 1) = (bp (10 * j + t) && p (H + 9 * j + t)))
    (hcbs : ∀ j < Q, cb (j + 1) = (bg (10 * j + 9) || (bp (10 * j + 9) && cb j)))
    (hcm0 : ∀ j < Q, cm (9 * j) = cb j)
    (hcm_lo : ∀ j < Q, ∀ t < 4, cm (9 * j + t + 1) = (g (H + 9 * j + t) || (p (H + 9 * j + t) && cm (9 * j + t))))
    (hcm5 : ∀ j < Q, cm (9 * j + 5) = (if bp (10 * j + 5) = true then cb j else bg (10 * j + 5)))
    (hcm_hi : ∀ j < Q, ∀ t, 5 ≤ t → t < 8 → cm (9 * j + t + 1) = (g (H + 9 * j + t) || (p (H + 9 * j + t) && cm (9 * j + t))))
    (hct0 : ct 0 = cb Q)
    (hcts : ∀ t < R, ct (t + 1) = (g (H + 9 * Q + t) || (p (H + 9 * Q + t) && ct t))) :
    ∀ i ≤ N, carry H Q ch cm ct i = rip g p 0 ci i := by
  have hpart : H + 9 * Q + R = N := by omega
  have hc0 : ∀ t ≤ H, c0 t = rip g p 0 false t := fun t ht => by
    have := chain_eq g p c0 0 0 H false hc00 (fun u hu => by simpa using hc0s u hu) t ht
    simpa using this
  have hc1 : ∀ t ≤ H, c1 t = rip g p 0 true t := fun t ht => by
    have := chain_eq g p c1 0 0 H true hc10 (fun u hu => by simpa using hc1s u hu) t ht
    simpa using this
  have hbg_std : ∀ j < Q, ∀ t < 9,
      bg (10 * j + t + 1) = (g (H + 9 * j + t) || (p (H + 9 * j + t) && bg (10 * j + t))) := by
    intro j hj t ht
    rw [hbgs j hj t ht]
    have hd := hdisj (H + 9 * j + t) (by omega)
    by_cases hp : p (H + 9 * j + t) = true
    · have hg : g (H + 9 * j + t) = false := by
        cases hgv : g (H + 9 * j + t)
        · rfl
        · exact absurd (hd hgv) (by simp [hp])
      simp [hp, hg]
    · simp [hp]
  have hbg : ∀ j < Q, ∀ t ≤ 9, bg (10 * j + t) = rip g p (H + 9 * j) false t := fun j hj =>
    chain_eq g p bg (H + 9 * j) (10 * j) 9 false (hbg0 j hj) (hbg_std j hj)
  have hbp : ∀ j < Q, ∀ t ≤ 9, bp (10 * j + t) = prop p (H + 9 * j) t := fun j hj =>
    prop_eq p bp (H + 9 * j) (10 * j) 9 (hbp0 j hj) (hbps j hj)
  have hcb : ∀ j ≤ Q, cb j = rip g p 0 ci (H + 9 * j) := by
    intro j
    induction j with
    | zero =>
      intro _
      rw [hcb0, hc1 H (Nat.le_refl _), hc0 H (Nat.le_refl _), mux_rip]
      simp
    | succ j ih =>
      intro hj
      rw [hcbs j (by omega), hbg j (by omega) 9 (Nat.le_refl _), hbp j (by omega) 9 (Nat.le_refl _),
        ih (by omega), ← rip_cla, ← rip_add]
      congr 1
  have hcm : ∀ j < Q, ∀ t ≤ 8, cm (9 * j + t) = rip g p 0 ci (H + 9 * j + t) := by
    intro j hj t ht
    by_cases hlo : t ≤ 4
    · have h1 := chain_eq g p cm (H + 9 * j) (9 * j) 4 (cb j) (hcm0 j hj) (hcm_lo j hj) t hlo
      rw [h1, hcb j (by omega), ← rip_add]
    · have h5 : cm (9 * j + 5) = rip g p 0 ci (H + 9 * j + 5) := by
        rw [hcm5 j hj, hbp j hj 5 (by omega), hbg j hj 5 (by omega), hcb j (by omega),
          ← rip_mux g p (H + 9 * j) _ 9 (fun u hu => hdisj (H + 9 * j + u) (by omega)) 5 (by omega),
          ← rip_add]
      obtain ⟨u, rfl⟩ : ∃ u, t = 5 + u := ⟨t - 5, by omega⟩
      have hu : u ≤ 3 := by omega
      have hhi := chain_eq g p cm (H + 9 * j + 5) (9 * j + 5) 3 (cm (9 * j + 5)) rfl
        (fun k hk => by
          have := hcm_hi j hj (5 + k) (by omega) (by omega)
          simpa [Nat.add_assoc] using this) u hu
      rw [show 9 * j + (5 + u) = 9 * j + 5 + u by omega, hhi, h5, ← rip_add]
      congr 1; omega
  have hct : ∀ t ≤ R, ct t = rip g p 0 ci (H + 9 * Q + t) := by
    intro t ht
    have h1 := chain_eq g p ct (H + 9 * Q) 0 R (cb Q) hct0 (fun u hu => by simpa using hcts u hu) t ht
    simpa [hcb Q (Nat.le_refl _), ← rip_add] using h1
  intro i hi
  unfold carry
  split
  · rename_i hlt
    rw [hch i hlt, hc1 i (by omega), hc0 i (by omega), mux_rip]
  · split
    · rename_i hge hlt2
      let j := (i - H) / 9
      let t := (i - H) % 9
      have hj : j < Q := by omega
      have ht : t ≤ 8 := by omega
      have hij : i - H = 9 * j + t := by omega
      have hi' : H + 9 * j + t = i := by omega
      rw [hij, hcm j hj t ht, hi']
    · rename_i hge hge2
      have ht : i - (H + 9 * Q) ≤ R := by omega
      rw [hct _ ht]
      congr 1; omega

theorem hybrid_view (N H Q R : Nat) (hH : H = N / 4) (hQ : Q = (N - H) / 9) (hR : R = (N - H) % 9)
    (x y : BitVec N) (ci : Bool)
    (g p c0 c1 ch bg bp cb cm ct s : Nat → Bool) (cout : Bool)
    (hg   : ∀ i < N, g i = (x.getLsbD i && y.getLsbD i))
    (hp   : ∀ i < N, p i = (x.getLsbD i ^^ y.getLsbD i))
    (hc00 : c0 0 = false) (hc10 : c1 0 = true)
    (hc0s : ∀ t < H, c0 (t + 1) = (g t || (p t && c0 t)))
    (hc1s : ∀ t < H, c1 (t + 1) = (g t || (p t && c1 t)))
    (hch  : ∀ t < H, ch t = (if ci = true then c1 t else c0 t))
    (hcb0 : cb 0 = (if ci = true then c1 H else c0 H))
    (hbg0 : ∀ j < Q, bg (10 * j) = false)
    (hbgs : ∀ j < Q, ∀ t < 9, bg (10 * j + t + 1) = (if p (H + 9 * j + t) = true then bg (10 * j + t) else g (H + 9 * j + t)))
    (hbp0 : ∀ j < Q, bp (10 * j) = true)
    (hbps : ∀ j < Q, ∀ t < 9, bp (10 * j + t + 1) = (bp (10 * j + t) && p (H + 9 * j + t)))
    (hcbs : ∀ j < Q, cb (j + 1) = (bg (10 * j + 9) || (bp (10 * j + 9) && cb j)))
    (hcm0 : ∀ j < Q, cm (9 * j) = cb j)
    (hcm_lo : ∀ j < Q, ∀ t < 4, cm (9 * j + t + 1) = (g (H + 9 * j + t) || (p (H + 9 * j + t) && cm (9 * j + t))))
    (hcm5 : ∀ j < Q, cm (9 * j + 5) = (if bp (10 * j + 5) = true then cb j else bg (10 * j + 5)))
    (hcm_hi : ∀ j < Q, ∀ t, 5 ≤ t → t < 8 → cm (9 * j + t + 1) = (g (H + 9 * j + t) || (p (H + 9 * j + t) && cm (9 * j + t))))
    (hct0 : ct 0 = cb Q)
    (hcts : ∀ t < R, ct (t + 1) = (g (H + 9 * Q + t) || (p (H + 9 * Q + t) && ct t)))
    (hsh  : ∀ t < H, s t = (p t ^^ ch t))
    (hsm  : ∀ j < Q, ∀ t < 9, s (H + 9 * j + t) = (p (H + 9 * j + t) ^^ cm (9 * j + t)))
    (hst  : ∀ t < R, s (H + 9 * Q + t) = (p (H + 9 * Q + t) ^^ ct t))
    (hout : cout = ct R) :
    AddView N x y ci (carry H Q ch cm ct) s cout := by
  have hpart : H + 9 * Q + R = N := by omega
  have hdisj : ∀ i < N, g i = true → p i = false := by
    intro i hi hgi
    rw [hg i hi] at hgi
    rw [hp i hi]
    cases hxi : x.getLsbD i <;> cases hyi : y.getLsbD i <;> simp [hxi, hyi] at hgi ⊢
  have hc := hybrid_carry N H Q R hH hQ hR g p c0 c1 ch bg bp cb cm ct ci hdisj
    hc00 hc10 hc0s hc1s hch hcb0 hbg0 hbgs hbp0 hbps hcbs hcm0 hcm_lo hcm5 hcm_hi hct0 hcts
  refine ⟨?_, fun i hi => ?_, fun i hi => ?_, ?_⟩
  · rw [hc 0 (Nat.zero_le _)]; rfl
  · rw [hc (i + 1) (by omega), hc i (by omega)]
    show (g (0 + i) || (p (0 + i) && rip g p 0 ci i)) = _
    rw [Nat.zero_add, hg i hi, hp i hi]
    cases rip g p 0 ci i <;> cases x.getLsbD i <;> cases y.getLsbD i <;> rfl
  · unfold carry
    split
    · rename_i hlt
      rw [hsh i hlt, hp i hi]
    · split
      · rename_i hge hlt2
        let j := (i - H) / 9
        let t := (i - H) % 9
        have hj : j < Q := by omega
        have ht : t < 9 := by omega
        have hi' : H + 9 * j + t = i := by omega
        have h := hsm j hj t ht
        rw [hi'] at h
        rw [h, hp i hi]
        congr 2; omega
      · rename_i hge hge2
        have ht : i - (H + 9 * Q) < R := by omega
        have h := hst (i - (H + 9 * Q)) ht
        have hi' : H + 9 * Q + (i - (H + 9 * Q)) = i := by omega
        rw [hi'] at h
        rw [h, hp i hi]
  · have hcarN : carry H Q ch cm ct N = ct R := by
      unfold carry
      rw [ite_eq_right (fun h => by omega), ite_eq_right (fun h => by omega)]
      congr 1; omega
    rw [hout, hcarN]

end HybridAdd2Math

namespace Submission

open LeanModels.Sv LeanModels.Sv.CombView LeanModels.Sv.CombLib LeanModels.Sv.CombEq SvGolf

def add2Rank (N : Nat) : SiteId → Nat
  | .plain p =>
      let H := N / 4
      let Q := (N - H) / 9
      if p = 3 then H + 5
      else if p = 7 then H + Q + 25
      else if p = 8 then 3 * N + 60
      else 0
  | .fam l p [i] =>
      let H := N / 4
      let Q := (N - H) / 9
      if l = "g_pg" then 1
      else if l = "g_head" then
        if p ≤ 1 then i.toNat + 2
        else if p = 2 then i.toNat + 3
        else i.toNat + 4
      else if l = "g_mid" then
        if p ≤ 2 then 1
        else if p = 4 then H + 12 + i.toNat
        else H + Q + 14
      else if l = "g_tail" then
        if p = 0 then H + Q + 26 + i.toNat
        else 3 * N + 60
      else 0
  | .fam l _ [_, t] =>
      let H := N / 4
      let Q := (N - H) / 9
      if l = "g_bg" then t.toNat + 2
      else if l = "g_bp" then t.toNat + 2
      else if l = "g_cm_0" then H + Q + 15 + t.toNat
      else if l = "g_cm_1" then H + Q + 15 + t.toNat
      else 3 * N + 60
  | .fam _ _ _ => 0

set_option maxHeartbeats 1000000 in
theorem add_struct (N : Nat) (hN : 1 ≤ N) (hR : N < 2 ^ 20) :
    CombDesign (design.sem N) ∧ Acyclic (design.sem N) ∧ SharedObl design.pdesign [N] := by
  sv_structure (rank := add2Rank N)
  all_goals first
    | (intros; omega)
    | (intros; sv_rowmajor; omega)
    | fail "unclosed structure obligation"

theorem add_interface (N : Nat) (hN : 1 ≤ N) (hR : N < 2 ^ 20) (hc : CombDesign (design.sem N)) :
    SvGolf.Tasks.Add.task.Interface N (design.sem N) := by
  sv_interface

theorem bv1_eq_ofBool (v : BitVec 1) : v = BitVec.ofBool (v.getLsbD 0) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  obtain rfl : i = 0 := by omega
  simp

theorem knownBit_congr {st : SvState} {n : String} {a b : Nat} (h : KnownBit st n a) (e : a = b) :
    KnownBit st n b := e ▸ h

theorem add_final {N : Nat} {st : SvState} {x y : BitVec N} {ci : Bool}
    (hA  : SvState.lookup st "a"   = some (LVec.ofBitVec x))
    (hB  : SvState.lookup st "b"   = some (LVec.ofBitVec y))
    (hCi : SvState.lookup st "cin" = some (LVec.ofBitVec (BitVec.ofBool ci)))
    (hg   : ∀ i < N, st.boolAt "g" i = (st.boolAt "a" i && st.boolAt "b" i))
    (hp   : ∀ i < N, st.boolAt "p" i = (st.boolAt "a" i ^^ st.boolAt "b" i))
    (hc00 : st.boolAt "c0" 0 = false)
    (hc10 : st.boolAt "c1" 0 = true)
    (hc0s : ∀ t < N / 4, st.boolAt "c0" (t + 1) = (st.boolAt "g" t || (st.boolAt "p" t && st.boolAt "c0" t)))
    (hc1s : ∀ t < N / 4, st.boolAt "c1" (t + 1) = (st.boolAt "g" t || (st.boolAt "p" t && st.boolAt "c1" t)))
    (hch  : ∀ t < N / 4, st.boolAt "ch" t = (if st.boolAt "cin" 0 = true then st.boolAt "c1" t else st.boolAt "c0" t))
    (hcb0 : st.boolAt "cb" 0 = (if st.boolAt "cin" 0 = true then st.boolAt "c1" (N / 4) else st.boolAt "c0" (N / 4)))
    (hbg0 : ∀ j < (N - N / 4) / 9, st.boolAt "bg" (10 * j) = false)
    (hbgs : ∀ j < (N - N / 4) / 9, ∀ t < 9,
      st.boolAt "bg" (10 * j + t + 1) =
        (if st.boolAt "p" (N / 4 + 9 * j + t) = true then st.boolAt "bg" (10 * j + t) else st.boolAt "g" (N / 4 + 9 * j + t)))
    (hbp0 : ∀ j < (N - N / 4) / 9, st.boolAt "bp" (10 * j) = true)
    (hbps : ∀ j < (N - N / 4) / 9, ∀ t < 9,
      st.boolAt "bp" (10 * j + t + 1) = (st.boolAt "bp" (10 * j + t) && st.boolAt "p" (N / 4 + 9 * j + t)))
    (hcbs : ∀ j < (N - N / 4) / 9,
      st.boolAt "cb" (j + 1) = (st.boolAt "bg" (10 * j + 9) || (st.boolAt "bp" (10 * j + 9) && st.boolAt "cb" j)))
    (hcm0 : ∀ j < (N - N / 4) / 9, st.boolAt "cm" (9 * j) = st.boolAt "cb" j)
    (hcm_lo : ∀ j < (N - N / 4) / 9, ∀ t < 4,
      st.boolAt "cm" (9 * j + t + 1) =
        (st.boolAt "g" (N / 4 + 9 * j + t) || (st.boolAt "p" (N / 4 + 9 * j + t) && st.boolAt "cm" (9 * j + t))))
    (hcm5 : ∀ j < (N - N / 4) / 9,
      st.boolAt "cm" (9 * j + 5) = (if st.boolAt "bp" (10 * j + 5) = true then st.boolAt "cb" j else st.boolAt "bg" (10 * j + 5)))
    (hcm_hi : ∀ j < (N - N / 4) / 9, ∀ t, 5 ≤ t → t < 8 →
      st.boolAt "cm" (9 * j + t + 1) =
        (st.boolAt "g" (N / 4 + 9 * j + t) || (st.boolAt "p" (N / 4 + 9 * j + t) && st.boolAt "cm" (9 * j + t))))
    (hct0 : st.boolAt "ct" 0 = st.boolAt "cb" ((N - N / 4) / 9))
    (hcts : ∀ t < (N - N / 4) % 9,
      st.boolAt "ct" (t + 1) =
        (st.boolAt "g" (N / 4 + 9 * ((N - N / 4) / 9) + t) ||
          (st.boolAt "p" (N / 4 + 9 * ((N - N / 4) / 9) + t) && st.boolAt "ct" t)))
    (hsh  : ∀ t < N / 4, st.boolAt "s" t = (st.boolAt "p" t ^^ st.boolAt "ch" t))
    (hsm  : ∀ j < (N - N / 4) / 9, ∀ t < 9,
      st.boolAt "s" (N / 4 + 9 * j + t) = (st.boolAt "p" (N / 4 + 9 * j + t) ^^ st.boolAt "cm" (9 * j + t)))
    (hst  : ∀ t < (N - N / 4) % 9,
      st.boolAt "s" (N / 4 + 9 * ((N - N / 4) / 9) + t) =
        (st.boolAt "p" (N / 4 + 9 * ((N - N / 4) / 9) + t) ^^ st.boolAt "ct" t))
    (hout : st.boolAt "cout" 0 = st.boolAt "ct" ((N - N / 4) % 9))
    {vs : LVec} (hs : SvState.lookup st "s" = some vs) (hsw : vs.width = N)
    (hks : ∀ k, k < N → KnownBit st "s" k)
    {vc : LVec} (hc : SvState.lookup st "cout" = some vc) (hcw : vc.width = 1)
    (hkc : KnownBit st "cout" 0) :
    SvState.lookup st "s" = some (LVec.ofBitVec
        (BitVec.ofNat N (x.toNat + y.toNat + ci.toNat))) ∧
    SvState.lookup st "cout" = some (LVec.ofBitVec
        (BitVec.ofNat 1 ((x.toNat + y.toNat + ci.toNat) / 2 ^ N))) := by
  have hvs := SvState.lookup_eq_ofBitVec_bv hs hsw hks
  have hvc := SvState.lookup_eq_ofBitVec_bv hc hcw (fun k hk => by
    obtain rfl : k = 0 := by omega
    exact hkc)
  rw [hvs] at hs
  rw [hvc] at hc
  have hxb : XF.bv 1 (st.boolAt "cout") = BitVec.ofBool (st.boolAt "cout" 0) := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    obtain rfl : i = 0 := by omega
    rw [XF.getLsbD_bv hi]; simp
  have ba : ∀ i, i < N → st.boolAt "a" i = x.getLsbD i := fun i hi => SvState.boolAt_ofBitVec hA hi
  have bb : ∀ i, i < N → st.boolAt "b" i = y.getLsbD i := fun i hi => SvState.boolAt_ofBitVec hB hi
  have bci : st.boolAt "cin" 0 = ci := by
    rw [SvState.boolAt_ofBitVec hCi (by omega)]; simp
  have hv : AddView N x y ci
      (HybridAdd2Math.carry (N / 4) ((N - N / 4) / 9) (st.boolAt "ch") (st.boolAt "cm") (st.boolAt "ct"))
      (XF.bv N (st.boolAt "s")).getLsbD (st.boolAt "cout" 0) :=
    HybridAdd2Math.hybrid_view N (N / 4) ((N - N / 4) / 9) ((N - N / 4) % 9) rfl rfl rfl
      x y ci (st.boolAt "g") (st.boolAt "p") (st.boolAt "c0") (st.boolAt "c1") (st.boolAt "ch")
      (st.boolAt "bg") (st.boolAt "bp") (st.boolAt "cb") (st.boolAt "cm") (st.boolAt "ct")
      (XF.bv N (st.boolAt "s")).getLsbD (st.boolAt "cout" 0)
      (fun i hi => by rw [hg i hi, ba i hi, bb i hi])
      (fun i hi => by rw [hp i hi, ba i hi, bb i hi])
      hc00 hc10 hc0s hc1s
      (fun t ht => by rw [hch t ht, bci])
      (by rw [hcb0, bci])
      hbg0 hbgs hbp0 hbps hcbs hcm0 hcm_lo hcm5 hcm_hi hct0 hcts
      (fun t ht => by rw [XF.getLsbD_bv (by omega), hsh t ht])
      (fun j hj t ht => by rw [XF.getLsbD_bv (by omega), hsm j hj t ht])
      (fun t ht => by rw [XF.getLsbD_bv (by omega), hst t ht])
      hout
  obtain ⟨h1, h2⟩ := add_spec hv
  rw [hs, h1, hc, hxb, h2]
  exact ⟨rfl, rfl⟩

theorem rmN_flat {W i j : Int} (hW : 0 ≤ W) (hi : 0 ≤ i) (hj : 0 ≤ j) :
    rmN W i j = (i * W + j).toNat := by
  obtain ⟨w, rfl⟩ := Int.eq_ofNat_of_zero_le hW
  obtain ⟨a, rfl⟩ := Int.eq_ofNat_of_zero_le hi
  obtain ⟨b, rfl⟩ := Int.eq_ofNat_of_zero_le hj
  unfold rmN
  simp only [Int.toNat_natCast, ← Int.natCast_mul, ← Int.natCast_add]

theorem toNat10 : (10 : Int).toNat = 10 := rfl
theorem toNat9  : (9 : Int).toNat = 9 := rfl

set_option maxHeartbeats 1000000 in
theorem solution : Goal := by
  intro N hN
  have hN' : 1 ≤ N := hN.1
  have hR : N < 2 ^ 20 := hN.2
  obtain ⟨hc, ha, hso⟩ := add_struct N hN' hR
  refine CombTask.satisfiedAt_of_comb (add_interface N hN' hR hc) hc ha ?_
  intro st heqs hs v hv
  obtain ⟨x, y, ci, ⟨⟩⟩ := v
  obtain ⟨c0, rfl⟩ : ∃ c0, ci = BitVec.ofBool c0 := ⟨_, bv1_eq_ofBool ci⟩
  simp only [SvGolf.Tasks.Add.task, HoldAll_cons, HoldAll_nil, and_true, BitVec.toNat_ofBool]
    at hv ⊢
  obtain ⟨hA, hB, hCi⟩ := hv
  sv_equations
  · have hknown : ∃ vs, SvState.lookup st "s" = some vs ∧ vs.width = N := by
      by_cases hH : 0 < N / 4
      · obtain ⟨⟨vs, hvs, hvsw⟩, -⟩ := known_s_1 0 (by omega)
        exact ⟨vs, hvs, by omega⟩
      · obtain ⟨⟨vs, hvs, hvsw⟩, -⟩ := known_s_3 0 (by omega)
        exact ⟨vs, hvs, by omega⟩
    obtain ⟨vs, hvs, hvsw⟩ := hknown
    have hks : ∀ k, k < N → KnownBit st "s" k := by
      intro k hk
      by_cases h1 : k < N / 4
      · exact knownBit_congr (known_s_1 k (by omega)).2 (by omega)
      · by_cases h2 : k < N / 4 + 9 * ((N - N / 4) / 9)
        · exact knownBit_congr (known_s_2 ((k - N / 4) / 9) (by omega) ((k - N / 4) % 9) (by omega)).2 (by omega)
        · exact knownBit_congr (known_s_3 (k - (N / 4 + 9 * ((N - N / 4) / 9))) (by omega)).2 (by omega)
    obtain ⟨⟨vc, hvc, hvcw⟩, hkc⟩ := known_cout_1
    refine add_final hA hB hCi ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      hvs hvsw hks hvc hvcw hkc
    · sv_bridge eq_g_1
    · sv_bridge eq_p_1
    · sv_bridge eq_c0_1
    · sv_bridge eq_c1_1
    · sv_bridge eq_c0_2
    · sv_bridge eq_c1_2
    · sv_bridge eq_ch_2
    · sv_bridge eq_cb_1
    · first
        | sv_bridge eq_bg_2 with rmN, toNat10, Int.toNat_natCast
        | sv_bridge eq_bg_2 with rmN_flat
    · first
        | sv_bridge eq_bg_3 with rmN, toNat10, Int.toNat_natCast
        | sv_bridge eq_bg_3 with rmN_flat
    · first
        | sv_bridge eq_bp_2 with rmN, toNat10, Int.toNat_natCast
        | sv_bridge eq_bp_2 with rmN_flat
    · first
        | sv_bridge eq_bp_3 with rmN, toNat10, Int.toNat_natCast
        | sv_bridge eq_bp_3 with rmN_flat
    · first
        | sv_bridge eq_cb_2 with rmN, toNat10, Int.toNat_natCast
        | sv_bridge eq_cb_2 with rmN_flat
    · first
        | sv_bridge eq_cm_2 with rmN, toNat9, Int.toNat_natCast
        | sv_bridge eq_cm_2 with rmN_flat
    · first
        | sv_bridge eq_cm_3 with rmN, toNat9, Int.toNat_natCast
        | sv_bridge eq_cm_3 with rmN_flat
    · first
        | sv_bridge eq_cm_4 with rmN, toNat10, toNat9, Int.toNat_natCast
        | sv_bridge eq_cm_4 with rmN_flat
    · first
        | sv_bridge eq_cm_5 with rmN, toNat9, Int.toNat_natCast
        | sv_bridge eq_cm_5 with rmN_flat
    · sv_bridge eq_ct_1
    · sv_bridge eq_ct_2
    · sv_bridge eq_s_1
    · first
        | sv_bridge eq_s_2 with rmN, toNat9, Int.toNat_natCast
        | sv_bridge eq_s_2 with rmN_flat
    · sv_bridge eq_s_3
    · sv_bridge eq_cout_1
  all_goals first
    | sv_cover
    | (intros; omega)
    | rfl
    | (intros; rfl)
    | decide
    | (refine inKnown_ofBitVec hA ?_; omega)
    | (refine inKnown_ofBitVec hB ?_; omega)
    | (refine inKnown_ofBitVec hCi ?_; omega)
    | fail "unclosed obligation"

/--
info: 'Submission.solution' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms solution

end Submission
