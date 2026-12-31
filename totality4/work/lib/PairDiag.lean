/-
  lib/PairDiag.lean — T46 shared library (G1559a): the two-form packages for the genus pair
      g₁ = x² + 2k·y²,   g₂ = 2x² + k·y²      (discriminant −8k; k = 3, 5, 11, 29 give class number 2)
  at a prime p ∤ 2k, for an arbitrary integer k (the −24 maps of Pair24A/B with 3 ↦ k).

    gd1_s, gd2_s, gd1_bound, gd2_bound     scaling and box bounds (k = kN + 1 for the bounds)
    pairA11, pairA22    p = g₁(a, b):  FPair g₁ g₁ p, FPair g₂ g₂ p
    pairB12, pairB21    p = g₂(a, b):  FPair g₁ g₂ p, FPair g₂ g₁ p
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.FormRel

namespace LibPairDiag
open LibMod LibGcd LibIntBox LibNormPiA LibNormPiC LibFormCount LibFormRel

def gd1 (k : Int) (x y : Int) : Int := x * x + 2 * k * (y * y)
def gd2 (k : Int) (x y : Int) : Int := 2 * (x * x) + k * (y * y)

theorem gd1_s (k : Int) (c a b : Int) : gd1 k (c * a) (c * b) = c * c * gd1 k a b := by unfold gd1; lib_int
theorem gd2_s (k : Int) (c a b : Int) : gd2 k (c * a) (c * b) = c * c * gd2 k a b := by unfold gd2; lib_int

theorem gd1_bound (kN m : Nat) (x y : Int) (h : gd1 ((kN + 1 : Nat) : Int) x y = (m : Int)) : x.natAbs ≤ m ∧ y.natAbs ≤ m := by
  have i1 : (m : Int) = ((x.natAbs * x.natAbs + 2 * (kN + 1) * (y.natAbs * y.natAbs) : Nat) : Int) := by
    show (m : Int) = ((x.natAbs * x.natAbs : Nat) : Int) + 2 * ((kN : Int) + 1) * ((y.natAbs * y.natAbs : Nat) : Int)
    rw [← sq_natAbs, ← sq_natAbs, ← h]; unfold gd1; show x * x + 2 * ((kN : Int) + 1) * (y * y) = _; lib_int
  have n1 := Int.ofNat.inj i1
  refine ⟨?_, ?_⟩
  · rw [n1]; exact Nat.le_trans (le_sq' _) (Nat.le_add_right _ _)
  · rw [n1]; exact Nat.le_trans (Nat.le_trans (le_sq' _) (Nat.le_mul_of_pos_left _ (Nat.mul_pos (by decide) (Nat.succ_pos kN)))) (Nat.le_add_left _ _)

theorem gd2_bound (kN m : Nat) (x y : Int) (h : gd2 ((kN + 1 : Nat) : Int) x y = (m : Int)) : x.natAbs ≤ m ∧ y.natAbs ≤ m := by
  have i1 : (m : Int) = ((2 * (x.natAbs * x.natAbs) + (kN + 1) * (y.natAbs * y.natAbs) : Nat) : Int) := by
    show (m : Int) = 2 * ((x.natAbs * x.natAbs : Nat) : Int) + ((kN : Int) + 1) * ((y.natAbs * y.natAbs : Nat) : Int)
    rw [← sq_natAbs, ← sq_natAbs, ← h]; unfold gd2; show 2 * (x * x) + ((kN : Int) + 1) * (y * y) = _; lib_int
  have n1 := Int.ofNat.inj i1
  refine ⟨?_, ?_⟩
  · rw [n1]; exact Nat.le_trans (Nat.le_trans (le_sq' _) (Nat.le_mul_of_pos_left _ (by decide))) (Nat.le_add_right _ _)
  · rw [n1]; exact Nat.le_trans (Nat.le_trans (le_sq' _) (Nat.le_mul_of_pos_left _ (Nat.succ_pos kN))) (Nat.le_add_left _ _)

theorem dB_t {p : Nat} {x : Int} (hp0 : 0 < p) (h : IDv (p : Int) x) : dB p x = true := dB_of hp0 h

section
variable {p : Nat} (hP : ∀ d, d ∣ p → d = 1 ∨ d = p) (h2 : ¬ p ∣ 2) {k : Int} (hk : ¬ IDv (p : Int) k)

include hP h2 in
theorem two_ndvd {z : Int} (hz : ¬ IDv (p : Int) z) : ¬ IDv (p : Int) (2 * z) := fun h => by
  cases euclid_int hP h with
  | inl h' => exact h2 (idv_natAbs h')
  | inr h' => exact hz h'

include hP hk in
theorem k_ndvd {z : Int} (hz : ¬ IDv (p : Int) z) : ¬ IDv (p : Int) (k * z) := fun h => by
  cases euclid_int hP h with
  | inl h' => exact hk h'
  | inr h' => exact hz h'

include hP h2 hk in
theorem twok_ndvd {z : Int} (hz : ¬ IDv (p : Int) z) : ¬ IDv (p : Int) (2 * k * z) := fun h =>
  two_ndvd hP h2 (k_ndvd hP hk hz) (idv_eq h (by lib_int))

include hP h2 in
theorem of_two {z : Int} (h : IDv (p : Int) (2 * z)) : IDv (p : Int) z :=
  (euclid_int hP h).resolve_left (fun h' => h2 (idv_natAbs h'))

include hP h2 hk in
theorem of_twok {z : Int} (h : IDv (p : Int) (2 * k * z)) : IDv (p : Int) z := by
  have h' : IDv (p : Int) (2 * (k * z)) := idv_eq h (by lib_int)
  exact (euclid_int hP (of_two hP h2 h')).resolve_left hk
end

section
variable {k : Int} (hb1 : ∀ (m : Nat) x y, gd1 k x y = (m : Int) → x.natAbs ≤ m ∧ y.natAbs ≤ m)
  (hb2 : ∀ (m : Nat) x y, gd2 k x y = (m : Int) → x.natAbs ≤ m ∧ y.natAbs ≤ m)

section A
variable {a b : Int} {p : Nat} (hp : gd1 k a b = (p : Int)) (hp1 : 1 < p) (hP : ∀ d, d ∣ p → d = 1 ∨ d = p)
  (h2 : ¬ p ∣ 2) (hk : ¬ IDv (p : Int) k)

include hp hp1 hP in
theorem b_ndvd : ¬ IDv (p : Int) b := fun hb => by
  have ha2 : IDv (p : Int) (a * a) := idv_eq (idv_lin (idv_self (p : Int)) hb 1 (-(2 * k * b))) (by rw [← hp]; unfold gd1; lib_int)
  have ha : IDv (p : Int) a := (euclid_int hP ha2).elim id id
  obtain ⟨a', ha'⟩ := ha
  obtain ⟨b', hb'⟩ := hb
  have e : (p : Int) * 1 = (p : Int) * ((p : Int) * gd1 k a' b') := by
    rw [show (p : Int) * ((p : Int) * gd1 k a' b') = gd1 k ((p : Int) * a') ((p : Int) * b') by rw [gd1_s]; lib_int, ← ha', ← hb', hp]; lib_int
  have e2 := cancel_int (natCast_ne (Nat.lt_trans Nat.zero_lt_one hp1)) e
  have h1 : p ∣ 1 := idv_natAbs ⟨_, e2⟩
  have := LibGcd.dvd_one' h1
  rw [this] at hp1; exact Nat.lt_irrefl 1 hp1

include hp hp1 hP h2 hk in
theorem a_ndvd : ¬ IDv (p : Int) a := fun ha => by
  have h6b : IDv (p : Int) (2 * k * (b * b)) := idv_eq (idv_lin (idv_self (p : Int)) ha 1 (-a)) (by rw [← hp]; unfold gd1; lib_int)
  have hb := b_ndvd hp hp1 hP
  exact twok_ndvd hP h2 hk (fun hbb => hb ((euclid_int hP hbb).elim id id)) h6b

def A11 (k a b : Int) (x y : Int) : Int × Int := (x * a - 2 * k * (y * b), x * b + y * a)
def B11 (k a b : Int) (x y : Int) : Int × Int := (x * a + 2 * k * (y * b), y * a - x * b)

include hp hp1 hP h2 hk hb1 hb2 in
def pairA11 : FPair (gd1 k) (gd1 k) p where
  A := A11 k a b
  B := B11 k a b
  A' := A11 k a (-b)
  B' := B11 k a (-b)
  hp1 := hp1
  hP := hP
  hFb := hb1
  hGb := hb1
  hFs := gd1_s k
  hGs := gd1_s k
  hFA := fun x y => by unfold A11; dsimp only; rw [← hp]; unfold gd1; lib_int
  hGB := fun x y => by unfold B11; dsimp only; rw [← hp]; unfold gd1; lib_int
  hBA1 := fun x y => by unfold A11 B11; dsimp only; rw [← hp]; unfold gd1; lib_int
  hBA2 := fun x y => by unfold A11 B11; dsimp only; rw [← hp]; unfold gd1; lib_int
  hAB1 := fun x y => by unfold A11 B11; dsimp only; rw [← hp]; unfold gd1; lib_int
  hAB2 := fun x y => by unfold A11 B11; dsimp only; rw [← hp]; unfold gd1; lib_int
  hA1 := fun k u v => by unfold A11; dsimp only; lib_int
  hA2 := fun k u v => by unfold A11; dsimp only; lib_int
  hFA' := fun x y => by unfold A11; dsimp only; rw [← hp]; unfold gd1; lib_int
  hGB' := fun x y => by unfold B11; dsimp only; rw [← hp]; unfold gd1; lib_int
  hBA1' := fun x y => by unfold A11 B11; dsimp only; rw [← hp]; unfold gd1; lib_int
  hBA2' := fun x y => by unfold A11 B11; dsimp only; rw [← hp]; unfold gd1; lib_int
  hAB1' := fun x y => by unfold A11 B11; dsimp only; rw [← hp]; unfold gd1; lib_int
  hAB2' := fun x y => by unfold A11 B11; dsimp only; rw [← hp]; unfold gd1; lib_int
  hA1' := fun k u v => by unfold A11; dsimp only; lib_int
  hA2' := fun k u v => by unfold A11; dsimp only; lib_int
  cover := fun x y hF => by
    have hp0 : 0 < p := Nat.lt_trans Nat.zero_lt_one hp1
    have hb := b_ndvd hp hp1 hP
    have prod : IDv (p : Int) ((y * a - x * b) * (y * a - x * -b)) :=
      idv_eq (idv_lin (idv_self (p : Int)) hF (y * y) (-(b * b))) (by rw [← hp]; unfold gd1; lib_int)
    cases euclid_int hP prod with
    | inl h' =>
      left
      have h1 : IDv (p : Int) (b * (x * a + 2 * k * (y * b))) :=
        idv_eq (idv_lin (idv_self (p : Int)) h' y (-a)) (by rw [← hp]; unfold gd1; lib_int)
      have h1' := (euclid_int hP h1).resolve_left hb
      show (dB p (x * a + 2 * k * (y * b)) && dB p (y * a - x * b)) = true
      rw [dB_t hp0 h1', dB_t hp0 h']; rfl
    | inr h' =>
      right
      have h1 : IDv (p : Int) (b * (x * a + 2 * k * (y * -b))) :=
        idv_eq (idv_lin (idv_self (p : Int)) h' (-y) a) (by rw [← hp]; unfold gd1; lib_int)
      have h1' := (euclid_int hP h1).resolve_left hb
      show (dB p (x * a + 2 * k * (y * -b)) && dB p (y * a - x * -b)) = true
      rw [dB_t hp0 h1', dB_t hp0 h']; rfl
  both := fun x y e1 e2 => by
    have ha := a_ndvd hp hp1 hP h2 hk
    obtain ⟨u1, u2⟩ := LibTwoSqPiQ.and_split e1
    obtain ⟨w1, w2⟩ := LibTwoSqPiQ.and_split e2
    have d1 := dB_true u1; have d2 := dB_true u2; have d3 := dB_true w1; have d4 := dB_true w2
    have hx : IDv (p : Int) (2 * a * x) := idv_eq (idv_lin d1 d3 1 1) (by unfold B11; dsimp only; lib_int)
    have hy : IDv (p : Int) (2 * a * y) := idv_eq (idv_lin d2 d4 1 1) (by unfold B11; dsimp only; lib_int)
    have h2a := two_ndvd hP h2 ha
    exact ⟨(euclid_int hP hx).resolve_left h2a, (euclid_int hP hy).resolve_left h2a⟩
  dvdb := fun x y hx hy => by
    have hp0 : 0 < p := Nat.lt_trans Nat.zero_lt_one hp1
    refine ⟨?_, ?_⟩
    · show (dB p (x * a + 2 * k * (y * b)) && dB p (y * a - x * b)) = true
      rw [dB_t hp0 (idv_eq (idv_lin hx hy a (2 * k * b)) (by lib_int)), dB_t hp0 (idv_eq (idv_lin hy hx a (-b)) (by lib_int))]; rfl
    · show (dB p (x * a + 2 * k * (y * -b)) && dB p (y * a - x * -b)) = true
      rw [dB_t hp0 (idv_eq (idv_lin hx hy a (-(2 * k * b))) (by lib_int)), dB_t hp0 (idv_eq (idv_lin hy hx a b) (by lib_int))]; rfl

def A22 (k a b : Int) (x y : Int) : Int × Int := (x * a - k * (y * b), y * a + 2 * (x * b))
def B22 (k a b : Int) (x y : Int) : Int × Int := (x * a + k * (y * b), y * a - 2 * (x * b))

include hp hp1 hP h2 hk hb1 hb2 in
def pairA22 : FPair (gd2 k) (gd2 k) p where
  A := A22 k a b
  B := B22 k a b
  A' := A22 k a (-b)
  B' := B22 k a (-b)
  hp1 := hp1
  hP := hP
  hFb := hb2
  hGb := hb2
  hFs := gd2_s k
  hGs := gd2_s k
  hFA := fun x y => by unfold A22; dsimp only; rw [← hp]; unfold gd1 gd2; lib_int
  hGB := fun x y => by unfold B22; dsimp only; rw [← hp]; unfold gd1 gd2; lib_int
  hBA1 := fun x y => by unfold A22 B22; dsimp only; rw [← hp]; unfold gd1; lib_int
  hBA2 := fun x y => by unfold A22 B22; dsimp only; rw [← hp]; unfold gd1; lib_int
  hAB1 := fun x y => by unfold A22 B22; dsimp only; rw [← hp]; unfold gd1; lib_int
  hAB2 := fun x y => by unfold A22 B22; dsimp only; rw [← hp]; unfold gd1; lib_int
  hA1 := fun k u v => by unfold A22; dsimp only; lib_int
  hA2 := fun k u v => by unfold A22; dsimp only; lib_int
  hFA' := fun x y => by unfold A22; dsimp only; rw [← hp]; unfold gd1 gd2; lib_int
  hGB' := fun x y => by unfold B22; dsimp only; rw [← hp]; unfold gd1 gd2; lib_int
  hBA1' := fun x y => by unfold A22 B22; dsimp only; rw [← hp]; unfold gd1; lib_int
  hBA2' := fun x y => by unfold A22 B22; dsimp only; rw [← hp]; unfold gd1; lib_int
  hAB1' := fun x y => by unfold A22 B22; dsimp only; rw [← hp]; unfold gd1; lib_int
  hAB2' := fun x y => by unfold A22 B22; dsimp only; rw [← hp]; unfold gd1; lib_int
  hA1' := fun k u v => by unfold A22; dsimp only; lib_int
  hA2' := fun k u v => by unfold A22; dsimp only; lib_int
  cover := fun x y hF => by
    have hp0 : 0 < p := Nat.lt_trans Nat.zero_lt_one hp1
    have hb := two_ndvd hP h2 (b_ndvd hp hp1 hP)
    have prod : IDv (p : Int) ((y * a - 2 * (x * b)) * (y * a - 2 * (x * -b))) :=
      idv_eq (idv_lin (idv_self (p : Int)) hF (y * y) (-(2 * (b * b)))) (by rw [← hp]; unfold gd1 gd2; lib_int)
    cases euclid_int hP prod with
    | inl h' =>
      left
      have h1 : IDv (p : Int) (2 * b * (x * a + k * (y * b))) :=
        idv_eq (idv_lin (idv_self (p : Int)) h' y (-a)) (by rw [← hp]; unfold gd1; lib_int)
      have h1' := (euclid_int hP h1).resolve_left hb
      show (dB p (x * a + k * (y * b)) && dB p (y * a - 2 * (x * b))) = true
      rw [dB_t hp0 h1', dB_t hp0 h']; rfl
    | inr h' =>
      right
      have h1 : IDv (p : Int) (2 * b * (x * a + k * (y * -b))) :=
        idv_eq (idv_lin (idv_self (p : Int)) h' (-y) a) (by rw [← hp]; unfold gd1; lib_int)
      have h1' := (euclid_int hP h1).resolve_left hb
      show (dB p (x * a + k * (y * -b)) && dB p (y * a - 2 * (x * -b))) = true
      rw [dB_t hp0 h1', dB_t hp0 h']; rfl
  both := fun x y e1 e2 => by
    have ha := a_ndvd hp hp1 hP h2 hk
    obtain ⟨u1, u2⟩ := LibTwoSqPiQ.and_split e1
    obtain ⟨w1, w2⟩ := LibTwoSqPiQ.and_split e2
    have d1 := dB_true u1; have d2 := dB_true u2; have d3 := dB_true w1; have d4 := dB_true w2
    have hx : IDv (p : Int) (2 * a * x) := idv_eq (idv_lin d1 d3 1 1) (by unfold B22; dsimp only; lib_int)
    have hy : IDv (p : Int) (2 * a * y) := idv_eq (idv_lin d2 d4 1 1) (by unfold B22; dsimp only; lib_int)
    have h2a := two_ndvd hP h2 ha
    exact ⟨(euclid_int hP hx).resolve_left h2a, (euclid_int hP hy).resolve_left h2a⟩
  dvdb := fun x y hx hy => by
    have hp0 : 0 < p := Nat.lt_trans Nat.zero_lt_one hp1
    refine ⟨?_, ?_⟩
    · show (dB p (x * a + k * (y * b)) && dB p (y * a - 2 * (x * b))) = true
      rw [dB_t hp0 (idv_eq (idv_lin hx hy a (k * b)) (by lib_int)),
        dB_t hp0 (idv_eq (idv_lin hy hx a (-(2 * b))) (by lib_int))]; rfl
    · show (dB p (x * a + k * (y * -b)) && dB p (y * a - 2 * (x * -b))) = true
      rw [dB_t hp0 (idv_eq (idv_lin hx hy a (-(k * b))) (by lib_int)),
        dB_t hp0 (idv_eq (idv_lin hy hx a (2 * b)) (by lib_int))]; rfl

end A

section B
variable {a b : Int} {p : Nat} (hp : gd2 k a b = (p : Int)) (hp1 : 1 < p) (hP : ∀ d, d ∣ p → d = 1 ∨ d = p)
  (h2 : ¬ p ∣ 2) (hk : ¬ IDv (p : Int) k)

include hp hp1 hP h2 in
theorem b_ndvd2 : ¬ IDv (p : Int) b := fun hb => by
  have h2a : IDv (p : Int) (2 * (a * a)) := idv_eq (idv_lin (idv_self (p : Int)) hb 1 (-(k * b))) (by rw [← hp]; unfold gd2; lib_int)
  have ha : IDv (p : Int) a := by
    cases euclid_int hP h2a with
    | inl h => exact absurd (idv_natAbs h) h2
    | inr h => exact (euclid_int hP h).elim id id
  obtain ⟨a', ha'⟩ := ha
  obtain ⟨b', hb'⟩ := hb
  have e : (p : Int) * 1 = (p : Int) * ((p : Int) * gd2 k a' b') := by
    rw [show (p : Int) * ((p : Int) * gd2 k a' b') = gd2 k ((p : Int) * a') ((p : Int) * b') by rw [gd2_s]; lib_int, ← ha', ← hb', hp]; lib_int
  have e2 := cancel_int (natCast_ne (Nat.lt_trans Nat.zero_lt_one hp1)) e
  have h1 : p ∣ 1 := idv_natAbs ⟨_, e2⟩
  have := LibGcd.dvd_one' h1
  rw [this] at hp1; exact Nat.lt_irrefl 1 hp1

/-- comp22(a, b, u, v) : g₂ → g₁ -/
def AB12 (k a b : Int) (u v : Int) : Int × Int := (2 * (a * u) - k * (b * v), a * v + b * u)
/-- ρ̄ · (x + y√−6) = 2U + V√−6 : g₁ → g₂ -/
def BB12 (k a b : Int) (x y : Int) : Int × Int := (a * x + k * (b * y), 2 * (a * y) - b * x)

include hp hp1 hP h2 hk hb1 hb2 in
def pairB12 : FPair (gd1 k) (gd2 k) p where
  A := AB12 k a b
  B := BB12 k a b
  A' := AB12 k a (-b)
  B' := BB12 k a (-b)
  hp1 := hp1
  hP := hP
  hFb := hb1
  hGb := hb2
  hFs := gd1_s k
  hGs := gd2_s k
  hFA := fun x y => by unfold AB12; dsimp only; rw [← hp]; unfold gd1 gd2; lib_int
  hGB := fun x y => by unfold BB12; dsimp only; rw [← hp]; unfold gd1 gd2; lib_int
  hBA1 := fun x y => by unfold AB12 BB12; dsimp only; rw [← hp]; unfold gd2; lib_int
  hBA2 := fun x y => by unfold AB12 BB12; dsimp only; rw [← hp]; unfold gd2; lib_int
  hAB1 := fun x y => by unfold AB12 BB12; dsimp only; rw [← hp]; unfold gd2; lib_int
  hAB2 := fun x y => by unfold AB12 BB12; dsimp only; rw [← hp]; unfold gd2; lib_int
  hA1 := fun k u v => by unfold AB12; dsimp only; lib_int
  hA2 := fun k u v => by unfold AB12; dsimp only; lib_int
  hFA' := fun x y => by unfold AB12; dsimp only; rw [← hp]; unfold gd1 gd2; lib_int
  hGB' := fun x y => by unfold BB12; dsimp only; rw [← hp]; unfold gd1 gd2; lib_int
  hBA1' := fun x y => by unfold AB12 BB12; dsimp only; rw [← hp]; unfold gd2; lib_int
  hBA2' := fun x y => by unfold AB12 BB12; dsimp only; rw [← hp]; unfold gd2; lib_int
  hAB1' := fun x y => by unfold AB12 BB12; dsimp only; rw [← hp]; unfold gd2; lib_int
  hAB2' := fun x y => by unfold AB12 BB12; dsimp only; rw [← hp]; unfold gd2; lib_int
  hA1' := fun k u v => by unfold AB12; dsimp only; lib_int
  hA2' := fun k u v => by unfold AB12; dsimp only; lib_int
  cover := fun x y hF => by
    have hp0 : 0 < p := Nat.lt_trans Nat.zero_lt_one hp1
    have hb := b_ndvd2 hp hp1 hP h2
    have prod : IDv (p : Int) ((2 * (a * y) - b * x) * (2 * (a * y) - -b * x)) :=
      idv_eq (idv_lin (idv_self (p : Int)) hF (2 * (y * y)) (-(b * b))) (by rw [← hp]; unfold gd1 gd2; lib_int)
    cases euclid_int hP prod with
    | inl h' =>
      left
      have h1 : IDv (p : Int) (b * (a * x + k * (b * y))) :=
        idv_eq (idv_lin (idv_self (p : Int)) h' y (-a)) (by rw [← hp]; unfold gd2; lib_int)
      have h1' := (euclid_int hP h1).resolve_left hb
      show (dB p (a * x + k * (b * y)) && dB p (2 * (a * y) - b * x)) = true
      rw [dB_t hp0 h1', dB_t hp0 h']; rfl
    | inr h' =>
      right
      have h1 : IDv (p : Int) (b * (a * x + k * (-b * y))) :=
        idv_eq (idv_lin (idv_self (p : Int)) h' (-y) a) (by rw [← hp]; unfold gd2; lib_int)
      have h1' := (euclid_int hP h1).resolve_left hb
      show (dB p (a * x + k * (-b * y)) && dB p (2 * (a * y) - -b * x)) = true
      rw [dB_t hp0 h1', dB_t hp0 h']; rfl
  both := fun x y e1 e2 => by
    have hb := b_ndvd2 hp hp1 hP h2
    obtain ⟨u1, u2⟩ := LibTwoSqPiQ.and_split e1
    obtain ⟨w1, w2⟩ := LibTwoSqPiQ.and_split e2
    have d1 := dB_true u1; have d2 := dB_true u2; have d3 := dB_true w1; have d4 := dB_true w2
    have hx : IDv (p : Int) (2 * (b * x)) := idv_eq (idv_lin d4 d2 1 (-1)) (by unfold BB12; dsimp only; lib_int)
    have hy : IDv (p : Int) (2 * k * (b * y)) := idv_eq (idv_lin d1 d3 1 (-1)) (by unfold BB12; dsimp only; lib_int)
    exact ⟨(euclid_int hP (of_two hP h2 hx)).resolve_left hb, (euclid_int hP (of_twok hP h2 hk hy)).resolve_left hb⟩
  dvdb := fun x y hx hy => by
    have hp0 : 0 < p := Nat.lt_trans Nat.zero_lt_one hp1
    refine ⟨?_, ?_⟩
    · show (dB p (a * x + k * (b * y)) && dB p (2 * (a * y) - b * x)) = true
      rw [dB_t hp0 (idv_eq (idv_lin hx hy a (k * b)) (by lib_int)),
        dB_t hp0 (idv_eq (idv_lin hy hx (2 * a) (-b)) (by lib_int))]; rfl
    · show (dB p (a * x + k * (-b * y)) && dB p (2 * (a * y) - -b * x)) = true
      rw [dB_t hp0 (idv_eq (idv_lin hx hy a (-(k * b))) (by lib_int)),
        dB_t hp0 (idv_eq (idv_lin hy hx (2 * a) b) (by lib_int))]; rfl

/-- ρ · (x + y√−6) = 2U + V√−6 : g₁ → g₂ -/
def AB21 (k a b : Int) (x y : Int) : Int × Int := (a * x - k * (b * y), 2 * (a * y) + b * x)
/-- ρ̄ · (2u + v√−6) / 2 : g₂ → g₁ -/
def BB21 (k a b : Int) (u v : Int) : Int × Int := (2 * (a * u) + k * (b * v), a * v - b * u)

include hp hp1 hP h2 hk hb1 hb2 in
def pairB21 : FPair (gd2 k) (gd1 k) p where
  A := AB21 k a b
  B := BB21 k a b
  A' := AB21 k a (-b)
  B' := BB21 k a (-b)
  hp1 := hp1
  hP := hP
  hFb := hb2
  hGb := hb1
  hFs := gd2_s k
  hGs := gd1_s k
  hFA := fun x y => by unfold AB21; dsimp only; rw [← hp]; unfold gd1 gd2; lib_int
  hGB := fun x y => by unfold BB21; dsimp only; rw [← hp]; unfold gd1 gd2; lib_int
  hBA1 := fun x y => by unfold AB21 BB21; dsimp only; rw [← hp]; unfold gd2; lib_int
  hBA2 := fun x y => by unfold AB21 BB21; dsimp only; rw [← hp]; unfold gd2; lib_int
  hAB1 := fun x y => by unfold AB21 BB21; dsimp only; rw [← hp]; unfold gd2; lib_int
  hAB2 := fun x y => by unfold AB21 BB21; dsimp only; rw [← hp]; unfold gd2; lib_int
  hA1 := fun k u v => by unfold AB21; dsimp only; lib_int
  hA2 := fun k u v => by unfold AB21; dsimp only; lib_int
  hFA' := fun x y => by unfold AB21; dsimp only; rw [← hp]; unfold gd1 gd2; lib_int
  hGB' := fun x y => by unfold BB21; dsimp only; rw [← hp]; unfold gd1 gd2; lib_int
  hBA1' := fun x y => by unfold AB21 BB21; dsimp only; rw [← hp]; unfold gd2; lib_int
  hBA2' := fun x y => by unfold AB21 BB21; dsimp only; rw [← hp]; unfold gd2; lib_int
  hAB1' := fun x y => by unfold AB21 BB21; dsimp only; rw [← hp]; unfold gd2; lib_int
  hAB2' := fun x y => by unfold AB21 BB21; dsimp only; rw [← hp]; unfold gd2; lib_int
  hA1' := fun k u v => by unfold AB21; dsimp only; lib_int
  hA2' := fun k u v => by unfold AB21; dsimp only; lib_int
  cover := fun x y hF => by
    have hp0 : 0 < p := Nat.lt_trans Nat.zero_lt_one hp1
    have hb := b_ndvd2 hp hp1 hP h2
    have prod2 : IDv (p : Int) (2 * ((a * y - b * x) * (a * y - -b * x))) :=
      idv_eq (idv_lin (idv_self (p : Int)) hF (y * y) (-(b * b))) (by rw [← hp]; unfold gd2; lib_int)
    have prod := of_two hP h2 prod2
    cases euclid_int hP prod with
    | inl h' =>
      left
      have h1 : IDv (p : Int) (b * (2 * (a * x) + k * (b * y))) :=
        idv_eq (idv_lin (idv_self (p : Int)) h' y (-(2 * a))) (by rw [← hp]; unfold gd2; lib_int)
      have h1' := (euclid_int hP h1).resolve_left hb
      show (dB p (2 * (a * x) + k * (b * y)) && dB p (a * y - b * x)) = true
      rw [dB_t hp0 h1', dB_t hp0 h']; rfl
    | inr h' =>
      right
      have h1 : IDv (p : Int) (b * (2 * (a * x) + k * (-b * y))) :=
        idv_eq (idv_lin (idv_self (p : Int)) h' (-y) (2 * a)) (by rw [← hp]; unfold gd2; lib_int)
      have h1' := (euclid_int hP h1).resolve_left hb
      show (dB p (2 * (a * x) + k * (-b * y)) && dB p (a * y - -b * x)) = true
      rw [dB_t hp0 h1', dB_t hp0 h']; rfl
  both := fun x y e1 e2 => by
    have hb := b_ndvd2 hp hp1 hP h2
    obtain ⟨u1, u2⟩ := LibTwoSqPiQ.and_split e1
    obtain ⟨w1, w2⟩ := LibTwoSqPiQ.and_split e2
    have d1 := dB_true u1; have d2 := dB_true u2; have d3 := dB_true w1; have d4 := dB_true w2
    have hx : IDv (p : Int) (2 * (b * x)) := idv_eq (idv_lin d4 d2 1 (-1)) (by unfold BB21; dsimp only; lib_int)
    have hy : IDv (p : Int) (2 * k * (b * y)) := idv_eq (idv_lin d1 d3 1 (-1)) (by unfold BB21; dsimp only; lib_int)
    exact ⟨(euclid_int hP (of_two hP h2 hx)).resolve_left hb, (euclid_int hP (of_twok hP h2 hk hy)).resolve_left hb⟩
  dvdb := fun x y hx hy => by
    have hp0 : 0 < p := Nat.lt_trans Nat.zero_lt_one hp1
    refine ⟨?_, ?_⟩
    · show (dB p (2 * (a * x) + k * (b * y)) && dB p (a * y - b * x)) = true
      rw [dB_t hp0 (idv_eq (idv_lin hx hy (2 * a) (k * b)) (by lib_int)),
        dB_t hp0 (idv_eq (idv_lin hy hx a (-b)) (by lib_int))]; rfl
    · show (dB p (2 * (a * x) + k * (-b * y)) && dB p (a * y - -b * x)) = true
      rw [dB_t hp0 (idv_eq (idv_lin hx hy (2 * a) (-(k * b))) (by lib_int)),
        dB_t hp0 (idv_eq (idv_lin hy hx a b) (by lib_int))]; rfl

end B
end

end LibPairDiag

#print axioms LibPairDiag.gd1_bound
#print axioms LibPairDiag.gd2_bound
#print axioms LibPairDiag.pairA11
#print axioms LibPairDiag.pairA22
#print axioms LibPairDiag.pairB12
#print axioms LibPairDiag.pairB21

#print axioms LibPairDiag.gd1_s
#print axioms LibPairDiag.gd2_s
#print axioms LibPairDiag.dB_t
#print axioms LibPairDiag.two_ndvd
#print axioms LibPairDiag.k_ndvd
#print axioms LibPairDiag.twok_ndvd
#print axioms LibPairDiag.of_two
#print axioms LibPairDiag.of_twok
#print axioms LibPairDiag.b_ndvd
#print axioms LibPairDiag.a_ndvd
#print axioms LibPairDiag.b_ndvd2
