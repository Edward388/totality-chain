/-
  lib/Pair23A.lean — T46 shared library (G1577b, discriminant −23): the FPair packages at a principal prime
  p = f₀(a, b) (π = a + bω, ω² = ω − 6), for f₀ = x² + xy + 6y² and f₁ = 2x² + xy + 3y² (lattice 𝔞 = (2, ω)).

    P0, Q0       multiplication by π, π̄ on O = ℤ[ω]:  (ax − 6by, ay + bx + by),  ((a+b)x + 6by, ay − bx)
    P1, Q1       multiplication by π, π̄ on 𝔞 in the basis (2, ω):  (ax − 3by, ay + 2bx + by),  ((a+b)x + 3by, ay − 2bx)
    pair00       FPair f₀ f₀ p
    pair11       FPair f₁ f₁ p
  (p ≠ 2, 3: 2 and 3 are not principal;  p ≠ 23 for the "both" step.)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.Split23
import lib.FormRel3
import lib.PairSymA

namespace LibPair23A
open LibMod LibGcd LibIntBox LibNormPiA LibNormPiC LibFormCount LibFormRel LibSplit23

def P0 (a b : Int) (x y : Int) : Int × Int := (a * x - 6 * (b * y), a * y + b * x + b * y)
def Q0 (a b : Int) (x y : Int) : Int × Int := ((a + b) * x + 6 * (b * y), a * y - b * x)
def P1 (a b : Int) (x y : Int) : Int × Int := (a * x - 3 * (b * y), a * y + 2 * (b * x) + b * y)
def Q1 (a b : Int) (x y : Int) : Int × Int := ((a + b) * x + 3 * (b * y), a * y - 2 * (b * x))

theorem f0_s (k a b : Int) : f0 (k * a) (k * b) = k * k * f0 a b := by unfold f0; lib_int
theorem f1_s (k a b : Int) : f1 (k * a) (k * b) = k * k * f1 a b := by unfold f1; lib_int

theorem f0_bound (m : Nat) (x y : Int) (h : f0 x y = (m : Int)) : x.natAbs ≤ m ∧ y.natAbs ≤ m := by
  have i1 : ((2 * m : Nat) : Int) = ((x.natAbs * x.natAbs + y.natAbs * y.natAbs + ((x + y).natAbs * (x + y).natAbs
      + 10 * (y.natAbs * y.natAbs))  : Nat) : Int) := by
    show 2 * (m : Int) = ((x.natAbs * x.natAbs : Nat) : Int) + ((y.natAbs * y.natAbs : Nat) : Int)
      + (((x + y).natAbs * (x + y).natAbs : Nat) + 10 * ((y.natAbs * y.natAbs : Nat) : Int))
    rw [← sq_natAbs, ← sq_natAbs, ← sq_natAbs, ← h]; unfold f0; lib_int
  have n1 := Int.ofNat.inj i1
  refine ⟨LibPairSymA.key2 ?_, LibPairSymA.key2 ?_⟩
  · rw [n1]; exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
  · rw [n1]; exact Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)

theorem f1_bound (m : Nat) (x y : Int) (h : f1 x y = (m : Int)) : x.natAbs ≤ m ∧ y.natAbs ≤ m := by
  have i1 : ((2 * m : Nat) : Int) = ((3 * (x.natAbs * x.natAbs) + 5 * (y.natAbs * y.natAbs) + (x + y).natAbs * (x + y).natAbs : Nat) : Int) := by
    show 2 * (m : Int) = 3 * ((x.natAbs * x.natAbs : Nat) : Int) + 5 * ((y.natAbs * y.natAbs : Nat) : Int) + ((x + y).natAbs * (x + y).natAbs : Nat)
    rw [← sq_natAbs, ← sq_natAbs, ← sq_natAbs, ← h]; unfold f1; lib_int
  have n1 := Int.ofNat.inj i1
  refine ⟨LibPairSymA.key2 ?_, LibPairSymA.key2 ?_⟩
  · rw [n1]; exact Nat.le_trans (Nat.le_trans (Nat.le_mul_of_pos_left _ (by decide)) (Nat.le_add_right _ _)) (Nat.le_add_right _ _)
  · rw [n1]; exact Nat.le_trans (Nat.le_trans (Nat.le_mul_of_pos_left _ (by decide)) (Nat.le_add_left _ _)) (Nat.le_add_right _ _)

theorem dB_t {p : Nat} {x : Int} (hp0 : 0 < p) (h : IDv (p : Int) x) : dB p x = true := dB_of hp0 h

section
variable {a b : Int} {p : Nat} (hp : f0 a b = (p : Int)) (hp1 : 1 < p) (hP : ∀ d, d ∣ p → d = 1 ∨ d = p)
  (h23 : ¬ IDv (p : Int) 23)

include hp hp1 in
theorem ab_both : IDv (p : Int) a → IDv (p : Int) b → False := fun ⟨u, hu⟩ ⟨v, hv⟩ => by
  have e : (p : Int) * 1 = (p : Int) * ((p : Int) * f0 u v) := by
    rw [show (p : Int) * ((p : Int) * f0 u v) = f0 ((p : Int) * u) ((p : Int) * v) by rw [f0_s]; lib_int, ← hu, ← hv, hp]; lib_int
  have e2 := cancel_int (natCast_ne (Nat.lt_trans Nat.zero_lt_one hp1)) e
  have := LibGcd.dvd_one' (idv_natAbs ⟨_, e2⟩)
  rw [this] at hp1; exact Nat.lt_irrefl 1 hp1

theorem sq_ne (k : Nat) (hk : k = 2 ∨ k = 3) : ∀ n : Nat, n * n ≠ k
  | 0 => fun e => by cases hk with | inl h => rw [h] at e; exact Nat.noConfusion e | inr h => rw [h] at e; exact Nat.noConfusion e
  | 1 => fun e => by cases hk with | inl h => rw [h] at e; exact absurd e (by decide) | inr h => rw [h] at e; exact absurd e (by decide)
  | n + 2 => fun e => by
    have h4 : 4 ≤ (n + 2) * (n + 2) := Nat.mul_le_mul (Nat.le_add_left 2 n) (Nat.le_add_left 2 n)
    rw [e] at h4
    cases hk with
    | inl h => rw [h] at h4; exact absurd h4 (by decide)
    | inr h => rw [h] at h4; exact absurd h4 (by decide)

/-- 2 and 3 are not values of f₀ -/
theorem not23 (k : Nat) (hk : k = 2 ∨ k = 3) {x y : Int} (h : f0 x y = (k : Int)) : False := by
  have i4 : ((4 * k : Nat) : Int) = (((2 * x + y).natAbs * (2 * x + y).natAbs + 23 * (y.natAbs * y.natAbs) : Nat) : Int) := by
    show 4 * (k : Int) = (((2 * x + y).natAbs * (2 * x + y).natAbs : Nat) : Int) + 23 * ((y.natAbs * y.natAbs : Nat) : Int)
    rw [← sq_natAbs, ← sq_natAbs, ← h]; unfold f0; lib_int
  have n4 := Int.ofNat.inj i4
  have hk12 : 4 * k ≤ 12 := by cases hk with | inl e => rw [e]; decide | inr e => rw [e]; decide
  have hy : y.natAbs * y.natAbs = 0 := by
    cases e : y.natAbs * y.natAbs with
    | zero => rfl
    | succ w =>
      exfalso
      have : 23 ≤ 4 * k := by
        rw [n4, e]; exact Nat.le_trans (Nat.le_mul_of_pos_right 23 (Nat.succ_pos w)) (Nat.le_add_left _ _)
      exact absurd (Nat.le_trans this hk12) (by decide)
  have y0 := LibSplit11.natAbs_zero (LibTwoSqUniq.zero_of_sq _ hy)
  rw [y0] at h
  have hx : ((x.natAbs * x.natAbs : Nat) : Int) = (k : Int) := by rw [← sq_natAbs, ← h]; unfold f0; lib_int
  exact sq_ne k hk _ (Int.ofNat.inj hx)

include hp hp1 hP in
theorem six_ndvd : ¬ IDv (p : Int) 6 := fun h6 => by
  have hd : p ∣ 6 := idv_natAbs h6
  have h23 : p ∣ 2 ∨ p ∣ 3 := by
    cases euclid_int hP (show IDv (p : Int) (2 * 3) from h6) with
    | inl h => exact Or.inl (idv_natAbs h)
    | inr h => exact Or.inr (idv_natAbs h)
  cases h23 with
  | inl h =>
    cases LibSplit23.P2.2 p h with
    | inl e => rw [e] at hp1; exact Nat.lt_irrefl 1 hp1
    | inr e => exact not23 p (Or.inl e) hp
  | inr h =>
    cases LibSplit23.P3.2 p h with
    | inl e => rw [e] at hp1; exact Nat.lt_irrefl 1 hp1
    | inr e => exact not23 p (Or.inr e) hp

include hp hp1 hP in
theorem b_ndvd : ¬ IDv (p : Int) b := fun hb => by
  have ha2 : IDv (p : Int) (a * a) := idv_eq (idv_lin (idv_self (p : Int)) hb 1 (-(a + 6 * b))) (by rw [← hp]; unfold f0; lib_int)
  exact ab_both hp hp1 ((euclid_int hP ha2).elim id id) hb

include hp hp1 hP in
theorem a_ndvd : ¬ IDv (p : Int) a := fun ha => by
  have h6 : IDv (p : Int) (6 * (b * b)) := idv_eq (idv_lin (idv_self (p : Int)) ha 1 (-(a + b))) (by rw [← hp]; unfold f0; lib_int)
  cases euclid_int hP h6 with
  | inl h => exact six_ndvd hp hp1 hP h
  | inr h => exact b_ndvd hp hp1 hP ((euclid_int hP h).elim id id)

include hp hp1 hP h23 in
theorem s_ndvd : ¬ IDv (p : Int) (2 * a + b) := fun hs => by
  have h1 : IDv (p : Int) (23 * (b * b)) := idv_eq (idv_lin (idv_self (p : Int)) (idv_mul_l (2 * a + b) hs) 4 (-1)) (by rw [← hp]; unfold f0; lib_int)
  cases euclid_int hP h1 with
  | inl h => exact h23 h
  | inr h => exact b_ndvd hp hp1 hP ((euclid_int hP h).elim id id)

include hp hp1 hP h23 in
/-- **Principal prime, f₀ → f₀.** -/
def pair00 : FPair f0 f0 p where
  A := P0 a b
  B := Q0 a b
  A' := Q0 a b
  B' := P0 a b
  hp1 := hp1
  hP := hP
  hFb := f0_bound
  hGb := f0_bound
  hFs := f0_s
  hGs := f0_s
  hFA := fun x y => by unfold P0; dsimp only; rw [← hp]; unfold f0; lib_int
  hGB := fun x y => by unfold Q0; dsimp only; rw [← hp]; unfold f0; lib_int
  hBA1 := fun x y => by unfold P0 Q0; dsimp only; rw [← hp]; unfold f0; lib_int
  hBA2 := fun x y => by unfold P0 Q0; dsimp only; rw [← hp]; unfold f0; lib_int
  hAB1 := fun x y => by unfold P0 Q0; dsimp only; rw [← hp]; unfold f0; lib_int
  hAB2 := fun x y => by unfold P0 Q0; dsimp only; rw [← hp]; unfold f0; lib_int
  hA1 := fun k u v => by unfold P0; dsimp only; lib_int
  hA2 := fun k u v => by unfold P0; dsimp only; lib_int
  hFA' := fun x y => by unfold Q0; dsimp only; rw [← hp]; unfold f0; lib_int
  hGB' := fun x y => by unfold P0; dsimp only; rw [← hp]; unfold f0; lib_int
  hBA1' := fun x y => by unfold P0 Q0; dsimp only; rw [← hp]; unfold f0; lib_int
  hBA2' := fun x y => by unfold P0 Q0; dsimp only; rw [← hp]; unfold f0; lib_int
  hAB1' := fun x y => by unfold P0 Q0; dsimp only; rw [← hp]; unfold f0; lib_int
  hAB2' := fun x y => by unfold P0 Q0; dsimp only; rw [← hp]; unfold f0; lib_int
  hA1' := fun k u v => by unfold Q0; dsimp only; lib_int
  hA2' := fun k u v => by unfold Q0; dsimp only; lib_int
  cover := fun x y hF => by
    have hp0 : 0 < p := Nat.lt_trans Nat.zero_lt_one hp1
    have ha := a_ndvd hp hp1 hP
    have prod : IDv (p : Int) ((a * x - 6 * (b * y)) * (a * y - b * x)) :=
      idv_eq (idv_lin (idv_self (p : Int)) hF (x * y) (-(a * b))) (by rw [← hp]; unfold f0; lib_int)
    cases euclid_int hP prod with
    | inl h' =>
      right
      have h1 : IDv (p : Int) (a * (a * y + b * x + b * y)) :=
        idv_eq (idv_lin (idv_self (p : Int)) h' y b) (by rw [← hp]; unfold f0; lib_int)
      have h1' := (euclid_int hP h1).resolve_left ha
      show (dB p (a * x - 6 * (b * y)) && dB p (a * y + b * x + b * y)) = true
      rw [dB_t hp0 h', dB_t hp0 h1']; rfl
    | inr h' =>
      left
      have h1 : IDv (p : Int) (a * ((a + b) * x + 6 * (b * y))) :=
        idv_eq (idv_lin (idv_self (p : Int)) h' x (6 * b)) (by rw [← hp]; unfold f0; lib_int)
      have h1' := (euclid_int hP h1).resolve_left ha
      show (dB p ((a + b) * x + 6 * (b * y)) && dB p (a * y - b * x)) = true
      rw [dB_t hp0 h1', dB_t hp0 h']; rfl
  both := fun x y e1 e2 => by
    have hs := s_ndvd hp hp1 hP h23
    obtain ⟨u1, u2⟩ := LibTwoSqPiQ.and_split e1
    obtain ⟨w1, w2⟩ := LibTwoSqPiQ.and_split e2
    have d1 := dB_true u1; have d2 := dB_true u2; have d3 := dB_true w1; have d4 := dB_true w2
    have hx : IDv (p : Int) ((2 * a + b) * x) := idv_eq (idv_lin d1 d3 1 1) (by unfold P0 Q0; dsimp only; lib_int)
    have hy : IDv (p : Int) ((2 * a + b) * y) := idv_eq (idv_lin d2 d4 1 1) (by unfold P0 Q0; dsimp only; lib_int)
    exact ⟨(euclid_int hP hx).resolve_left hs, (euclid_int hP hy).resolve_left hs⟩
  dvdb := fun x y hx hy => by
    have hp0 : 0 < p := Nat.lt_trans Nat.zero_lt_one hp1
    refine ⟨?_, ?_⟩
    · show (dB p ((a + b) * x + 6 * (b * y)) && dB p (a * y - b * x)) = true
      rw [dB_t hp0 (idv_eq (idv_lin hx hy (a + b) (6 * b)) (by lib_int)), dB_t hp0 (idv_eq (idv_lin hy hx a (-b)) (by lib_int))]; rfl
    · show (dB p (a * x - 6 * (b * y)) && dB p (a * y + b * x + b * y)) = true
      rw [dB_t hp0 (idv_eq (idv_lin hx hy a (-(6 * b))) (by lib_int)), dB_t hp0 (idv_eq (idv_lin hy hx (a + b) b) (by lib_int))]; rfl


include hp hp1 hP h23 in
/-- **Principal prime, f₁ → f₁.** -/
def pair11 : FPair f1 f1 p where
  A := P1 a b
  B := Q1 a b
  A' := Q1 a b
  B' := P1 a b
  hp1 := hp1
  hP := hP
  hFb := f1_bound
  hGb := f1_bound
  hFs := f1_s
  hGs := f1_s
  hFA := fun x y => by unfold P1; dsimp only; rw [← hp]; unfold f0; (try unfold f1); lib_int
  hGB := fun x y => by unfold Q1; dsimp only; rw [← hp]; unfold f0; (try unfold f1); lib_int
  hBA1 := fun x y => by unfold P1 Q1; dsimp only; rw [← hp]; unfold f0; (try unfold f1); lib_int
  hBA2 := fun x y => by unfold P1 Q1; dsimp only; rw [← hp]; unfold f0; (try unfold f1); lib_int
  hAB1 := fun x y => by unfold P1 Q1; dsimp only; rw [← hp]; unfold f0; (try unfold f1); lib_int
  hAB2 := fun x y => by unfold P1 Q1; dsimp only; rw [← hp]; unfold f0; (try unfold f1); lib_int
  hA1 := fun k u v => by unfold P1; dsimp only; lib_int
  hA2 := fun k u v => by unfold P1; dsimp only; lib_int
  hFA' := fun x y => by unfold Q1; dsimp only; rw [← hp]; unfold f0; (try unfold f1); lib_int
  hGB' := fun x y => by unfold P1; dsimp only; rw [← hp]; unfold f0; (try unfold f1); lib_int
  hBA1' := fun x y => by unfold P1 Q1; dsimp only; rw [← hp]; unfold f0; (try unfold f1); lib_int
  hBA2' := fun x y => by unfold P1 Q1; dsimp only; rw [← hp]; unfold f0; (try unfold f1); lib_int
  hAB1' := fun x y => by unfold P1 Q1; dsimp only; rw [← hp]; unfold f0; (try unfold f1); lib_int
  hAB2' := fun x y => by unfold P1 Q1; dsimp only; rw [← hp]; unfold f0; (try unfold f1); lib_int
  hA1' := fun k u v => by unfold Q1; dsimp only; lib_int
  hA2' := fun k u v => by unfold Q1; dsimp only; lib_int
  cover := fun x y hF => by
    have hp0 : 0 < p := Nat.lt_trans Nat.zero_lt_one hp1
    have ha := a_ndvd hp hp1 hP
    have prod : IDv (p : Int) ((a * x - 3 * (b * y)) * (a * y - 2 * (b * x))) :=
      idv_eq (idv_lin (idv_self (p : Int)) hF (x * y) (-(a * b))) (by rw [← hp]; unfold f0; (try unfold f1); lib_int)
    cases euclid_int hP prod with
    | inl h' =>
      right
      have h1 : IDv (p : Int) (a * (a * y + 2 * (b * x) + b * y)) :=
        idv_eq (idv_lin (idv_self (p : Int)) h' y (2 * b)) (by rw [← hp]; unfold f0; (try unfold f1); lib_int)
      have h1' := (euclid_int hP h1).resolve_left ha
      show (dB p (a * x - 3 * (b * y)) && dB p (a * y + 2 * (b * x) + b * y)) = true
      rw [dB_t hp0 h', dB_t hp0 h1']; rfl
    | inr h' =>
      left
      have h1 : IDv (p : Int) (a * ((a + b) * x + 3 * (b * y))) :=
        idv_eq (idv_lin (idv_self (p : Int)) h' x (3 * b)) (by rw [← hp]; unfold f0; (try unfold f1); lib_int)
      have h1' := (euclid_int hP h1).resolve_left ha
      show (dB p ((a + b) * x + 3 * (b * y)) && dB p (a * y - 2 * (b * x))) = true
      rw [dB_t hp0 h1', dB_t hp0 h']; rfl
  both := fun x y e1 e2 => by
    have hs := s_ndvd hp hp1 hP h23
    obtain ⟨u1, u2⟩ := LibTwoSqPiQ.and_split e1
    obtain ⟨w1, w2⟩ := LibTwoSqPiQ.and_split e2
    have d1 := dB_true u1; have d2 := dB_true u2; have d3 := dB_true w1; have d4 := dB_true w2
    have hx : IDv (p : Int) ((2 * a + b) * x) := idv_eq (idv_lin d1 d3 1 1) (by unfold P1 Q1; dsimp only; lib_int)
    have hy : IDv (p : Int) ((2 * a + b) * y) := idv_eq (idv_lin d2 d4 1 1) (by unfold P1 Q1; dsimp only; lib_int)
    exact ⟨(euclid_int hP hx).resolve_left hs, (euclid_int hP hy).resolve_left hs⟩
  dvdb := fun x y hx hy => by
    have hp0 : 0 < p := Nat.lt_trans Nat.zero_lt_one hp1
    refine ⟨?_, ?_⟩
    · show (dB p ((a + b) * x + 3 * (b * y)) && dB p (a * y - 2 * (b * x))) = true
      rw [dB_t hp0 (idv_eq (idv_lin hx hy (a + b) (3 * b)) (by lib_int)), dB_t hp0 (idv_eq (idv_lin hy hx a (-(2 * b))) (by lib_int))]; rfl
    · show (dB p (a * x - 3 * (b * y)) && dB p (a * y + 2 * (b * x) + b * y)) = true
      rw [dB_t hp0 (idv_eq (idv_lin hx hy a (-(3 * b))) (by lib_int)), dB_t hp0 (idv_eq (idv_lin hy hx (a + b) (2 * b)) (by lib_int))]; rfl

end

end LibPair23A

#print axioms LibPair23A.f0_bound
#print axioms LibPair23A.f1_bound
#print axioms LibPair23A.not23
#print axioms LibPair23A.a_ndvd
#print axioms LibPair23A.pair00
#print axioms LibPair23A.pair11

#print axioms LibPair23A.f0_s
#print axioms LibPair23A.f1_s
#print axioms LibPair23A.dB_t
#print axioms LibPair23A.ab_both
#print axioms LibPair23A.sq_ne
#print axioms LibPair23A.six_ndvd
#print axioms LibPair23A.b_ndvd
#print axioms LibPair23A.s_ndvd
