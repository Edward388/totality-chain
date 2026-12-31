/-
  lib/PairSymA.lean — T46 shared library (G1562a): the genus pair of discriminant 1 − 4q² for every q = qN + 1,

      f₁ = x² + xy + q²y²  (principal, ω² = ω − q²),     f₂ = qx² + xy + qy²  (the ideal I = (q, ω), β = qu + vω),

  and the split-prime packages at p = f₁(a, b) (π = a + bω), generalising Pair15A (q = 2).

    f1q_bound, f2q_bound   f(x, y) = m ⇒ |x|, |y| ≤ m          (2f₁, 2f₂ ≥ x² + y²)
    s_ndvd                 p ∤ 2a + b                          ((2a + b)² + (2q − 1)(2q + 1)b² = 4p)
    pairA11                FPair f₁ f₁ p   (A = π·, B = π̄·, π̄ = (a + b) − bω)
    pairA22                FPair f₂ f₂ p   (A = π·β, B = π̄·β on I)
  Hypotheses on p: prime, p ∤ q, p ∤ 2q − 1, p ∤ 2q + 1.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.FormRel

namespace LibPairSymA
open LibMod LibGcd LibIntBox LibNormPiA LibNormPiC LibFormCount LibFormRel

def Qc (qN : Nat) : Int := ((qN + 1 : Nat) : Int)

def f1q (q : Int) (x y : Int) : Int := x * x + x * y + q * q * (y * y)
def f2q (q : Int) (x y : Int) : Int := q * (x * x) + x * y + q * (y * y)

theorem key2 {X m : Nat} (h : X * X ≤ 2 * m) : X ≤ m := by
  cases Nat.lt_or_ge m X with
  | inr h' => exact h'
  | inl h' =>
    exfalso
    have s1 : (m + 1) * (m + 1) ≤ 2 * m := Nat.le_trans (Nat.mul_le_mul h' h') h
    rw [show (m + 1) * (m + 1) = 2 * m + (m * m + 1) by lib_nat] at s1
    exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.zero_lt_succ _)) s1)

section
variable (qN : Nat)

theorem f1q_bound (m : Nat) (x y : Int) (h : f1q (Qc qN) x y = (m : Int)) : x.natAbs ≤ m ∧ y.natAbs ≤ m := by
  have i1 : ((2 * m : Nat) : Int) = ((x.natAbs * x.natAbs + y.natAbs * y.natAbs + ((x + y).natAbs * (x + y).natAbs
      + 2 * ((qN * qN + 2 * qN) * (y.natAbs * y.natAbs)))  : Nat) : Int) := by
    show 2 * (m : Int) = ((x.natAbs * x.natAbs : Nat) : Int) + ((y.natAbs * y.natAbs : Nat) : Int)
      + (((x + y).natAbs * (x + y).natAbs : Nat) + 2 * (((qN : Int) * (qN : Int) + 2 * (qN : Int)) * ((y.natAbs * y.natAbs : Nat) : Int)))
    rw [← sq_natAbs, ← sq_natAbs, ← sq_natAbs, ← h]; unfold f1q Qc
    rw [show ((qN + 1 : Nat) : Int) = (qN : Int) + 1 from rfl]; lib_int
  have n1 := Int.ofNat.inj i1
  refine ⟨key2 ?_, key2 ?_⟩
  · rw [n1]; exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
  · rw [n1]; exact Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)

theorem f2q_bound (m : Nat) (x y : Int) (h : f2q (Qc qN) x y = (m : Int)) : x.natAbs ≤ m ∧ y.natAbs ≤ m := by
  have i1 : ((2 * m : Nat) : Int) = (((x + y).natAbs * (x + y).natAbs + (2 * qN + 1) * (x.natAbs * x.natAbs + y.natAbs * y.natAbs) : Nat) : Int) := by
    show 2 * (m : Int) = (((x + y).natAbs * (x + y).natAbs : Nat) : Int)
      + (2 * (qN : Int) + 1) * (((x.natAbs * x.natAbs : Nat) : Int) + ((y.natAbs * y.natAbs : Nat) : Int))
    rw [← sq_natAbs, ← sq_natAbs, ← sq_natAbs, ← h]; unfold f2q Qc
    rw [show ((qN + 1 : Nat) : Int) = (qN : Int) + 1 from rfl]; lib_int
  have n1 := Int.ofNat.inj i1
  have hxy : x.natAbs * x.natAbs + y.natAbs * y.natAbs ≤ 2 * m := by
    rw [n1]
    exact Nat.le_trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)) (Nat.le_add_left _ _)
  exact ⟨key2 (Nat.le_trans (Nat.le_add_right _ _) hxy), key2 (Nat.le_trans (Nat.le_add_left _ _) hxy)⟩

end

theorem f1q_s (q k a b : Int) : f1q q (k * a) (k * b) = k * k * f1q q a b := by unfold f1q; lib_int
theorem f2q_s (q k a b : Int) : f2q q (k * a) (k * b) = k * k * f2q q a b := by unfold f2q; lib_int

def A11 (q a b : Int) (x y : Int) : Int × Int := (a * x - q * q * (b * y), a * y + b * x + b * y)
def B11 (q a b : Int) (x y : Int) : Int × Int := ((a + b) * x + q * q * (b * y), a * y - b * x)
def A22 (q a b : Int) (u v : Int) : Int × Int := (a * u - q * (b * v), a * v + q * (b * u) + b * v)
def B22 (q a b : Int) (u v : Int) : Int × Int := ((a + b) * u + q * (b * v), a * v - q * (b * u))

theorem dB_t {p : Nat} {x : Int} (hp0 : 0 < p) (h : IDv (p : Int) x) : dB p x = true := dB_of hp0 h

section
variable {qN : Nat}
variable {a b : Int} {p : Nat} (hp : f1q (Qc qN) a b = (p : Int)) (hp1 : 1 < p) (hP : ∀ d, d ∣ p → d = 1 ∨ d = p)
  (hq : ¬ IDv (p : Int) (Qc qN)) (hm : ¬ IDv (p : Int) (2 * (Qc qN) - 1)) (hpl : ¬ IDv (p : Int) (2 * (Qc qN) + 1))

include hp hp1 hP in
theorem b_ndvd : ¬ IDv (p : Int) b := fun hv => by
  have hu2 : IDv (p : Int) (a * a) := idv_eq (idv_lin (idv_self (p : Int)) hv 1 (-a - (Qc qN) * (Qc qN) * b))
    (by rw [← hp]; unfold f1q; lib_int)
  have hu : IDv (p : Int) a := (euclid_int hP hu2).elim id id
  obtain ⟨u', hu'⟩ := hu
  obtain ⟨v', hv'⟩ := hv
  have e : (p : Int) * 1 = (p : Int) * ((p : Int) * f1q (Qc qN) u' v') := by
    rw [show (p : Int) * ((p : Int) * f1q (Qc qN) u' v') = f1q (Qc qN) ((p : Int) * u') ((p : Int) * v') by rw [f1q_s]; lib_int,
      ← hu', ← hv', hp]; lib_int
  have e2 := cancel_int (natCast_ne (Nat.lt_trans Nat.zero_lt_one hp1)) e
  have h1 : p ∣ 1 := idv_natAbs ⟨_, e2⟩
  have := LibGcd.dvd_one' h1
  rw [this] at hp1; exact Nat.lt_irrefl 1 hp1

include hp hp1 hP hm hpl in
theorem s_ndvd : ¬ IDv (p : Int) (2 * a + b) := fun hs => by
  have h15 : IDv (p : Int) ((2 * (Qc qN) - 1) * ((2 * (Qc qN) + 1) * (b * b))) :=
    idv_eq (idv_lin (idv_self (p : Int)) (idv_mul_l (2 * a + b) hs) 4 (-1)) (by rw [← hp]; unfold f1q; lib_int)
  cases euclid_int hP h15 with
  | inl h => exact hm h
  | inr h =>
    cases euclid_int hP h with
    | inl h' => exact hpl h'
    | inr h' => exact b_ndvd hp hp1 hP ((euclid_int hP h').elim id id)

include hp hp1 hP hm hpl in
def pairA11 : FPair (f1q (Qc qN)) (f1q (Qc qN)) p where
  A := A11 (Qc qN) a b
  B := B11 (Qc qN) a b
  A' := A11 (Qc qN) (a + b) (-b)
  B' := B11 (Qc qN) (a + b) (-b)
  hp1 := hp1
  hP := hP
  hFb := f1q_bound qN
  hGb := f1q_bound qN
  hFs := f1q_s (Qc qN)
  hGs := f1q_s (Qc qN)
  hFA := fun x y => by unfold A11; dsimp only; rw [← hp]; unfold f1q; lib_int
  hGB := fun x y => by unfold B11; dsimp only; rw [← hp]; unfold f1q; lib_int
  hBA1 := fun x y => by unfold A11 B11; dsimp only; rw [← hp]; unfold f1q; lib_int
  hBA2 := fun x y => by unfold A11 B11; dsimp only; rw [← hp]; unfold f1q; lib_int
  hAB1 := fun x y => by unfold A11 B11; dsimp only; rw [← hp]; unfold f1q; lib_int
  hAB2 := fun x y => by unfold A11 B11; dsimp only; rw [← hp]; unfold f1q; lib_int
  hA1 := fun k u v => by unfold A11; dsimp only; lib_int
  hA2 := fun k u v => by unfold A11; dsimp only; lib_int
  hFA' := fun x y => by unfold A11; dsimp only; rw [← hp]; unfold f1q; lib_int
  hGB' := fun x y => by unfold B11; dsimp only; rw [← hp]; unfold f1q; lib_int
  hBA1' := fun x y => by unfold A11 B11; dsimp only; rw [← hp]; unfold f1q; lib_int
  hBA2' := fun x y => by unfold A11 B11; dsimp only; rw [← hp]; unfold f1q; lib_int
  hAB1' := fun x y => by unfold A11 B11; dsimp only; rw [← hp]; unfold f1q; lib_int
  hAB2' := fun x y => by unfold A11 B11; dsimp only; rw [← hp]; unfold f1q; lib_int
  hA1' := fun k u v => by unfold A11; dsimp only; lib_int
  hA2' := fun k u v => by unfold A11; dsimp only; lib_int
  cover := fun x y hF => by
    have hp0 : 0 < p := Nat.lt_trans Nat.zero_lt_one hp1
    have hb := b_ndvd hp hp1 hP
    have prod : IDv (p : Int) ((a * y - b * x) * ((a + b) * y - -b * x)) :=
      idv_eq (idv_lin (idv_self (p : Int)) hF (y * y) (-(b * b))) (by rw [← hp]; unfold f1q; lib_int)
    cases euclid_int hP prod with
    | inl h' =>
      left
      have h1 : IDv (p : Int) (b * ((a + b) * x + (Qc qN) * (Qc qN) * (b * y))) :=
        idv_eq (idv_lin (idv_self (p : Int)) h' y (-(a + b))) (by rw [← hp]; unfold f1q; lib_int)
      have h1' := (euclid_int hP h1).resolve_left hb
      show (dB p ((a + b) * x + (Qc qN) * (Qc qN) * (b * y)) && dB p (a * y - b * x)) = true
      rw [dB_t hp0 h1', dB_t hp0 h']; rfl
    | inr h' =>
      right
      have h1 : IDv (p : Int) (b * ((a + b + -b) * x + (Qc qN) * (Qc qN) * (-b * y))) :=
        idv_eq (idv_lin h' (idv_self (p : Int)) a (-y)) (by rw [← hp]; unfold f1q; lib_int)
      have h1' := (euclid_int hP h1).resolve_left hb
      show (dB p ((a + b + -b) * x + (Qc qN) * (Qc qN) * (-b * y)) && dB p ((a + b) * y - -b * x)) = true
      rw [dB_t hp0 h1', dB_t hp0 h']; rfl
  both := fun x y e1 e2 => by
    have hs := s_ndvd hp hp1 hP hm hpl
    obtain ⟨u1, u2⟩ := LibTwoSqPiQ.and_split e1
    obtain ⟨w1, w2⟩ := LibTwoSqPiQ.and_split e2
    have d1 := dB_true u1; have d2 := dB_true u2; have d3 := dB_true w1; have d4 := dB_true w2
    have hx : IDv (p : Int) ((2 * a + b) * x) := idv_eq (idv_lin d1 d3 1 1) (by unfold B11; dsimp only; lib_int)
    have hy : IDv (p : Int) ((2 * a + b) * y) := idv_eq (idv_lin d2 d4 1 1) (by unfold B11; dsimp only; lib_int)
    exact ⟨(euclid_int hP hx).resolve_left hs, (euclid_int hP hy).resolve_left hs⟩
  dvdb := fun x y hx hy => by
    have hp0 : 0 < p := Nat.lt_trans Nat.zero_lt_one hp1
    refine ⟨?_, ?_⟩
    · show (dB p ((a + b) * x + (Qc qN) * (Qc qN) * (b * y)) && dB p (a * y - b * x)) = true
      rw [dB_t hp0 (idv_eq (idv_lin hx hy (a + b) ((Qc qN) * (Qc qN) * b)) (by lib_int)), dB_t hp0 (idv_eq (idv_lin hy hx a (-b)) (by lib_int))]; rfl
    · show (dB p ((a + b + -b) * x + (Qc qN) * (Qc qN) * (-b * y)) && dB p ((a + b) * y - -b * x)) = true
      rw [dB_t hp0 (idv_eq (idv_lin hx hy a (-((Qc qN) * (Qc qN) * b))) (by lib_int)), dB_t hp0 (idv_eq (idv_lin hy hx (a + b) b) (by lib_int))]; rfl

include hp hp1 hP hq hm hpl in
def pairA22 : FPair (f2q (Qc qN)) (f2q (Qc qN)) p where
  A := A22 (Qc qN) a b
  B := B22 (Qc qN) a b
  A' := A22 (Qc qN) (a + b) (-b)
  B' := B22 (Qc qN) (a + b) (-b)
  hp1 := hp1
  hP := hP
  hFb := f2q_bound qN
  hGb := f2q_bound qN
  hFs := f2q_s (Qc qN)
  hGs := f2q_s (Qc qN)
  hFA := fun x y => by unfold A22; dsimp only; rw [← hp]; unfold f1q f2q; lib_int
  hGB := fun x y => by unfold B22; dsimp only; rw [← hp]; unfold f1q f2q; lib_int
  hBA1 := fun x y => by unfold A22 B22; dsimp only; rw [← hp]; unfold f1q; lib_int
  hBA2 := fun x y => by unfold A22 B22; dsimp only; rw [← hp]; unfold f1q; lib_int
  hAB1 := fun x y => by unfold A22 B22; dsimp only; rw [← hp]; unfold f1q; lib_int
  hAB2 := fun x y => by unfold A22 B22; dsimp only; rw [← hp]; unfold f1q; lib_int
  hA1 := fun k u v => by unfold A22; dsimp only; lib_int
  hA2 := fun k u v => by unfold A22; dsimp only; lib_int
  hFA' := fun x y => by unfold A22; dsimp only; rw [← hp]; unfold f1q f2q; lib_int
  hGB' := fun x y => by unfold B22; dsimp only; rw [← hp]; unfold f1q f2q; lib_int
  hBA1' := fun x y => by unfold A22 B22; dsimp only; rw [← hp]; unfold f1q; lib_int
  hBA2' := fun x y => by unfold A22 B22; dsimp only; rw [← hp]; unfold f1q; lib_int
  hAB1' := fun x y => by unfold A22 B22; dsimp only; rw [← hp]; unfold f1q; lib_int
  hAB2' := fun x y => by unfold A22 B22; dsimp only; rw [← hp]; unfold f1q; lib_int
  hA1' := fun k u v => by unfold A22; dsimp only; lib_int
  hA2' := fun k u v => by unfold A22; dsimp only; lib_int
  cover := fun x y hF => by
    have hp0 : 0 < p := Nat.lt_trans Nat.zero_lt_one hp1
    have hb : ¬ IDv (p : Int) ((Qc qN) * b) := fun h => by
      cases euclid_int hP h with
      | inl h' => exact hq h'
      | inr h' => exact b_ndvd hp hp1 hP h'
    have prod : IDv (p : Int) ((a * y - (Qc qN) * (b * x)) * ((a + b) * y - (Qc qN) * (-b * x))) :=
      idv_eq (idv_lin (idv_self (p : Int)) hF (y * y) (-((Qc qN) * (b * b)))) (by rw [← hp]; unfold f1q f2q; lib_int)
    cases euclid_int hP prod with
    | inl h' =>
      left
      have h1 : IDv (p : Int) ((Qc qN) * b * ((a + b) * x + (Qc qN) * (b * y))) :=
        idv_eq (idv_lin (idv_self (p : Int)) h' y (-(a + b))) (by rw [← hp]; unfold f1q; lib_int)
      have h1' := (euclid_int hP h1).resolve_left hb
      show (dB p ((a + b) * x + (Qc qN) * (b * y)) && dB p (a * y - (Qc qN) * (b * x))) = true
      rw [dB_t hp0 h1', dB_t hp0 h']; rfl
    | inr h' =>
      right
      have h1 : IDv (p : Int) ((Qc qN) * b * ((a + b + -b) * x + (Qc qN) * (-b * y))) :=
        idv_eq (idv_lin h' (idv_self (p : Int)) a (-y)) (by rw [← hp]; unfold f1q; lib_int)
      have h1' := (euclid_int hP h1).resolve_left hb
      show (dB p ((a + b + -b) * x + (Qc qN) * (-b * y)) && dB p ((a + b) * y - (Qc qN) * (-b * x))) = true
      rw [dB_t hp0 h1', dB_t hp0 h']; rfl
  both := fun x y e1 e2 => by
    have hs := s_ndvd hp hp1 hP hm hpl
    obtain ⟨u1, u2⟩ := LibTwoSqPiQ.and_split e1
    obtain ⟨w1, w2⟩ := LibTwoSqPiQ.and_split e2
    have d1 := dB_true u1; have d2 := dB_true u2; have d3 := dB_true w1; have d4 := dB_true w2
    have hx : IDv (p : Int) ((2 * a + b) * x) := idv_eq (idv_lin d1 d3 1 1) (by unfold B22; dsimp only; lib_int)
    have hy : IDv (p : Int) ((2 * a + b) * y) := idv_eq (idv_lin d2 d4 1 1) (by unfold B22; dsimp only; lib_int)
    exact ⟨(euclid_int hP hx).resolve_left hs, (euclid_int hP hy).resolve_left hs⟩
  dvdb := fun x y hx hy => by
    have hp0 : 0 < p := Nat.lt_trans Nat.zero_lt_one hp1
    refine ⟨?_, ?_⟩
    · show (dB p ((a + b) * x + (Qc qN) * (b * y)) && dB p (a * y - (Qc qN) * (b * x))) = true
      rw [dB_t hp0 (idv_eq (idv_lin hx hy (a + b) ((Qc qN) * b)) (by lib_int)),
        dB_t hp0 (idv_eq (idv_lin hy hx a (-((Qc qN) * b))) (by lib_int))]; rfl
    · show (dB p ((a + b + -b) * x + (Qc qN) * (-b * y)) && dB p ((a + b) * y - (Qc qN) * (-b * x))) = true
      rw [dB_t hp0 (idv_eq (idv_lin hx hy a (-((Qc qN) * b))) (by lib_int)),
        dB_t hp0 (idv_eq (idv_lin hy hx (a + b) ((Qc qN) * b)) (by lib_int))]; rfl

end

end LibPairSymA

#print axioms LibPairSymA.key2
#print axioms LibPairSymA.f1q_bound
#print axioms LibPairSymA.f2q_bound
#print axioms LibPairSymA.s_ndvd
#print axioms LibPairSymA.pairA11
#print axioms LibPairSymA.pairA22

#print axioms LibPairSymA.f1q_s
#print axioms LibPairSymA.f2q_s
#print axioms LibPairSymA.dB_t
#print axioms LibPairSymA.b_ndvd
