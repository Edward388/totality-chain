/-
  lib/acc/AccGateDeg.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3, steps B1 (C4) and B2): degree bounds
  (gates per mask) of every layer gate polynomial, the companions of the norms in AccGateNorm.
    degLe_powI     degLe D r → degLe (d D) (powI r d)
    degLe_orRS     probabilistic OR with t rounds:  degree ≤ t k      (k = p - 1)
    degLe_andRS    probabilistic AND with t rounds: degree ≤ t k
    degLe_esymI    e_k of the gates: degree ≤ k
    degLe_modPeI   MOD p^e gate: degree ≤ dE k e = Σ_{i<e} k p^i  (= p^e - 1)
    degLe_notI     NOT keeps the degree
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccDegI
import lib.acc.AccGateNorm

namespace LibAccGateDeg
open LibInt LibAccEvalI LibAccGateI LibAccRSCount LibAccOrRS LibAccAndRS LibAccSubstI LibAccDegI LibAccLucasB

theorem degLe_varI (y : Nat) : degLe 1 (varI y) := ⟨Nat.le_refl 1, trivial⟩

theorem degLe_one_sub {D : Nat} (r : PolI) (h : degLe D r) : degLe D (constI 1 ++ scI (-1) r) :=
  degLe_app _ _ (degLe_mono (Nat.zero_le D) _ (degLe_constI 1)) (degLe_scI (-1) r h)

theorem degLe_notI {D : Nat} (r : PolI) (h : degLe D r) : degLe D (notI r) := degLe_one_sub r h

theorem degLe_powI {D : Nat} (r : PolI) (h : degLe D r) : ∀ d, degLe (d * D) (powI r d)
  | 0 => by rw [Nat.zero_mul]; exact degLe_constI 1
  | d + 1 => by
    have e : d * D + D = (d + 1) * D := by lib_nat
    show degLe ((d + 1) * D) (mulI (powI r d) r)
    rw [← e]; exact degLe_mulI _ _ (degLe_powI r h d) h

theorem degLe_linI : ∀ ys a, degLe 1 (linI ys a)
  | [], _ => trivial
  | y :: ys, a => degLe_app _ _ (degLe_scI _ _ (degLe_varI y)) (degLe_linI ys (tl a))

theorem degLe_linN : ∀ ys a, degLe 1 (linN ys a)
  | [], _ => trivial
  | y :: ys, a => degLe_app _ _ (degLe_scI _ _ (degLe_one_sub _ (degLe_varI y))) (degLe_linN ys (tl a))

theorem degLe_round (k : Nat) (ys a : List Nat) : degLe k (roundI k ys a) := by
  have h := degLe_powI (linI ys a) (degLe_linI ys a) k
  rw [Nat.mul_one] at h; exact h

theorem degLe_prodR (k : Nat) (ys : List Nat) : ∀ as, degLe (as.length * k) (prodR k ys as)
  | [] => by rw [show [].length * k = 0 from Nat.zero_mul k]; exact degLe_constI 1
  | a :: as => by
    have e : k + as.length * k = (as.length + 1) * k := by generalize as.length = t; lib_nat
    show degLe ((as.length + 1) * k) (mulI (constI 1 ++ scI (-1) (roundI k ys a)) (prodR k ys as))
    rw [← e]; exact degLe_mulI _ _ (degLe_one_sub _ (degLe_round k ys a)) (degLe_prodR k ys as)

/-- **Degree of the probabilistic OR polynomial.** -/
theorem degLe_orRS (k : Nat) (ys : List Nat) (as : List (List Nat)) : degLe (as.length * k) (orRS k ys as) :=
  degLe_one_sub _ (degLe_prodR k ys as)

/-- **Degree of the probabilistic AND polynomial.** -/
theorem degLe_andRS (k : Nat) (ys : List Nat) : ∀ as, degLe (as.length * k) (andRS k ys as)
  | [] => by rw [show [].length * k = 0 from Nat.zero_mul k]; exact degLe_constI 1
  | a :: as => by
    have e : k + as.length * k = (as.length + 1) * k := by generalize as.length = t; lib_nat
    have hp : degLe k (powI (linN ys a) k) := by
      have h := degLe_powI (linN ys a) (degLe_linN ys a) k
      rw [Nat.mul_one] at h; exact h
    show degLe ((as.length + 1) * k) (mulI (constI 1 ++ scI (-1) (powI (linN ys a) k)) (andRS k ys as))
    rw [← e]; exact degLe_mulI _ _ (degLe_one_sub _ hp) (degLe_andRS k ys as)

/-- **Degree of e_k.** -/
theorem degLe_esymI : ∀ (ys : List Nat) (k : Nat), degLe k (esymI ys k)
  | [], 0 => degLe_constI 1
  | [], _ + 1 => trivial
  | _ :: _, 0 => degLe_constI 1
  | y :: ys, k + 1 => by
    show degLe (k + 1) (esymI ys (k + 1) ++ mulI (varI y) (esymI ys k))
    have h : degLe (1 + k) (mulI (varI y) (esymI ys k)) := degLe_mulI _ _ (degLe_varI y) (degLe_esymI ys k)
    rw [show 1 + k = k + 1 by lib_nat] at h
    exact degLe_app _ _ (degLe_esymI ys (k + 1)) h

/-- Σ_{i<e} k p^i, p = k + 1. -/
def dE (k : Nat) : Nat → Nat
  | 0 => 0
  | i + 1 => dE k i + k * pp (k + 1) i

theorem degLe_factI (k : Nat) (ys : List Nat) (i : Nat) : degLe (k * pp (k + 1) i) (factI k ys i) := by
  have h := degLe_powI _ (degLe_esymI ys (pp (k + 1) i)) k
  exact degLe_one_sub _ h

theorem degLe_prodE (k : Nat) (ys : List Nat) : ∀ e, degLe (dE k e) (prodE k ys e)
  | 0 => degLe_constI 1
  | i + 1 => degLe_mulI _ _ (degLe_prodE k ys i) (degLe_factI k ys i)

/-- **Degree of the MOD p^e gate polynomial.** -/
theorem degLe_modPeI (k e : Nat) (ys : List Nat) : degLe (dE k e) (modPeI k e ys) :=
  degLe_one_sub _ (degLe_prodE k ys e)

end LibAccGateDeg

#print axioms LibAccGateDeg.degLe_notI
#print axioms LibAccGateDeg.degLe_powI
#print axioms LibAccGateDeg.degLe_orRS
#print axioms LibAccGateDeg.degLe_andRS
#print axioms LibAccGateDeg.degLe_esymI
#print axioms LibAccGateDeg.degLe_prodE
#print axioms LibAccGateDeg.degLe_modPeI

#print axioms LibAccGateDeg.degLe_varI
#print axioms LibAccGateDeg.degLe_one_sub
#print axioms LibAccGateDeg.degLe_linI
#print axioms LibAccGateDeg.degLe_linN
#print axioms LibAccGateDeg.degLe_round
#print axioms LibAccGateDeg.degLe_prodR
#print axioms LibAccGateDeg.degLe_factI
