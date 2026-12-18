/-
  lib/SU2AdamsPt.lean — T46 shared library: Adams factorisation of SU(2)/GL2 characters chi_n(t, d) and its form at
  the level-k points t_j = q^j + q'^j (q q' = 1).
    casorati      p_J chi_(J+1) − p_(J+1) chi_J = d^J t
    chi_odd       chi_(2J+1) = chi_J p_(J+1)
    adams_factor  chi_(J + (J+1)a)(t, d) = chi_J(t, d) chi_a(p_(J+1), d^(J+1))
    adams_odd     chi_(1 + 2a)(t, d) = t chi_a(t^2 − 2d, d^2)
    tp_pa         q q' = 1  ->  q^j + q'^j = p_j(q + q', 1)
    chi_mult_pt   q q' = 1  ->  chi_(J + (J+1)a)(q + q') = chi_J(q + q') chi_a(t_(J+1))
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ChiPell
import lib.SU2VerlindeInv

namespace LibSU2AdamsPt
open DetChain LibRing LibChiStepJ LibChiEvenOdd

section
variable {R : Type} (K : CRing R)

local notation "ch" => LibSU2Char.chi K

/-- **Casoratian: p_J chi_(J+1) − p_(J+1) chi_J = d^J t.** -/
theorem casorati (t d : R) : ∀ J, K.add (K.mul (pa K t d J) (ch t d (J + 1))) (K.neg (K.mul (pa K t d (J + 1)) (ch t d J)))
    = K.mul (pw K d J) t
  | 0 => by
    show K.add (K.mul (K.add K.one K.one) (ch t d 1)) (K.neg (K.mul t K.one)) = K.mul K.one t
    rw [chi1]; lib_ring
  | J + 1 => by
    have ih := casorati t d J
    show K.add (K.mul (pa K t d (J + 1)) (ch t d (J + 2))) (K.neg (K.mul (pa K t d (J + 2)) (ch t d (J + 1))))
      = K.mul (K.mul (pw K d J) d) t
    rw [LibSU2Char.chi_rec K t d J, pa_rec, show K.mul (K.mul (pw K d J) d) t = K.mul d (K.mul (pw K d J) t) by lib_ring, ← ih]
    generalize pa K t d J = a; generalize pa K t d (J + 1) = b; generalize ch t d J = x; generalize ch t d (J + 1) = y
    lib_ring

/-- **chi_(2J+1) = chi_J p_(J+1).** -/
theorem chi_odd (t d : R) (J : Nat) : ch t d (2 * J + 1) = K.mul (ch t d J) (pa K t d (J + 1)) := by
  have s := chi_stepj K t d J 1
  have c := casorati K t d J
  rw [show 1 + 2 * J = 2 * J + 1 by lib_nat, show 1 + J = J + 1 by lib_nat, chi1] at s
  rw [s, ← c]
  generalize pa K t d J = a; generalize pa K t d (J + 1) = b; generalize ch t d J = x; generalize ch t d (J + 1) = y
  lib_ring

theorem adams_pair (t d : R) (J : Nat) : ∀ a, And
    (ch t d (J + (J + 1) * a) = K.mul (ch t d J) (ch (pa K t d (J + 1)) (pw K d (J + 1)) a))
    (ch t d (J + (J + 1) * (a + 1)) = K.mul (ch t d J) (ch (pa K t d (J + 1)) (pw K d (J + 1)) (a + 1)))
  | 0 => ⟨by show ch t d J = K.mul (ch t d J) K.one; lib_ring,
          by rw [show J + (J + 1) * (0 + 1) = 2 * J + 1 by lib_nat, chi_odd, chi1]⟩
  | a + 1 => by
    have ih := adams_pair t d J a
    refine ⟨ih.2, ?_⟩
    have s := chi_stepj K t d (J + 1) (J + (J + 1) * a)
    rw [show J + (J + 1) * a + 2 * (J + 1) = J + (J + 1) * (a + 1 + 1) by lib_nat,
      show J + (J + 1) * a + (J + 1) = J + (J + 1) * (a + 1) by lib_nat, ih.1, ih.2] at s
    rw [s, LibSU2Char.chi_rec K (pa K t d (J + 1)) (pw K d (J + 1)) a]
    generalize ch (pa K t d (J + 1)) (pw K d (J + 1)) a = u
    generalize ch (pa K t d (J + 1)) (pw K d (J + 1)) (a + 1) = v
    generalize pa K t d (J + 1) = p; generalize pw K d (J + 1) = D; generalize ch t d J = c
    lib_ring

/-- **Adams factorisation: chi_(J + (J+1)a)(t, d) = chi_J(t, d) chi_a(p_(J+1), d^(J+1)).** -/
theorem adams_factor (t d : R) (J a : Nat) :
    ch t d (J + (J + 1) * a) = K.mul (ch t d J) (ch (pa K t d (J + 1)) (pw K d (J + 1)) a) :=
  (adams_pair K t d J a).1

/-- **chi_(1 + 2a)(t, d) = t chi_a(t^2 − 2d, d^2).** -/
theorem adams_odd (t d : R) (a : Nat) :
    ch t d (1 + 2 * a) = K.mul t (ch (K.add (K.mul t t) (K.neg (K.add d d))) (K.mul d d) a) := by
  have f := adams_factor K t d 1 a
  rw [show 1 + (1 + 1) * a = 1 + 2 * a by lib_nat, chi1, show 1 + 1 = 2 from rfl, pa_two,
    show pw K d 2 = K.mul (K.mul K.one d) d from rfl, show K.mul (K.mul K.one d) d = K.mul d d by lib_ring] at f
  exact f

/-- **q q' = 1 implies q^j + q'^j = p_j(q + q', 1).** -/
theorem tp_pa (q q' : R) (hq : K.mul q q' = K.one) (j : Nat) :
    LibSU2VerlindeInv.tp K q q' j = pa K (K.add q q') K.one j := by
  rw [← hq, pa_ab]; rfl

/-- **chi_(J + (J+1)a)(q + q') = chi_J(q + q') chi_a(t_(J+1)) at q q' = 1.** -/
theorem chi_mult_pt (q q' : R) (hq : K.mul q q' = K.one) (J a : Nat) :
    ch (K.add q q') K.one (J + (J + 1) * a)
      = K.mul (ch (K.add q q') K.one J) (ch (LibSU2VerlindeInv.tp K q q' (J + 1)) K.one a) := by
  rw [adams_factor, tp_pa K q q' hq, LibSU2SMatrix.pw_one']

end

end LibSU2AdamsPt

#print axioms LibSU2AdamsPt.casorati
#print axioms LibSU2AdamsPt.chi_odd
#print axioms LibSU2AdamsPt.adams_pair
#print axioms LibSU2AdamsPt.adams_factor
#print axioms LibSU2AdamsPt.adams_odd
#print axioms LibSU2AdamsPt.tp_pa
#print axioms LibSU2AdamsPt.chi_mult_pt
