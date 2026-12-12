/-
  lib/LinPolyP.lean — T46 shared library: additive (linearized) polynomials in characteristic p.
  For coefficients c = [c_0, c_1, …], L_c(a) = c_0 a + c_1 a^p + c_2 a^(p^2) + …  (computed as c_0 a + L_(c')(a^p)).
    linEv c a       L_c(a)
    lin_add         L(a + b) = L(a) + L(b)
    lin_zero        L(0) = 0
    lin_neg         L(−a) = −L(a)
    lin_castN       L(i a) = i L(a)
    lin_fixed       c^p = c ⇒ L(c a) = c L(a)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.PtFrobImage

namespace LibLinPolyP
open DetChain LibRing

variable {R : Type} (K : CRing R) (k : Nat)

/-- L_c(a) = c_0 a + c_1 a^p + c_2 a^(p^2) + … -/
def linEv : List R → R → R
  | [], _ => K.zero
  | c :: cs, a => K.add (K.mul c a) (linEv cs (pw K a (k + 1)))

variable (hp : LibZp.Prime1 k) (hc : castN K (k + 1) = K.zero)

include hp hc in
/-- **Additivity.** -/
theorem lin_add : ∀ (c : List R) (a b : R), linEv K k c (K.add a b) = K.add (linEv K k c a) (linEv K k c b)
  | [], _, _ => by show K.zero = K.add K.zero K.zero; lib_ring
  | c :: cs, a, b => by
    show K.add (K.mul c (K.add a b)) (linEv K k cs (pw K (K.add a b) (k + 1))) = K.add (K.add (K.mul c a)
      (linEv K k cs (pw K a (k + 1)))) (K.add (K.mul c b) (linEv K k cs (pw K b (k + 1))))
    rw [LibFrob.frob_add K k hp hc, lin_add cs]
    generalize linEv K k cs (pw K a (k + 1)) = u; generalize linEv K k cs (pw K b (k + 1)) = v; lib_ring

theorem lin_zero : ∀ c : List R, linEv K k c K.zero = K.zero
  | [] => rfl
  | c :: cs => by
    show K.add (K.mul c K.zero) (linEv K k cs (pw K K.zero (k + 1))) = K.zero
    rw [show pw K K.zero (k + 1) = K.zero from LibPtFrob.fr_zero K k, lin_zero cs]; lib_ring

include hp hc in
theorem lin_neg (c : List R) (a : R) : linEv K k c (K.neg a) = K.neg (linEv K k c a) := by
  have h := lin_add K k hp hc c a (K.neg a)
  rw [show K.add a (K.neg a) = K.zero by lib_ring, lin_zero] at h
  have e : linEv K k c (K.neg a) = K.add (K.add (linEv K k c a) (linEv K k c (K.neg a))) (K.neg (linEv K k c a)) := by
    generalize linEv K k c a = u; generalize linEv K k c (K.neg a) = v; lib_ring
  rw [e, ← h]; generalize linEv K k c a = u; lib_ring

/-- **Scalars fixed by the Frobenius pass through.** -/
theorem lin_fixed (s : R) (hs : pw K s (k + 1) = s) : ∀ (c : List R) (a : R), linEv K k c (K.mul s a) = K.mul s (linEv K k c a)
  | [], _ => by show K.zero = K.mul s K.zero; lib_ring
  | c :: cs, a => by
    show K.add (K.mul c (K.mul s a)) (linEv K k cs (pw K (K.mul s a) (k + 1))) =
      K.mul s (K.add (K.mul c a) (linEv K k cs (pw K a (k + 1))))
    rw [LibEuler.mul_pw_r, hs, lin_fixed s hs cs]
    generalize linEv K k cs (pw K a (k + 1)) = u; lib_ring

include hp hc in
theorem lin_castN (i : Nat) (c : List R) (a : R) : linEv K k c (K.mul (castN K i) a) = K.mul (castN K i) (linEv K k c a) :=
  lin_fixed K k (castN K i) (LibFrobCastZ.castN_frob K k hp hc i) c a

end LibLinPolyP

#print axioms LibLinPolyP.lin_add
#print axioms LibLinPolyP.lin_zero
#print axioms LibLinPolyP.lin_neg
#print axioms LibLinPolyP.lin_fixed
#print axioms LibLinPolyP.lin_castN
