/-
  lib/CDQuatConj.lean — T46 shared library (G2163, for agent1 T51/G4): the conjugation of the Cayley–Dickson double
  O ⊕ Oj (LibCDQuat) is an anti-involution.
    qc_qc               the conjugate of the conjugate is x
    qc_mul              conj(xy) = conj(y) conj(x)          (needs c̄ = c)
    qc_add              conj(a + b) = conj(a) + conj(b)
    qc_qm               x̄ x = (N(x), 0)
  Lean 4 core only, proofs by hand (lib_ring), no axioms.
-/
import lib.QuatIdeal

namespace LibCDQuatConj
open DetChain LibRing LibCDQuat LibQuatIdeal

variable {R : Type} {K : CRing R} (S : Inv K) (c : R)

theorem qc_qc (x : R × R) : qc S (qc S x) = x := by
  obtain ⟨x1, x2⟩ := x
  show (S.sg (S.sg x1), K.neg (K.neg x2)) = (x1, x2)
  rw [S.inv]
  exact pair_eq rfl (by lib_ring)

/-- **conj(xy) = conj(y) conj(x).** -/
theorem qc_mul (hc : S.sg c = c) (x y : R × R) : qc S (qm S c x y) = qm S c (qc S y) (qc S x) := by
  obtain ⟨x1, x2⟩ := x
  obtain ⟨y1, y2⟩ := y
  show (S.sg (K.add (K.mul x1 y1) (K.mul c (K.mul x2 (S.sg y2)))), K.neg (K.add (K.mul x1 y2) (K.mul x2 (S.sg y1))))
    = (K.add (K.mul (S.sg y1) (S.sg x1)) (K.mul c (K.mul (K.neg y2) (S.sg (K.neg x2)))),
       K.add (K.mul (S.sg y1) (K.neg x2)) (K.mul (K.neg y2) (S.sg (S.sg x1))))
  rw [sg1 S c hc, S.neg, S.inv]
  generalize S.sg x1 = sx1; generalize S.sg x2 = sx2; generalize S.sg y1 = sy1; generalize S.sg y2 = sy2
  exact pair_eq (by lib_ring) (by lib_ring)

theorem qc_add (a b : R × R) : qc S (padd S a b) = padd S (qc S a) (qc S b) := by
  obtain ⟨a1, a2⟩ := a
  obtain ⟨b1, b2⟩ := b
  show (S.sg (K.add a1 b1), K.neg (K.add a2 b2)) = (K.add (S.sg a1) (S.sg b1), K.add (K.neg a2) (K.neg b2))
  rw [S.add]
  exact pair_eq rfl (by lib_ring)

/-- **x̄ x = N(x).** -/
theorem qc_qm (x : R × R) : qm S c (qc S x) x = (qn S c x, K.zero) := by
  obtain ⟨x1, x2⟩ := x
  show (K.add (K.mul (S.sg x1) x1) (K.mul c (K.mul (K.neg x2) (S.sg x2))),
        K.add (K.mul (S.sg x1) x2) (K.mul (K.neg x2) (S.sg x1)))
      = (K.add (K.mul x1 (S.sg x1)) (K.neg (K.mul c (K.mul x2 (S.sg x2)))), K.zero)
  generalize S.sg x1 = sx1; generalize S.sg x2 = sx2
  exact pair_eq (by lib_ring) (by lib_ring)

end LibCDQuatConj

#print axioms LibCDQuatConj.qc_qc
#print axioms LibCDQuatConj.qc_mul
#print axioms LibCDQuatConj.qc_add
#print axioms LibCDQuatConj.qc_qm
