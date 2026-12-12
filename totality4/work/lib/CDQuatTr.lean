/-
  lib/CDQuatTr.lean — T46 shared library (G2158, for agent1 T51/G4): the reduced trace of the Cayley–Dickson double
  O ⊕ Oj (LibCDQuat) and the quadratic equation every element satisfies.
    qtr                 tr(α + βj) = α + ᾱ
    qtr_fixed, qn_fixed  tr(x) and N(x) are fixed by the involution (so they are "scalars" of the centre)
    qm_sc_l, qm_sc_r    (r, 0)·x = (rα, rβ) for any r; x·(r, 0) = the same when r is fixed by the involution
    quad_eq             x² − tr(x)·x + N(x) = 0, i.e. qm x x = (tr x)·x − N(x)
  Lean 4 core only, proofs by hand (lib_ring), no axioms.
-/
import lib.CDQuat

namespace LibCDQuatTr
open DetChain LibRing LibCDQuat

variable {R : Type} {K : CRing R} (S : Inv K) (c : R)

def qtr (x : R × R) : R := K.add x.1 (S.sg x.1)

theorem qtr_fixed (x : R × R) : S.sg (qtr S x) = qtr S x := by
  show S.sg (K.add x.1 (S.sg x.1)) = K.add x.1 (S.sg x.1)
  rw [S.add, S.inv]; generalize S.sg x.1 = a; lib_ring

theorem qn_fixed (hc : S.sg c = c) (x : R × R) : S.sg (qn S c x) = qn S c x := by
  show S.sg (K.add (K.mul x.1 (S.sg x.1)) (K.neg (K.mul c (K.mul x.2 (S.sg x.2)))))
    = K.add (K.mul x.1 (S.sg x.1)) (K.neg (K.mul c (K.mul x.2 (S.sg x.2))))
  rw [S.add, S.neg, S.mul, S.mul, S.mul, S.inv, S.inv, hc]
  generalize S.sg x.1 = a; generalize S.sg x.2 = b; lib_ring

/-- left multiplication by a scalar (r, 0) (any r) -/
theorem qm_sc_l (r : R) (x : R × R) : qm S c (r, K.zero) x = (K.mul r x.1, K.mul r x.2) := by
  show (K.add (K.mul r x.1) (K.mul c (K.mul K.zero (S.sg x.2))), K.add (K.mul r x.2) (K.mul K.zero (S.sg x.1))) = _
  exact pair_eq (by lib_ring) (by lib_ring)

/-- right multiplication by a fixed scalar -/
theorem qm_sc_r {r : R} (hr : S.sg r = r) (x : R × R) : qm S c x (r, K.zero) = (K.mul r x.1, K.mul r x.2) := by
  show (K.add (K.mul x.1 r) (K.mul c (K.mul x.2 (S.sg K.zero))), K.add (K.mul x.1 K.zero) (K.mul x.2 (S.sg r))) = _
  have h0 : S.sg K.zero = K.zero := by
    have e := S.add K.zero K.zero
    rw [show K.add K.zero K.zero = K.zero by lib_ring] at e
    -- sg 0 = sg 0 + sg 0 ⇒ sg 0 = 0
    have e2 : K.add (S.sg K.zero) (K.neg (S.sg K.zero)) = K.add (K.add (S.sg K.zero) (S.sg K.zero)) (K.neg (S.sg K.zero)) := by
      rw [← e]
    generalize S.sg K.zero = z at e2
    have e3 : K.zero = z := by
      have l : K.add z (K.neg z) = K.zero := by lib_ring
      have r' : K.add (K.add z z) (K.neg z) = z := by lib_ring
      rw [← l, e2, r']
    exact e3.symm
  rw [h0, hr]
  exact pair_eq (by lib_ring) (by lib_ring)

/-- **x² = tr(x)·x − N(x).** -/
theorem quad_eq (x : R × R) :
    qm S c x x = (K.add (K.mul (qtr S x) x.1) (K.neg (qn S c x)), K.mul (qtr S x) x.2) := by
  obtain ⟨x1, x2⟩ := x
  show (K.add (K.mul x1 x1) (K.mul c (K.mul x2 (S.sg x2))), K.add (K.mul x1 x2) (K.mul x2 (S.sg x1)))
    = (K.add (K.mul (K.add x1 (S.sg x1)) x1) (K.neg (K.add (K.mul x1 (S.sg x1)) (K.neg (K.mul c (K.mul x2 (S.sg x2)))))),
       K.mul (K.add x1 (S.sg x1)) x2)
  generalize S.sg x1 = a; generalize S.sg x2 = b
  exact pair_eq (by lib_ring) (by lib_ring)

end LibCDQuatTr

#print axioms LibCDQuatTr.qtr_fixed
#print axioms LibCDQuatTr.qn_fixed
#print axioms LibCDQuatTr.qm_sc_l
#print axioms LibCDQuatTr.qm_sc_r
#print axioms LibCDQuatTr.quad_eq
