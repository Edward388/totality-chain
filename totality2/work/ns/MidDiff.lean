/-
  ns/MidDiff.lean — T37 goal G795cnB-S6e2a (the difference of two midpoint Picard steps): for states b0, b1 and
  delta = (b1 - b0)/2 the midpoints satisfy mid a b1 = mid a b0 + delta (pointwise), so by ns/PicardDiff.step_diff
      c_k (midNext a b1 - midNext a b0)_k = h (B(delta, mid a b1)_k + B(mid a b0, delta)_k)      on the box,
  with c_k = 1 + h (nu/2) |k|^2: the relation of ns/PicardContr with the viscosity nu/2 and the difference delta.
    sh_c        the scalar identity behind one component
    mid_shift   mid a b1 = mid a b0 + (b1 - b0)/2
    cM_eq       c_k = 1 + h (nu/2) |k|^2 in the form of ns/PicardContr
    mid_diff    the statement
  Lean 4 core plus ns/MidNext, ns/PicardDiff. Proofs by hand.
-/
import ns.MidNext
import ns.PicardDiff

namespace MidDiff
open LibRat LibRing NSChain RatModel GalerkinQ FlatV BdLip CxBd ShiftSum VAbs WienerImp PicardBall PicardNext MidNext

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

/-- **hf (a + b1) = hf (a + b0) + hf (b1 - b0).** -/
theorem sh_c (hf a b0 b1 : Q) : M hf (A a b1) = A (M hf (A a b0)) (M hf (A b1 (M (N ratR.one) b0))) := by
  lib_ring

/-- The half difference (b1 - b0)/2. -/
def hd (b0 b1 : K3 → V) : K3 → V := fun q => vsc GalerkinCN.halfQ (vadd (b1 q) (vneg (b0 q)))

/-- **mid a b1 = mid a b0 + (b1 - b0)/2 pointwise.** -/
theorem mid_shift (a b0 b1 : K3 → V) (q : K3) :
    GalerkinCN.mid a b1 q = vadd (GalerkinCN.mid a b0 q) (hd b0 b1 q) := by
  apply CNZero.v_ext
  · exact sh_c _ _ _ _
  · exact sh_c _ _ _ _
  · exact sh_c _ _ _ _
  · exact sh_c _ _ _ _
  · exact sh_c _ _ _ _
  · exact sh_c _ _ _ _

/-- **c_k = 1 + h (nu/2) |k|^2.** -/
theorem cM_eq (h nu : Q) (k : K3) : cM h nu k = A ratR.one (M (M h (M nu GalerkinCN.halfQ)) (k2 k)) := by
  show A ratR.one (M (M h nu) (M GalerkinCN.halfQ (k2 k))) = _
  generalize GalerkinCN.halfQ = f
  generalize k2 k = w
  lib_ring

/-- **The difference of two midpoint Picard steps.** -/
theorem mid_diff (R : Nat) (h nu : Q) (hh : ratPos.nn h) (hnu : ratPos.nn nu) (a b0 b1 : K3 → V) :
    ∀ k, k ∈ box R → vsc (A ratR.one (M (M h (M nu GalerkinCN.halfQ)) (k2 k)))
        (vadd (midNext R h nu a b1 k) (vneg (midNext R h nu a b0 k)))
      = vsc h (vadd (Nonlin2.nonlin2 R (hd b0 b1) (GalerkinCN.mid a b1) k)
          (Nonlin2.nonlin2 R (GalerkinCN.mid a b0) (hd b0 b1) k)) := by
  intro k hk
  have t := PicardDiff.step_diff R h (cM h nu) (fun q => vsc (dM h nu q) (a q)) (midNext R h nu a b0)
    (midNext R h nu a b1) (GalerkinCN.mid a b0) (hd b0 b1) (GalerkinCN.mid a b1) (mid_shift a b0 b1)
    (mid_rel R h nu hh hnu a b0) (mid_rel R h nu hh hnu a b1) k hk
  rw [cM_eq h nu k] at t
  exact t

end MidDiff

#print axioms MidDiff.sh_c
#print axioms MidDiff.hd
#print axioms MidDiff.mid_shift
#print axioms MidDiff.cM_eq
#print axioms MidDiff.mid_diff
