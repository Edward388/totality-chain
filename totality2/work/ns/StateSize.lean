/-
  ns/StateSize.lean — T37 goal G795cnR3-L-5 (the restart sizes of a state): for the list datum stList R s of a state
  (ns/StateList), the sizes of ns/Z0Bound are the box sizes of ns/PicardBall:
      X0 (stList R s) = sum over the box of 1 |s_p|        D0 (stList R s) = wD R s         (x0_st, d0_st)
  and the Wiener size of the datum is bounded by the weighted H2 sum (ns/WienerH2): if
  sum over the box of |p|^4 |s_p|^2 <= q^2 with q > 0 then 2 X0 (stList R s) <= (135 + 1) q        (x0_h2)
  This is the size condition of the restart of the small-data chain (ns/MidRunUnifY) from a later state.
    sum_map, sum_congr, x0_st, d0_st, x0_h2
  Lean 4 core plus ns/StateList, ns/WienerH2, ns/Z0Bound. Proofs by hand.
-/
import ns.StateList
import ns.WienerH2
import ns.Z0Bound
import hodge.QAbs
import hodge.CauchyBr

namespace StateSize
open Open.RQ LibRat LibRing GalerkinQ FlatV VAbs PicardBall StateList BoxDelta

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

/-- A sum over the listed modes is the sum over the modes. -/
theorem sum_map (f : K3 × V → Q) (s : K3 → V) : ∀ l : List K3,
    lsumG f (l.map (fun p => (p, s p))) = lsumK (fun p => f (p, s p)) l
  | [] => rfl
  | p :: l => by
    show A (f (p, s p)) (lsumG f (l.map (fun p => (p, s p)))) = A (f (p, s p)) (lsumK (fun p => f (p, s p)) l)
    rw [sum_map f s l]

/-- Sums of pointwise equal terms are equal. -/
theorem sum_congr (f g : K3 → Q) (h : ∀ p, f p = g p) : ∀ l : List K3, lsumK f l = lsumK g l
  | [] => rfl
  | p :: l => by
    show A (f p) (lsumK f l) = A (g p) (lsumK g l)
    rw [h p, sum_congr f g h l]

/-- **The Wiener size of the listed state.** -/
theorem x0_st (R : Nat) (s : K3 → V) : Z0Bound.X0 (stList R s) = wX R s := by
  show lsumG (fun e => M ratR.one (vabs e.2)) ((box R).map (fun p => (p, s p))) = lsumK (fun q => vabs (s q)) (box R)
  rw [sum_map]
  exact sum_congr _ _ (fun p => by show M ratR.one (vabs (s p)) = vabs (s p); lib_ring) (box R)

/-- **The dissipation size of the listed state.** -/
theorem d0_st (R : Nat) (s : K3 → V) : Z0Bound.D0 (stList R s) = wD R s := by
  show lsumG (fun e => M (k2 e.1) (vabs e.2)) ((box R).map (fun p => (p, s p))) = wD R s
  rw [sum_map]
  rfl

/-- **The Wiener size of the listed state from the weighted H2 sum.** -/
theorem x0_h2 (R : Nat) (s : K3 → V) (q : Q) (pq : PosQ q)
    (hS : ratPos.nn (A (M q q) (N (lsumK (fun p => M (M (k2 p) (k2 p)) (M (vabs (s p)) (vabs (s p)))) (box R))))) :
    ratPos.nn (A (M (A (castN ratR 135) ratR.one) q) (N (M (A ratR.one ratR.one) (Z0Bound.X0 (stList R s))))) := by
  have w := WienerH2.wiener_h2 R s q hS
  rw [x0_st]
  apply PicardSize.nn_cancel q _ (CauchyBr.nn_of_posQ q pq) (QAbs.ne_of_pos q pq)
  generalize castN ratR 135 = C at w ⊢
  generalize wX R s = X at w ⊢
  exact PpLip.nn_eq (by lib_ring) w

end StateSize

#print axioms StateSize.sum_map
#print axioms StateSize.sum_congr
#print axioms StateSize.x0_st
#print axioms StateSize.d0_st
#print axioms StateSize.x0_h2
