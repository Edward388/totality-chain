/-
  ns/ResSq.lean — T37 goal G795cnB-S6e3c (from the Wiener size to the squared residual of CNStepE): for every
  field r on the box,
      sum_box |r_k|^2 <= (sum_box |r_k|_1)^2                (|.|^2 = vnorm2, |.|_1 = vabs),
  so a Crank-Nicolson residual of Wiener size at most w has squared sum at most w^2 (stmt/NSCNR.CNStepE).
    abs_sq, sq_le_abs     |x| |x| = x x
    sq2                   (U + V)^2 >= u + v when U^2 >= u, V^2 >= v, U, V >= 0
    vnorm_le              vnorm2 v <= (vabs v)^2
    lsum_nn, lsum_sq      the same for sums over a list
    res_sq                the statement
  Lean 4 core plus ns/WienerRun, ns/VAbs. Proofs by hand.
-/
import ns.WienerRun
import ns.VAbs

namespace ResSq
open Open.RQ LibRat LibRing GalerkinQ FlatV VAbs

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

/-- **|x| |x| = x x.** -/
theorem abs_sq (x : Q) : M (absQ x) (absQ x) = M x x := by
  cases LoClamp.abs_cases x with
  | inl e => rw [e.1]
  | inr e =>
    rw [e.1]
    lib_ring

/-- **x x <= |x| |x|.** -/
theorem sq_le_abs (x : Q) : ratPos.nn (A (M (absQ x) (absQ x)) (N (M x x))) := by
  rw [abs_sq x]
  exact CxBd.nn_eq _ ratR.zero (by lib_ring) ratPos.nn_zero

/-- **(U + V)^2 >= u + v when U^2 >= u, V^2 >= v and U, V >= 0.** -/
theorem sq2 (u v U V : Q) (hU : ratPos.nn U) (hV : ratPos.nn V) (hu : ratPos.nn (A (M U U) (N u)))
    (hv : ratPos.nn (A (M V V) (N v))) : ratPos.nn (A (M (A U V) (A U V)) (N (A u v))) :=
  CxBd.nn_eq _ (A (A (A (M U U) (N u)) (A (M V V) (N v))) (A (M U V) (M U V))) (by lib_ring)
    (ratPos.nn_add _ _ (ratPos.nn_add _ _ hu hv)
      (ratPos.nn_add _ _ (ratPos.nn_mul _ _ hU hV) (ratPos.nn_mul _ _ hU hV)))

/-- **vnorm2 v <= (vabs v)^2.** -/
theorem vnorm_le (v : V) : ratPos.nn (A (M (vabs v) (vabs v)) (N (vnorm2 v))) := by
  have t1 := sq2 _ _ _ _ (abs_nn' v.x.re) (abs_nn' v.x.im) (sq_le_abs v.x.re) (sq_le_abs v.x.im)
  have t2 := sq2 _ _ _ _ (ratPos.nn_add _ _ (abs_nn' v.x.re) (abs_nn' v.x.im)) (abs_nn' v.y.re) t1 (sq_le_abs v.y.re)
  have t3 := sq2 _ _ _ _ (ratPos.nn_add _ _ (ratPos.nn_add _ _ (abs_nn' v.x.re) (abs_nn' v.x.im)) (abs_nn' v.y.re))
    (abs_nn' v.y.im) t2 (sq_le_abs v.y.im)
  have t4 := sq2 _ _ _ _ (ratPos.nn_add _ _ (ratPos.nn_add _ _ (ratPos.nn_add _ _ (abs_nn' v.x.re) (abs_nn' v.x.im))
    (abs_nn' v.y.re)) (abs_nn' v.y.im)) (abs_nn' v.z.re) t3 (sq_le_abs v.z.re)
  have t5 := sq2 _ _ _ _ (ratPos.nn_add _ _ (ratPos.nn_add _ _ (ratPos.nn_add _ _ (ratPos.nn_add _ _ (abs_nn' v.x.re)
    (abs_nn' v.x.im)) (abs_nn' v.y.re)) (abs_nn' v.y.im)) (abs_nn' v.z.re)) (abs_nn' v.z.im) t4 (sq_le_abs v.z.im)
  have e : vnorm2 v = A (A (A (A (A (M v.x.re v.x.re) (M v.x.im v.x.im)) (M v.y.re v.y.re)) (M v.y.im v.y.im))
      (M v.z.re v.z.re)) (M v.z.im v.z.im) := by
    show A (A (A (M v.x.re v.x.re) (M v.x.im v.x.im)) (A (M v.y.re v.y.re) (M v.y.im v.y.im)))
        (A (M v.z.re v.z.re) (M v.z.im v.z.im))
      = A (A (A (A (A (M v.x.re v.x.re) (M v.x.im v.x.im)) (M v.y.re v.y.re)) (M v.y.im v.y.im))
        (M v.z.re v.z.re)) (M v.z.im v.z.im)
    lib_ring
  exact CxBd.nn_eq _ _ (congrArg (fun w => A (M (vabs v) (vabs v)) (N w)) e) t5

/-- **Sums of nonnegative terms are nonnegative.** -/
theorem lsum_nn (f : K3 → Q) (hf : ∀ k, ratPos.nn (f k)) : ∀ l : List K3, ratPos.nn (lsumK f l)
  | [] => ratPos.nn_zero
  | k :: l => ratPos.nn_add _ _ (hf k) (lsum_nn f hf l)

/-- **sum g <= (sum f)^2 when g <= f^2 termwise and f >= 0.** -/
theorem lsum_sq (f g : K3 → Q) (hf : ∀ k, ratPos.nn (f k)) (hg : ∀ k, ratPos.nn (A (M (f k) (f k)) (N (g k)))) :
    ∀ l : List K3, ratPos.nn (A (M (lsumK f l) (lsumK f l)) (N (lsumK g l)))
  | [] => CxBd.nn_eq _ ratR.zero (by show A (M ratR.zero ratR.zero) (N ratR.zero) = ratR.zero; lib_ring) ratPos.nn_zero
  | k :: l => sq2 _ _ _ _ (hf k) (lsum_nn f hf l) (hg k) (lsum_sq f g hf hg l)

/-- **The squared residual sum is at most the square of the Wiener size.** -/
theorem res_sq (R : Nat) (r : K3 → V) :
    ratPos.nn (A (M (WienerRun.wn R r) (WienerRun.wn R r)) (N (qsum (box R) (fun k => vnorm2 (r k))))) := by
  rw [qsum_lsum]
  exact lsum_sq (fun k => vabs (r k)) (fun k => vnorm2 (r k)) (fun k => vabs_nn (r k)) (fun k => vnorm_le (r k)) (box R)

end ResSq

#print axioms ResSq.abs_sq
#print axioms ResSq.sq_le_abs
#print axioms ResSq.sq2
#print axioms ResSq.vnorm_le
#print axioms ResSq.lsum_nn
#print axioms ResSq.lsum_sq
#print axioms ResSq.res_sq
