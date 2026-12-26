/-
  ns/Enst2DRun.lean — T37 goal G795cnB2-c (two-dimensional enstrophy along a run): for a sequence of fields
  a 0, a 1, ... of the two-dimensional class (ns/Plane2DS.TwoD) whose consecutive midpoints are real and whose
  residual term 2 sum |k|^2 <m_t, r_t> is at most b at every step, the enstrophy grows at most linearly,
      sum |k|^2 |a_t(k)|^2 <= sum |k|^2 |a_0(k)|^2 + t b,
  with no dependence on the stretching term (it vanishes in two dimensions, ns/Enst2DStep.enst2d_le).
    lin_iter     E (t + 1) <= E t + b for all t gives E t <= E 0 + t b
    enst2d_run   the statement
  Lean 4 core plus ns/Enst2DStep. Proofs by hand.
-/
import ns.Enst2DStep

namespace Enst2DRun
open LibRat LibRing GalerkinQ FlatV GalerkinCN Triad2D Plane2DS Enst2DStep Open.NS

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

/-- **Linear growth from one-step growth at most b.** -/
theorem lin_iter (E : Nat → Q) (b : Q) (h : ∀ t, ratPos.nn (A (A (E t) b) (N (E (t + 1))))) :
    ∀ t, ratPos.nn (A (A (E 0) (M (castN ratR t) b)) (N (E t)))
  | 0 => PpLip.nn_eq (show A (A (E 0) (M (castN ratR 0) b)) (N (E 0)) = ratR.zero by
      show A (A (E 0) (M ratR.zero b)) (N (E 0)) = ratR.zero
      lib_ring) ratPos.nn_zero
  | t + 1 => by
    have ih := lin_iter E b h t
    have st := h t
    refine PpLip.nn_eq ?_ (ratPos.nn_add _ _ ih st)
    show A (A (E 0) (M (A ratR.one (castN ratR t)) b)) (N (E (t + 1)))
      = A (A (A (E 0) (M (castN ratR t) b)) (N (E t))) (A (A (E t) b) (N (E (t + 1))))
    lib_ring

/-- **Two-dimensional enstrophy grows at most linearly along a run with small residual terms.** -/
theorem enst2d_run (R : Nat) (ν h b : Q) (hν : ratPos.nn ν) (hh : ratPos.nn h) (a : Nat → K3 → V)
    (ψ : Nat → K3 → Cx) (ha : ∀ t, TwoD (a t) (ψ t))
    (hR : ∀ t k, vconj (mid (a t) (a (t + 1)) k) = mid (a t) (a (t + 1)) (kneg k))
    (hb : ∀ t, ratPos.nn (A b (N (M (qI 2)
      (lsumK (fun k => M (k2 k) (vdot (mid (a t) (a (t + 1)) k) (cnRes R ν h (a t) (a (t + 1)) k))) (box R)))))) :
    ∀ t, ratPos.nn (A (A (lsumK (fun k => M (k2 k) (vnorm2 (a 0 k))) (box R)) (M (castN ratR t) b))
      (N (lsumK (fun k => M (k2 k) (vnorm2 (a t k))) (box R)))) :=
  lin_iter (fun t => lsumK (fun k => M (k2 k) (vnorm2 (a t k))) (box R)) b (fun t => by
    show ratPos.nn (A (A (lsumK (fun k => M (k2 k) (vnorm2 (a t k))) (box R)) b)
      (N (lsumK (fun k => M (k2 k) (vnorm2 (a (t + 1) k))) (box R))))
    have s := enst2d_le R ν h hν hh (a t) (a (t + 1)) (ψ t) (ψ (t + 1)) (ha t) (ha (t + 1)) (hR t)
    have bt := hb t
    revert s bt
    generalize lsumK (fun k => M (k2 k) (vnorm2 (a t k))) (box R) = E
    generalize lsumK (fun k => M (k2 k) (vnorm2 (a (t + 1) k))) (box R) = E'
    generalize M (qI 2) (lsumK (fun k => M (k2 k) (vdot (mid (a t) (a (t + 1)) k) (cnRes R ν h (a t) (a (t + 1)) k)))
      (box R)) = X
    intro s bt
    exact PpLip.nn_eq (by lib_ring) (ratPos.nn_add _ _ s bt))

end Enst2DRun

#print axioms Enst2DRun.lin_iter
#print axioms Enst2DRun.enst2d_run
