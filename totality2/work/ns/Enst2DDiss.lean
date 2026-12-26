/-
  ns/Enst2DDiss.lean — T37 goal G795cnB2-c (two-dimensional enstrophy, keeping the dissipation): for one
  Crank-Nicolson step a -> a' of the two-dimensional class (ns/Plane2DS.TwoD) with real midpoint, viscosity ν and
  step h,
      2 h ν sum |k|^2 |a'_k|^2  <=  2 h ν sum |k|^2 |a_k|^2 + sum |r_k|^2,
  where r is the CN residual (stmt/NSCNR.cnRes). The residual enters only through its squared norm, with no factor
  |k|^2, so the bound does not depend on the truncation R: the residual term 2 sum |k|^2 <m, r> of the enstrophy
  identity (ns/CNEnstQ.enst_id) is absorbed by the dissipation 4 h^2 ν sum ν |k|^4 |m|^2 through Young's
  inequality with weight c_k = 2 h ν |k|^2 (ns/CNEnergyQ.young_mode), and the stretching term vanishes in two
  dimensions (ns/Enst2DStep.stretch_zero). Along a run with sum |r_t|^2 <= ε at every step,
      2 h ν E_t <= 2 h ν E_0 + t ε.
    P            the combination 4 h^2 ν x + y - 4 h ν z
    mode_P       Young's inequality at one mode, written as P
    sum_P        P commutes with sums over a list
    enst2d_diss  the one-step statement
    enst2d_runD  the run statement
  Lean 4 core plus ns/Enst2DRun. Proofs by hand.
-/
import ns.Enst2DRun

namespace Enst2DDiss
open LibRat LibRing GalerkinQ FlatV GalerkinCN Triad2D Plane2DS Enst2DStep Open.NS

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

/-- 2 h ν (2 h x) + y - 2 h ν (2 z). -/
def P (h ν x y z : Q) : Q :=
  A (A (M (M (M (qI 2) (M h ν)) (M (qI 2) h)) x) y) (N (M (M (qI 2) (M h ν)) (M (qI 2) z)))

/-- **Young's inequality at one mode with weight c = 2 h ν w, written as P.** -/
theorem mode_P (m r : V) (h ν κ w : Q) (hκ : κ = M ν w) :
    A (A (M (M (M (M (qI 2) (M h ν)) w) (M (M (qI 2) (M h ν)) w)) (vnorm2 m)) (vnorm2 r))
      (N (M (M (qI 2) (M (M (qI 2) (M h ν)) w)) (vdot m r)))
    = P h ν (M κ (M w (vnorm2 m))) (vnorm2 r) (M w (vdot m r)) := by
  rw [hκ]
  unfold P
  generalize vnorm2 m = x
  generalize vnorm2 r = y
  generalize vdot m r = z
  generalize qI 2 = q
  lib_ring

/-- **P commutes with sums.** -/
theorem sum_P (h ν : Q) (f1 f2 f3 : K3 → Q) : ∀ l : List K3,
    lsumK (fun k => P h ν (f1 k) (f2 k) (f3 k)) l = P h ν (lsumK f1 l) (lsumK f2 l) (lsumK f3 l)
  | [] => by
    show ratR.zero = P h ν ratR.zero ratR.zero ratR.zero
    unfold P
    generalize qI 2 = q
    lib_ring
  | k :: l => by
    show A (P h ν (f1 k) (f2 k) (f3 k)) (lsumK (fun k => P h ν (f1 k) (f2 k) (f3 k)) l)
      = P h ν (A (f1 k) (lsumK f1 l)) (A (f2 k) (lsumK f2 l)) (A (f3 k) (lsumK f3 l))
    rw [sum_P h ν f1 f2 f3 l]
    unfold P
    generalize qI 2 = q
    lib_ring

/-- **One step: 2 h ν E' <= 2 h ν E + sum |r|^2 in two dimensions.** -/
theorem enst2d_diss (R : Nat) (ν h : Q) (a a' : K3 → V) (ψ ψ' : K3 → Cx) (ha : TwoD a ψ) (ha' : TwoD a' ψ')
    (hR : ∀ k, vconj (mid a a' k) = mid a a' (kneg k)) :
    ratPos.nn (A (A (M (M (qI 2) (M h ν)) (lsumK (fun k => M (k2 k) (vnorm2 (a k))) (box R)))
        (lsumK (fun k => vnorm2 (cnRes R ν h a a' k)) (box R)))
      (N (M (M (qI 2) (M h ν)) (lsumK (fun k => M (k2 k) (vnorm2 (a' k))) (box R))))) := by
  have hy : ratPos.nn (lsumK (fun k => P h ν (M (mulQ ν (k2 k)) (M (k2 k) (vnorm2 (mid a a' k))))
      (vnorm2 (cnRes R ν h a a' k)) (M (k2 k) (vdot (mid a a' k) (cnRes R ν h a a' k)))) (box R)) :=
    CNEnergyBox.lsum_nn _ (fun k => PpLip.nn_eq
      (mode_P (mid a a' k) (cnRes R ν h a a' k) h ν (mulQ ν (k2 k)) (k2 k) rfl).symm
      (CNEnergyQ.young_mode _ _ _)) (box R)
  rw [sum_P] at hy
  rw [CNEnstQ.enst_id R ν h a a', stretch_zero R (mid a a') _ (mid_twoD a a' ψ ψ' ha ha') hR]
  revert hy
  generalize lsumK (fun k => M (k2 k) (vnorm2 (a k))) (box R) = E
  generalize lsumK (fun k => M (mulQ ν (k2 k)) (M (k2 k) (vnorm2 (mid a a' k)))) (box R) = D
  generalize lsumK (fun k => vnorm2 (cnRes R ν h a a' k)) (box R) = S
  generalize lsumK (fun k => M (k2 k) (vdot (mid a a' k) (cnRes R ν h a a' k))) (box R) = Rs
  intro hy
  refine PpLip.nn_eq ?_ hy
  unfold P CNEnstQ.G4
  generalize qI 2 = q
  lib_ring

/-- **Along a run: 2 h ν E_t <= 2 h ν E_0 + t ε when every step has sum |r|^2 <= ε.** -/
theorem enst2d_runD (R : Nat) (ν h ε : Q) (a : Nat → K3 → V) (ψ : Nat → K3 → Cx) (ha : ∀ t, TwoD (a t) (ψ t))
    (hR : ∀ t k, vconj (mid (a t) (a (t + 1)) k) = mid (a t) (a (t + 1)) (kneg k))
    (hb : ∀ t, ratPos.nn (A ε (N (lsumK (fun k => vnorm2 (cnRes R ν h (a t) (a (t + 1)) k)) (box R))))) :
    ∀ t, ratPos.nn (A (A (M (M (qI 2) (M h ν)) (lsumK (fun k => M (k2 k) (vnorm2 (a 0 k))) (box R)))
        (M (castN ratR t) ε))
      (N (M (M (qI 2) (M h ν)) (lsumK (fun k => M (k2 k) (vnorm2 (a t k))) (box R))))) := by
  have step : ∀ t, ratPos.nn (A (A (M (M (qI 2) (M h ν)) (lsumK (fun k => M (k2 k) (vnorm2 (a t k))) (box R))) ε)
      (N (M (M (qI 2) (M h ν)) (lsumK (fun k => M (k2 k) (vnorm2 (a (t + 1) k))) (box R))))) := by
    intro t
    have d := enst2d_diss R ν h (a t) (a (t + 1)) (ψ t) (ψ (t + 1)) (ha t) (ha (t + 1)) (hR t)
    have s := ratPos.nn_add _ _ d (hb t)
    revert s
    generalize M (M (qI 2) (M h ν)) (lsumK (fun k => M (k2 k) (vnorm2 (a t k))) (box R)) = X
    generalize M (M (qI 2) (M h ν)) (lsumK (fun k => M (k2 k) (vnorm2 (a (t + 1) k))) (box R)) = Y
    generalize lsumK (fun k => vnorm2 (cnRes R ν h (a t) (a (t + 1)) k)) (box R) = S
    intro s
    refine PpLip.nn_eq ?_ s
    lib_ring
  exact Enst2DRun.lin_iter (fun t => M (M (qI 2) (M h ν)) (lsumK (fun k => M (k2 k) (vnorm2 (a t k))) (box R))) ε step

end Enst2DDiss

#print axioms Enst2DDiss.mode_P
#print axioms Enst2DDiss.sum_P
#print axioms Enst2DDiss.enst2d_diss
#print axioms Enst2DDiss.enst2d_runD
