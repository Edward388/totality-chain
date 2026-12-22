/-
  ns/MidStep.lean — T37 goal G795cnB-S6e3d (one Crank-Nicolson step with residual h^4 for small data): with
  nu' = nu/2, Z_u = X_u + h nu' D_u and 48 (4 Z_a) <= nu', some midpoint Picard iterate a' = b_{J+1} of ns/MidIter
  is a Crank-Nicolson step from a up to squared residual h^4 (stmt/NSCNR.CNStepE R nu h (pow4 h) a a') and stays
  in the ball Z_{a'} <= 2 Z_a. J is chosen with 2^J h^2 >= 2 Z(b_1 - b_0) (ns/PicardJ.j_pick); then the Wiener
  size W of the residual satisfies 2^(J+1) W <= Z(b_1 - b_0) (ns/MidRes.res_halve), so 4 W <= h^2, and the squared
  residual sum is at most W^2 <= h^4 (ns/ResSq.res_sq).
    tw_ge1, tw_ne    2^J >= 1, so 2^J is not zero
    mid_step         the statement
  Lean 4 core plus ns/MidRes, ns/ResSq, ns/PicardJ, hodge/QLe. Proofs by hand.
-/
import ns.MidRes
import ns.ResSq
import ns.PicardJ
import hodge.QLe

namespace MidStep
open Open.RQ LibRat LibRing GalerkinQ FlatV VAbs WienerImp MidNext

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

/-- **2^J >= 1.** -/
theorem tw_ge1 : ∀ j, ratPos.nn (A (HalveSeq.tw j) (N ratR.one))
  | 0 => CxBd.nn_eq _ ratR.zero (by show A ratR.one (N ratR.one) = ratR.zero; lib_ring) ratPos.nn_zero
  | j + 1 => by
    have ih := tw_ge1 j
    have t := HalveSeq.tw_nn j
    show ratPos.nn (A (A (HalveSeq.tw j) (HalveSeq.tw j)) (N ratR.one))
    generalize HalveSeq.tw j = w at ih t
    exact CxBd.nn_eq _ (A (A w (N ratR.one)) w) (by lib_ring) (ratPos.nn_add _ _ ih t)

/-- **2^J is not zero.** -/
theorem tw_ne (j : Nat) : HalveSeq.tw j ≠ zeroQ := fun h0 => by
  have g := tw_ge1 j
  rw [h0] at g
  obtain ⟨n, hn⟩ := g
  have hz : (A zeroQ (N ratR.one)).num = Int.negSucc 0 := rfl
  rw [hz] at hn
  exact Int.noConfusion hn

/-- **One Crank-Nicolson step with squared residual at most h^4 inside the ball.** -/
theorem mid_step (R : Nat) (h nu : Q) (hh : ratPos.nn h) (hnu : ratPos.nn nu)
    (hz : M nu GalerkinCN.halfQ ≠ zeroQ) (hh2 : M h h ≠ zeroQ)
    (a : K3 → V) (ha : ∀ q, inBox R q = false → a q = vz)
    (hsmall : ratPos.nn (A (M nu GalerkinCN.halfQ) (N (M c48
      (A (A (MidIter.Zm R h nu a) (MidIter.Zm R h nu a)) (A (MidIter.Zm R h nu a) (MidIter.Zm R h nu a))))))) :
    ∃ J, Open.NS.CNStepE R nu h (Open.NS.pow4 h) a (MidIter.midIt R h nu a (J + 1)) ∧
      ratPos.nn (A (A (MidIter.Zm R h nu a) (MidIter.Zm R h nu a)) (N (MidIter.Zm R h nu (MidIter.midIt R h nu a (J + 1))))) := by
  obtain ⟨J, hJ⟩ := PicardJ.j_pick (M h h) (MidIter.Zm R h nu (MidIter.eM R h nu a 0)) (ratPos.nn_mul _ _ hh hh) hh2
  refine ⟨J, ⟨MidIter.it_supp R h nu a ha (J + 1), ?_⟩, MidIter.ball R h nu hh hnu hz a ha hsmall (J + 1)⟩
  apply QLe.le_of_nn_sub
  have hr : ratPos.nn (A (MidIter.Zm R h nu (MidIter.eM R h nu a 0))
      (N (M (A (HalveSeq.tw J) (HalveSeq.tw J))
        (WienerRun.wn R (fun k => Open.NS.cnRes R nu h a (MidIter.midIt R h nu a (J + 1)) k))))) :=
    MidRes.res_halve R h nu hh hnu hz a ha hsmall J
  have hs : ratPos.nn (A (M (WienerRun.wn R (fun k => Open.NS.cnRes R nu h a (MidIter.midIt R h nu a (J + 1)) k))
      (WienerRun.wn R (fun k => Open.NS.cnRes R nu h a (MidIter.midIt R h nu a (J + 1)) k)))
      (N (qsum (box R) (fun k => vnorm2 (Open.NS.cnRes R nu h a (MidIter.midIt R h nu a (J + 1)) k))))) :=
    ResSq.res_sq R (fun k => Open.NS.cnRes R nu h a (MidIter.midIt R h nu a (J + 1)) k)
  have hW : ratPos.nn (WienerRun.wn R (fun k => Open.NS.cnRes R nu h a (MidIter.midIt R h nu a (J + 1)) k)) :=
    ResSq.lsum_nn (fun k => vabs (Open.NS.cnRes R nu h a (MidIter.midIt R h nu a (J + 1)) k)) (fun k => vabs_nn _) (box R)
  have ht := HalveSeq.tw_nn J
  have hH : ratPos.nn (M h h) := ratPos.nn_mul _ _ hh hh
  show ratPos.nn (A (M (M h h) (M h h))
    (N (qsum (box R) (fun k => vnorm2 (Open.NS.cnRes R nu h a (MidIter.midIt R h nu a (J + 1)) k)))))
  generalize qsum (box R) (fun k => vnorm2 (Open.NS.cnRes R nu h a (MidIter.midIt R h nu a (J + 1)) k)) = S at hs ⊢
  generalize WienerRun.wn R (fun k => Open.NS.cnRes R nu h a (MidIter.midIt R h nu a (J + 1)) k) = W at hr hs hW
  generalize MidIter.Zm R h nu (MidIter.eM R h nu a 0) = Z0 at hJ hr
  have tne := tw_ne J
  generalize HalveSeq.tw J = t at hJ hr ht tne
  generalize M h h = H at hJ hH ⊢
  have c1 : ratPos.nn (A H (N (A (A W W) (A W W)))) := by
    apply PicardSize.nn_cancel t _ ht tne
    exact CxBd.nn_eq _ (A (A (M t H) (N (A Z0 Z0))) (A (A Z0 (N (M (A t t) W))) (A Z0 (N (M (A t t) W)))))
      (by lib_ring) (ratPos.nn_add _ _ hJ (ratPos.nn_add _ _ hr hr))
  exact CxBd.nn_eq _ (A (M (A (A H (N (A (A W W) (A W W)))) (A (A W W) W)) (A H W)) (A (M W W) (N S))) (by lib_ring)
    (ratPos.nn_add _ _ (ratPos.nn_mul _ _ (ratPos.nn_add _ _ c1 (ratPos.nn_add _ _ (ratPos.nn_add _ _ hW hW) hW))
      (ratPos.nn_add _ _ hH hW)) hs)

end MidStep

#print axioms MidStep.tw_ge1
#print axioms MidStep.tw_ne
#print axioms MidStep.mid_step
