/-
  ym/LossLim — T45, CL1-b3, step 4b, route 3, step 3-5b1d: the loss of the doubling decreases quadratically.
  A(t) is the partition function of the box with t time steps, for any signs inside the slice; the loss at t is the bound C of A(t/2)² ≤ C A(t).
    an_anti    2 (A(t)² − A(2t)) ≤ (A(t/2)² − A(t))²      up to vanishing errors (ym/LimLe), from ym/AntiTr
    loss_sq    **if A(t/2)² ≤ (1 + d) A(t) then 2 A(t)² ≤ 2 A(2t) + d² A(t)²**
  So a loss 1 + d becomes at most 1 / (1 − d²/2) after one doubling of the time side; no constant depends on the sides of the slice.
  The bound of the loss of a first box is a hypothesis.  Lean 4 core only, no axioms.
-/
import ym.AntiTr
import ym.SideLim

namespace LossLim

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.RatORing SliceKer SliceFlux SliceTwist LatKer BoxKer TrunProd TrBox TrFlux LimLe GSeq BoxIter SliceIter BoxDbl SideLim
open RadMom (ab)
open ExpRat (cfQ)
open TimeLay (pr)
open YMChain (Pos)

/-! ## products of sequences that are nonnegative up to vanishing errors -/

theorem nn_prod (a b : Sq) (ha : Bd a) (hb : Bd b) (h : Le (fun _ => ratR.zero) a) (k : Le (fun _ => ratR.zero) b) : Le (fun _ => ratR.zero) (fun m => ratR.mul (a m) (b m)) := fun δ hδ => by
  obtain ⟨A, A0, hA⟩ := ha
  obtain ⟨B, B0, hB⟩ := hb
  have k0 := add_nn _ _ (add_nn _ _ A0 B0) hδ.1
  obtain ⟨e, he, e2⟩ := part (ratR.add ratR.one (ratR.add (ratR.add A B) δ)) δ (pos_add _ _ one_pos k0) hδ
  have e1 : ratO.le ratR.zero (ratR.add ratR.one (ratR.neg e)) := by
    have p : ratO.le ratR.zero (ratR.mul δ (ratR.add ratR.one (ratR.neg e))) := by
      refine ratO.le_trans _ _ _ (add_nn _ _ he.1 (ratO.mul_nonneg _ _ (add_nn _ _ A0 B0) he.1)) (R2aAbs.leq ratR ratO _ _ ?_)
      refine Eq.trans (b := ratR.add (ratR.mul (ratR.add ratR.one (ratR.add (ratR.add A B) δ)) e) (ratR.neg (ratR.mul δ e))) (by lib_ring) ?_
      rw [e2]
      lib_ring
    exact B2Box.nn_cancel ratR ratO _ _ hδ p
  obtain ⟨m, hm⟩ := h e he
  obtain ⟨m', hm'⟩ := k e he
  refine ⟨m + m', fun i => ?_⟩
  have p := hm (m' + i)
  have q := hm' (m + i)
  rw [← (two_ix m m' i).1] at p
  rw [← (two_ix m m' i).2] at q
  have r := ratO.mul_nonneg _ _ p q
  have s := ratO.mul_nonneg _ _ he.1 (add_nn _ _ (UVRec.to_sub ratR ratO _ _ (hA (m + m' + i)).1) (UVRec.to_sub ratR ratO _ _ (hB (m + m' + i)).1))
  have t := add_nn _ _ (ratO.mul_nonneg _ _ he.1 e1) (ratO.mul_nonneg _ _ he.1 hδ.1)
  show ratO.le ratR.zero (ratR.add (ratR.mul (a (m + m' + i)) (b (m + m' + i))) δ)
  refine ratO.le_trans _ _ _ (add_nn _ _ (add_nn _ _ r s) t) (R2aAbs.leq ratR ratO _ _ ?_)
  refine Eq.trans ?_ (congrArg (ratR.add (ratR.mul (a (m + m' + i)) (b (m + m' + i)))) e2)
  lib_ring

/-- squares of sequences that are nonnegative up to vanishing errors -/
theorem sq_mono (x y : Sq) (bx : Bd x) (bY : Bd y) (h0 : Le (fun _ => ratR.zero) x) (h : Le x y) : Le (fun m => ratR.mul (x m) (x m)) (fun m => ratR.mul (y m) (y m)) := by
  have bn : Bd (fun m => ratR.mul (ratR.neg ratR.one) (x m)) := bd_mul _ _ (bd_const _) bx
  have d : Le (fun _ => ratR.zero) (fun m => ratR.add (y m) (ratR.mul (ratR.neg ratR.one) (x m))) :=
    le_tran _ _ _ (le_eq _ _ (fun m => by lib_ring)) (le_add _ _ _ _ h (le_ref (fun m => ratR.mul (ratR.neg ratR.one) (x m))))
  have s : Le (fun _ => ratR.zero) (fun m => ratR.add (y m) (x m)) :=
    le_tran _ _ _ (le_eq _ (fun _ => ratR.add ratR.zero ratR.zero) (fun _ => by lib_ring)) (le_add _ _ _ _ (le_tran _ _ _ h0 h) h0)
  have p := le_add _ _ _ _ (nn_prod _ _ (bd_add _ _ bY bn) (bd_add _ _ bY bx) d s) (le_ref (fun m => ratR.mul (x m) (x m)))
  exact le_tran _ _ _ (le_eq _ _ (fun m => by lib_ring)) (le_tran _ _ _ p (le_eq _ _ (fun m => by lib_ring)))

section
variable (L : Tr) (g : Q) (σ : Tr → Nat × Nat → Q) (hg : ratO.le ratR.zero g) (hσ : ∀ z p, ab ratR ratO (σ z p) ratR.one)

/-- a² − b -/
def Ls (a b : Sq) : Sq := fun m => ratR.add (ratR.mul (a m) (a m)) (ratR.mul (ratR.neg ratR.one) (b m))

theorem ls_cl (a b z w : Sq) (ha : Eq2 a z) (hb : Eq2 b w) (bz : Bd z) (bw : Bd w) : Eq2 (Ls a b) (Ls z w) := add_cl _ _ _ _ (mul_cl _ _ _ _ ha ha bz bz) (cl_const _ _ _ hb bw)

theorem ls_bd (z w : Sq) (bz : Bd z) (bw : Bd w) : Bd (Ls z w) := bd_add _ _ (bd_mul _ _ bz bz) (bd_mul _ _ (bd_const _) bw)

theorem sc_anti (a w y x : Q) (h : ratO.le (ratR.mul (ratR.add ratR.one ratR.one) (ratR.add (ratR.mul y y) (ratR.neg x))) (ratR.mul (ratR.add (ratR.mul w w) (ratR.neg y)) (ratR.add (ratR.mul w w) (ratR.neg y)))) :
    ratO.le (ratR.mul (ratR.add ratR.one ratR.one) (ratR.add (ratR.mul (ratR.mul (ratR.mul a a) y) (ratR.mul (ratR.mul a a) y)) (ratR.mul (ratR.neg ratR.one) (ratR.mul (ratR.mul (ratR.mul a a) (ratR.mul a a)) x))))
      (ratR.mul (ratR.add (ratR.mul (ratR.mul a w) (ratR.mul a w)) (ratR.mul (ratR.neg ratR.one) (ratR.mul (ratR.mul a a) y))) (ratR.add (ratR.mul (ratR.mul a w) (ratR.mul a w)) (ratR.mul (ratR.neg ratR.one) (ratR.mul (ratR.mul a a) y)))) := by
  have q := LimLe.le_mulr _ _ _ (SphPos.sq0 (ratR.mul a a)) h
  refine ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ ?_) (ratO.le_trans _ _ _ q (R2aAbs.leq ratR ratO _ _ ?_))
  · lib_ring
  · lib_ring

include hg hσ in
/-- **the differences A(t/2)² − A(t) are at least squared, with the factor 1/2** -/
theorem an_anti (r : Nat) : Le (fun m => ratR.mul (ratR.add ratR.one ratR.one) (Ls (An L g σ (dd (dd r))) (An L g σ (dd (dd (dd r)))) m))
    (fun m => ratR.mul (Ls (An L g σ (dd r)) (An L g σ (dd (dd r))) m) (Ls (An L g σ (dd r)) (An L g σ (dd (dd r))) m)) := by
  have c := ta_cl L g σ hg hσ
  have b := an_bd L g σ hg hσ
  refine le_tr (fun m => ratR.mul (ratR.add ratR.one ratR.one) (Ls (ta' L g σ (dd (dd r))) (ta' L g σ (dd (dd (dd r)))) m))
    (fun m => ratR.mul (Ls (ta' L g σ (dd r)) (ta' L g σ (dd (dd r))) m) (Ls (ta' L g σ (dd r)) (ta' L g σ (dd (dd r))) m)) _ _ (fun m => ?_)
    (cl_const _ _ _ (ls_cl _ _ _ _ (c _) (c _) (b _) (b _)) (ls_bd _ _ (b _) (b _)))
    (mul_cl _ _ _ _ (ls_cl _ _ _ _ (c _) (c _) (b _) (b _)) (ls_cl _ _ _ _ (c _) (c _) (b _) (b _)) (ls_bd _ _ (b _) (b _)) (ls_bd _ _ (b _) (b _)))
  have q := AntiTr.anti_dbl (Sl L) (Vm L g σ m) (vsy L g σ m) r
  have e1 : pr (fun _ => cfQ (od m)) (dd (dd (dd r)) + 1) = ratR.mul (pr (fun _ => cfQ (od m)) (dd (dd r) + 1)) (pr (fun _ => cfQ (od m)) (dd (dd r) + 1)) := prs (dd r) _
  have e2 : pr (fun _ => cfQ (od m)) (dd (dd r) + 1) = ratR.mul (pr (fun _ => cfQ (od m)) (dd r + 1)) (pr (fun _ => cfQ (od m)) (dd r + 1)) := prs r _
  unfold Ls ta'
  rw [e1, e2]
  exact sc_anti _ _ _ _ q

variable (hL : 1 < L.1 ∧ 1 < L.2.1 ∧ 1 < L.2.2)

include hg hσ in
/-- A(t) ≤ A(t/2)² -/
theorem ls_nn (r : Nat) : Le (fun _ => ratR.zero) (Ls (An L g σ (dd r)) (An L g σ (dd (dd r)))) := by
  have q : Le (An L g σ (dd (dd r))) (fun m => ratR.mul (An L g σ (dd r) m) (An L g σ (dd r) m)) := an_dbl L g σ hg hσ r
  have a := le_add _ _ _ _ q (le_ref (fun m => ratR.mul (ratR.neg ratR.one) (An L g σ (dd (dd r)) m)))
  refine le_tran _ _ _ (le_eq _ _ (fun m => ?_)) a
  lib_ring

include hg hσ in
/-- **the loss after one doubling** -/
theorem loss_sq (d : Q) (r : Nat) (h : Loss L g σ (ratR.add ratR.one d) r) :
    Le (fun m => ratR.mul (ratR.add ratR.one ratR.one) (ratR.mul (An L g σ (dd (dd r)) m) (An L g σ (dd (dd r)) m)))
      (fun m => ratR.add (ratR.mul (ratR.add ratR.one ratR.one) (An L g σ (dd (dd (dd r))) m)) (ratR.mul (ratR.mul d d) (ratR.mul (An L g σ (dd (dd r)) m) (An L g σ (dd (dd r)) m)))) := by
  have b := an_bd L g σ hg hσ
  have k : Le (Ls (An L g σ (dd r)) (An L g σ (dd (dd r)))) (fun m => ratR.mul d (An L g σ (dd (dd r)) m)) := by
    have a := le_add _ _ _ _ h (le_ref (fun m => ratR.mul (ratR.neg ratR.one) (An L g σ (dd (dd r)) m)))
    exact le_tran _ _ _ a (le_eq _ _ (fun m => by lib_ring))
  have s := le_tran _ _ _ (an_anti L g σ hg hσ r) (sq_mono _ _ (ls_bd _ _ (b _) (b _)) (bd_mul _ _ (bd_const d) (b _)) (ls_nn L g σ hg hσ r) k)
  have t := le_add _ _ _ _ s (le_ref (fun m => ratR.mul (ratR.add ratR.one ratR.one) (An L g σ (dd (dd (dd r))) m)))
  refine le_tran _ _ _ (le_eq _ _ (fun m => ?_)) (le_tran _ _ _ t (le_eq _ _ (fun m => ?_)))
  · unfold Ls
    lib_ring
  · lib_ring

end

end LossLim

#print axioms LossLim.nn_prod
#print axioms LossLim.sq_mono
#print axioms LossLim.an_anti
#print axioms LossLim.loss_sq
