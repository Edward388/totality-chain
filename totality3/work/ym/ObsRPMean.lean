/-
  ym/ObsRPMean — T45, CL3, local observables, step 11, for the means: reflection positivity of the normalised means in all boxes with
  sides sd a = 4 a + 4, hence of the infinite volume values.
    oT         a product of plaquettes of the slices as a product of plaquettes of the box
    time_ex    for n + m + 1 ≤ 2 t the box with sd t time steps has room for the observable, its reflection and 2 n + 1 free steps between
    rp_mean    **Σ Σ c d (mean of (reflection of l) l') ≥ 0 in the limit of the truncation**, in every such box, for every coupling
  The means are those of ym/ObsVal; the number 2 n + 1 of free steps and the observables do not depend on the box, so with ObsVal.inf_obs
  the infinite volume values are reflection positive as well.  Lean 4 core only, no axioms.
-/
import ym.ObsRPSum
import ym.ObsVal

namespace ObsRPMean

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.RatORing BoxKer StepAct TrBox LimLe GSeq
open TwistBox (St pls sg)
open RadMom (ab)
open YMChain (Pos)
open BoxDbl (b2)
open ClosedStep (sd F0)
open FluxSwap (PF s0 s0_ab)
open ObsBox (Ob Ok oq)
open ObsSwap (Oz OkS qo tO k_o)
open ObsVal (mo)
open ObsRP (rm)
open ObsRPSum (Lc sf sf_ext sf_mul tl rm_ok rp_box)

/-- the plaquettes of the slices as plaquettes of the box -/
def oT : Ob → Oz
  | [] => []
  | e :: l => ((e.1.1, e.1.2.1, e.1.2.2, e.2.1), e.2.2) :: oT l

theorem t_o : ∀ l : Ob, tO (oT l) = l
  | [] => rfl
  | e :: l => congrArg (fun x => e :: x) (t_o l)

theorem ot_ok (L : Tr) (t : Nat) : ∀ l : Ob, Ok L t l → OkS (bx L t) (oT l)
  | [], _ => fun _ h => nomatch h
  | e :: l, hl => fun a ha => by
    have h1 := hl e (List.Mem.head _)
    cases ha with
    | head => exact ⟨⟨h1.1.1, h1.1.2.1, h1.1.2.2, Nat.lt_succ_of_le h1.2.1⟩, ObsBox.pl_mem _ h1.2.2⟩
    | tail _ h => exact ot_ok L t l (ObsBox.ok_tl L t e l hl) a h

/-- **room in the time direction** -/
theorem time_ex (n m t : Nat) (h : n + m + 1 ≤ t + t) : ∃ n', n' + n' + 1 + 1 + tl n m + 1 = sd t := by
  obtain ⟨n', e⟩ := LibNatSub.le_ex h
  refine ⟨n', ?_⟩
  show n' + n' + 1 + 1 + (m + 1 + 1 + (n + n + 1 + m)) + 1 = t + t + 1 + (t + t + 1) + 1 + 1
  rw [e]
  lib_nat

/-- a sequence that is nonnegative in the limit stays so after multiplication by numbers in [0, 1] -/
theorem le_w (X w : Sq) (h : Le (fun _ => ratR.zero) X) (h0 : ∀ q, ratO.le ratR.zero (w q)) (h1 : ∀ q, ratO.le (w q) ratR.one) : Le (fun _ => ratR.zero) (fun q => ratR.mul (w q) (X q)) := fun δ hδ => by
  obtain ⟨m, hm⟩ := h δ hδ
  refine ⟨m, fun i => ?_⟩
  have a := ratO.mul_nonneg _ _ (h0 (m + i)) (hm i)
  have b := GramCorr.mr _ _ _ (h1 (m + i)) hδ.1
  show ratO.le ratR.zero (ratR.add (ratR.mul (w (m + i)) (X (m + i))) δ)
  have a' : ratO.le ratR.zero (ratR.mul (w (m + i)) (ratR.add (X (m + i)) δ)) := a
  generalize w (m + i) = u at *
  generalize X (m + i) = x at *
  refine ratO.le_trans _ _ _ a' (ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ (show _ = ratR.add (ratR.mul u x) (ratR.mul u δ) by lib_ring)) (ratO.add_le_add _ _ _ _ (ratO.le_refl _) ?_))
  exact ratO.le_trans _ _ _ b (R2aAbs.leq ratR ratO _ _ (ratR.one_mul δ))

/-- **reflection positivity of the means** -/
theorem rp_mean (g : Q) (hg : ratO.le ratR.zero g) (a b d t n n' m : Nat) (ht : n' + n' + 1 + 1 + tl n m + 1 = sd t) (F : Lc) (hF : ∀ e, e ∈ F → Ok (sd a, sd b, sd d) m e.2) :
    Le (fun _ => ratR.zero) (fun q => sf F (fun l => sf F (fun l2 => mo g (sd a, sd b, sd d, sd t) (oT (rm n m l l2)) q))) := by
  have ge := (MeanStep.pf_ge g hg a b d t).ge
  rw [← ht] at ge ⊢
  have h := le_w _ (fun q => invQ (PF (sd a, sd b, sd d, n' + n' + 1 + 1 + tl n m + 1) F0 (b2 g) q)) (rp_box (sd a, sd b, sd d) g s0 hg s0_ab n n' m F hF)
    (fun q => inv_nn _ (InfMean.ge_pos _ (ge q))) (fun q => (InfMean.inv_ab _ (ge q)).1)
  intro δ hδ
  obtain ⟨m0, hm⟩ := h δ hδ
  refine ⟨m0, fun i => ?_⟩
  refine ratO.le_trans _ _ _ (hm i) (ratO.add_le_add _ _ _ _ (R2aAbs.leq ratR ratO _ _ ?_) (ratO.le_refl δ))
  generalize m0 + i = q
  show ratR.mul (invQ (PF (sd a, sd b, sd d, n' + n' + 1 + 1 + tl n m + 1) F0 (b2 g) q)) (sf F (fun l => sf F (fun l2 => oq (sd a, sd b, sd d) g s0 (n' + n' + 1 + 1 + tl n m) (rm n m l l2) q))) = _
  rw [← sf_mul]
  refine sf_ext _ _ F (fun e he => ?_)
  show ratR.mul _ (sf F (fun l2 => oq (sd a, sd b, sd d) g s0 (n' + n' + 1 + 1 + tl n m) (rm n m e.2 l2) q)) = sf F (fun l2 => mo g (sd a, sd b, sd d, n' + n' + 1 + 1 + tl n m + 1) (oT (rm n m e.2 l2)) q)
  rw [← sf_mul]
  refine sf_ext _ _ F (fun e' he' => ?_)
  have o := ObsRPSum.ok_up (sd a, sd b, sd d) (tl n m) (n' + n' + 1 + 1 + tl n m) (Nat.le_add_left _ _) _ (rm_ok (sd a, sd b, sd d) n m e.2 e'.2 (hF e he) (hF e' he'))
  have k := k_o g (sd a, sd b, sd d) (n' + n' + 1 + 1 + tl n m) (oT (rm n m e.2 e'.2)) (ot_ok _ _ _ o) q
  rw [t_o] at k
  show ratR.mul _ (oq (sd a, sd b, sd d) g s0 (n' + n' + 1 + 1 + tl n m) (rm n m e.2 e'.2) q) = ratR.mul (qo (bx (sd a, sd b, sd d) (n' + n' + 1 + 1 + tl n m)) (sg F0) (b2 g) (oT (rm n m e.2 e'.2)) q) _
  rw [k]
  exact ratR.mul_comm _ _

end ObsRPMean

#print axioms ObsRPMean.time_ex
#print axioms ObsRPMean.rp_mean
