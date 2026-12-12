/-
  lib/UCtsLip.lean — T46 shared library: Lipschitz maps are uniformly continuous (ordered field, 1 ≠ 0).
    Lip C h                 |a − b| ≤ d ⇒ |h a − h b| ≤ C d
    lip_ucts                Lip C h with C > 0 ⇒ h uniformly continuous
    lip_add_const           x ↦ x + c is 1-Lipschitz
    lip_neg                 x ↦ −x is 1-Lipschitz
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.UConvComp
import lib.UConvMulBdd

namespace LibUCtsLip
open DetChain LibRing LibCS LibGron LibCauchy LibMetricTop LibSeqCont LibUConvComp

variable {R : Type} (K : CRing R) (P : Pos K) (F : LibOF.OF K P) (h10 : K.one ≠ K.zero)

def Lip (C : R) (h : R → R) : Prop := ∀ d a b, Close K P d a b → Close K P (K.mul C d) (h a) (h b)

include F h10 in
/-- **Lipschitz ⇒ uniformly continuous.** -/
theorem lip_ucts {C : R} (hC : PosE K P C) (h : R → R) (hl : Lip K P C h) : UCts K P h := fun e he => by
  have hi := LibUConvMulBdd.posE_inv K P F h10 hC
  have hd := LibSConvRecip.posE_mul K P F he hi
  refine ⟨K.mul e (F.inv C), hd, fun a b hab => ?_⟩
  have t := hl _ a b hab
  have mi := F.mul_inv C hC.2
  rw [show K.mul C (K.mul e (F.inv C)) = e by lib_lc K [mi] [e]] at t
  exact t

theorem lip_add_const (c : R) : Lip K P K.one (fun x => K.add x c) := fun d a b h => by
  rw [show K.mul K.one d = K.add d K.zero by lib_ring]
  exact close_add K P h (close_refl K P P.nn_zero c)

theorem lip_neg : Lip K P K.one (fun x => K.neg x) := fun d a b h => by
  rw [show K.mul K.one d = d by lib_ring]
  exact close_neg K P h

end LibUCtsLip

#print axioms LibUCtsLip.lip_ucts
#print axioms LibUCtsLip.lip_add_const
#print axioms LibUCtsLip.lip_neg
