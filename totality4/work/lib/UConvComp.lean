/-
  lib/UConvComp.lean — T46 shared library: uniformly continuous maps preserve uniform limits (ordered field).
    UCts h                  ∀ e > 0 ∃ d > 0, |a − b| ≤ d ⇒ |h a − h b| ≤ e
    ucts_cts                uniformly continuous ⇒ ε-δ continuous on kSp
    ucts_comp               composition of uniformly continuous maps
    uconv_comp              f_n ⇉ f, h uniformly continuous ⇒ h ∘ f_n ⇉ h ∘ f
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.UnifLim

namespace LibUConvComp
open DetChain LibRing LibCS LibGron LibCauchy LibMetricTop LibSeqCont LibUnifLim

variable {R : Type} (K : CRing R) (P : Pos K)
variable {α : Type}

def UCts (h : R → R) : Prop :=
  ∀ e, PosE K P e → ∃ d, PosE K P d ∧ ∀ a b, Close K P d a b → Close K P e (h a) (h b)

theorem ucts_cts (h : R → R) (hu : UCts K P h) : CtsED K P (kSp K P) (kSp K P) h := fun x e he => by
  obtain ⟨d, hd, hh⟩ := hu e he
  exact ⟨d, hd, fun y hy => hh x y hy⟩

theorem ucts_comp (g h : R → R) (hg : UCts K P g) (hh : UCts K P h) : UCts K P (fun x => h (g x)) := fun e he => by
  obtain ⟨d1, hd1, k1⟩ := hh e he
  obtain ⟨d2, hd2, k2⟩ := hg d1 hd1
  exact ⟨d2, hd2, fun a b hab => k1 _ _ (k2 a b hab)⟩

/-- **Uniformly continuous maps preserve uniform convergence.** -/
theorem uconv_comp (fs : Nat → α → R) (f : α → R) (h : R → R) (hu : UCts K P h) (hf : UConv K P fs f) :
    UConv K P (fun n x => h (fs n x)) (fun x => h (f x)) := fun e he => by
  obtain ⟨d, hd, k⟩ := hu e he
  obtain ⟨N, hN⟩ := hf d hd
  exact ⟨N, fun n hn x => k _ _ (hN n hn x)⟩

end LibUConvComp

#print axioms LibUConvComp.ucts_cts
#print axioms LibUConvComp.ucts_comp
#print axioms LibUConvComp.uconv_comp
