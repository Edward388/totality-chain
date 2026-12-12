/-
  lib/UConvAlg.lean — T46 shared library: algebra of uniform limits (UnifLim.UConv, ordered field).
    uconv_const             the constant sequence g, g, … converges uniformly to g
    uconv_add               f_n ⇉ f, g_n ⇉ g ⇒ f_n + g_n ⇉ f + g
    uconv_neg               f_n ⇉ f ⇒ −f_n ⇉ −f
    uconv_sub               f_n ⇉ f, g_n ⇉ g ⇒ f_n − g_n ⇉ f − g
    uconv_shift             f_n ⇉ f ⇒ f_{n+k} ⇉ f
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.UnifLim

namespace LibUConvAlg
open DetChain LibRing LibCS LibGron LibCauchy LibMetricTop LibSeqCont LibUnifLim

variable {R : Type} (K : CRing R) (P : Pos K) (F : LibOF.OF K P)
variable {α : Type}

theorem uconv_const (g : α → R) : UConv K P (fun _ => g) g := fun _ he =>
  ⟨0, fun _ _ x => close_refl K P he.1 (g x)⟩

include F in
theorem uconv_add (fs gs : Nat → α → R) (f g : α → R) (hf : UConv K P fs f) (hg : UConv K P gs g) :
    UConv K P (fun n x => K.add (fs n x) (gs n x)) (fun x => K.add (f x) (g x)) := fun e he => by
  have hh := half_pos K P F he
  obtain ⟨N1, h1⟩ := hf _ hh
  obtain ⟨N2, h2⟩ := hg _ hh
  refine ⟨N1 + N2, fun n hn x => ?_⟩
  have c := close_add K P (h1 n (le_l hn) x) (h2 n (le_r hn) x)
  rw [half_add K P F he] at c
  exact c

theorem uconv_neg (fs : Nat → α → R) (f : α → R) (hf : UConv K P fs f) :
    UConv K P (fun n x => K.neg (fs n x)) (fun x => K.neg (f x)) := fun e he => by
  obtain ⟨N, h⟩ := hf e he
  exact ⟨N, fun n hn x => close_neg K P (h n hn x)⟩

include F in
theorem uconv_sub (fs gs : Nat → α → R) (f g : α → R) (hf : UConv K P fs f) (hg : UConv K P gs g) :
    UConv K P (fun n x => sub K (fs n x) (gs n x)) (fun x => sub K (f x) (g x)) :=
  uconv_add K P F fs (fun n x => K.neg (gs n x)) f (fun x => K.neg (g x)) hf (uconv_neg K P gs g hg)

theorem uconv_shift (fs : Nat → α → R) (f : α → R) (k : Nat) (hf : UConv K P fs f) :
    UConv K P (fun n => fs (n + k)) f := fun e he => by
  obtain ⟨N, h⟩ := hf e he
  exact ⟨N, fun n hn x => h (n + k) (Nat.le_trans hn (Nat.le_add_right n k)) x⟩

end LibUConvAlg

#print axioms LibUConvAlg.uconv_const
#print axioms LibUConvAlg.uconv_add
#print axioms LibUConvAlg.uconv_neg
#print axioms LibUConvAlg.uconv_sub
#print axioms LibUConvAlg.uconv_shift
