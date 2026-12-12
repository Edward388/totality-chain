/-
  lib/UConvMulBdd.lean — T46 shared library: products of uniform limits of bounded functions
  (ordered field, 1 ≠ 0; UnifLim.UConv).
    posE_inv                c > 0 ⇒ 1/c > 0
    uconv_mul_bdd           |f_n(x)| ≤ A, |g(x)| ≤ B, A + B ≤ C with C > 0, f_n ⇉ f, g_n ⇉ g ⇒ f_n g_n ⇉ f g
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.UnifLim
import lib.SConvRecip

namespace LibUConvMulBdd
open DetChain LibRing LibCS LibGron LibCauchy LibMetricTop LibSeqCont LibUnifLim

variable {R : Type} (K : CRing R) (P : Pos K) (F : LibOF.OF K P) (h10 : K.one ≠ K.zero)
variable {α : Type}

include h10 in
theorem posE_inv {c : R} (hc : PosE K P c) : PosE K P (F.inv c) := by
  have hi := F.mul_inv c hc.2
  refine ⟨LibOF.nn_inv K P F c hc.1 hc.2, fun z => h10 ?_⟩
  rw [← hi, z]; lib_ring

include F h10 in
/-- **Uniform limits of products** (bounded case). -/
theorem uconv_mul_bdd (fs gs : Nat → α → R) (f g : α → R) (A B C : R) (hC : PosE K P C)
    (hAB : le K P (K.add A B) C) (hA : ∀ n x, Close K P A (fs n x) K.zero) (hB : ∀ x, Close K P B (g x) K.zero)
    (hf : UConv K P fs f) (hg : UConv K P gs g) :
    UConv K P (fun n x => K.mul (fs n x) (gs n x)) (fun x => K.mul (f x) (g x)) := fun e he => by
  have hi := posE_inv K P F h10 hC
  have he' := LibSConvRecip.posE_mul K P F he hi
  obtain ⟨N1, h1⟩ := hf _ he'
  obtain ⟨N2, h2⟩ := hg _ he'
  refine ⟨N1 + N2, fun n hn x => ?_⟩
  have c := close_prod K P F h10 (hA n x) (hB x) (h1 n (le_l hn) x) (h2 n (le_r hn) x)
  apply close_mono K P _ c
  -- (A e' + B e') ≤ C e' = e
  have m := le_mul_left K P he'.1 hAB
  have q1 : K.add (K.mul A (K.mul e (F.inv C))) (K.mul B (K.mul e (F.inv C)))
      = K.mul (K.mul e (F.inv C)) (K.add A B) := by lib_ring
  have mi := F.mul_inv C hC.2
  have q2 : K.mul (K.mul e (F.inv C)) C = e := by lib_lc K [mi] [e]
  rw [q1]; rw [q2] at m; exact m

end LibUConvMulBdd

#print axioms LibUConvMulBdd.posE_inv
#print axioms LibUConvMulBdd.uconv_mul_bdd
