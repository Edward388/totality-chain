/-
  lib/CauchySubConv.lean — T46 shared library: a Cauchy sequence with a convergent subsequence converges
  (closeness space MetricTop.ESp over an ordered field).
    cauchy_subseq_conv      SCauchy x, φ strictly increasing, x_{φ n} → L ⇒ x_n → L
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.SConvSubseq

namespace LibCauchySubConv
open DetChain LibRing LibCS LibGron LibCauchy LibMetricTop LibSeqCont LibSConvSubseq

variable {R : Type} (K : CRing R) (P : Pos K) (F : LibOF.OF K P)
variable {α : Type} (S : ESp K P α)

include F in
/-- **A Cauchy sequence with a convergent subsequence converges to the same limit.** -/
theorem cauchy_subseq_conv {x : Nat → α} {L : α} {φ : Nat → Nat} (hc : SCauchy K P S x) (hφ : StrictInc φ)
    (hs : SConv K P S (fun n => x (φ n)) L) : SConv K P S x L := fun e he => by
  have hh := half_pos K P F he
  obtain ⟨N1, h1⟩ := hc _ hh
  obtain ⟨N2, h2⟩ := hs _ hh
  refine ⟨N1 + N2, fun n hn => ?_⟩
  have k1 : N1 ≤ φ (N1 + N2) := Nat.le_trans (Nat.le_add_right N1 N2) (le_of_strictInc hφ (N1 + N2))
  have c1 := h1 n (φ (N1 + N2)) (Nat.le_trans (Nat.le_add_right N1 N2) hn) k1
  have c2 : S.near (half K P F e) (x (φ (N1 + N2))) L := h2 (N1 + N2) (Nat.le_add_left N2 N1)
  have t := S.tri _ _ _ _ _ c1 c2
  rw [half_add K P F he] at t
  exact t

end LibCauchySubConv

#print axioms LibCauchySubConv.cauchy_subseq_conv
