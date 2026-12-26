/-
  ym/RateStep — T45, CL1-b3, step 4b, route 3, step 3-5b1g: OneCell from the stability of closed boxes under a small change of β.
    Rate a B K  for β' ≥ B and k ≥ K: a loss at most 1.01 at β' is a loss at most 1.017 at β' + a, on the same box (open)
    reach_rate  Rate and a uniform closing box for β ≤ B + a: for β ≤ B + a + n a some box k ≤ J + 8 n closes
    one_rate    **Rate a B K and UOne (B + a) with a > 0 give OneCell**
    rate_carry  the same statement with 1.017 at both values of β gives Rate, so Rate asks for less
  The eight doublings between two values of β bring the loss from 1.017 back to 1.01 (the closed cycle), so the scale is not compared
  with the coupling any more: what is open is one a > 0, the same for all β ≥ B and all boxes, for which closed boxes stay closed.
  In the limit of small a this asks for a bound, uniform in β and in the box, of the β derivative of the loss of closed boxes, that is
  of the volume times the difference of the plaquette means of the half and the full box.
  For U(1) at large β no box is expected to close; then Rate holds trivially for large B and UOne (B + a) fails.
  Status: Rate and UOne for large G are not proved here.  Lean 4 core only, no axioms.
-/
import ym.ScaleStep

namespace RateStep

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.RatORing LimLe GSeq BoxDbl SideLim FluxSwap ClosedStep ClosedCyc ClosedOne
open YMChain (Pos)
open LossFall (Ls ls_mono)
open BandFall (ak ak_suc)
open BandReach (UOne late_ls one_of_ls)
open ScaleStep (sub_g)

/-- **closed boxes stay closed under one small step of β (open)** -/
def Rate (a B : Q) (K : Nat) : Prop := ∀ g g' : Q, ratO.le ratR.zero g → ratO.le ratR.zero g' → ratO.le B (b2 g') → b2 g = ratR.add (b2 g') a →
  ∀ k, K ≤ k → Ls g' k (l 10100) → Ls g k (l 10170)

theorem reach_rate (a B : Q) (K J : Nat) (hB : ratO.le ratR.zero B) (hJ : K ≤ J) (S : Rate a B K)
    (h : ∀ g, ratO.le ratR.zero g → ratO.le (b2 g) (ratR.add B a) → Ls g J (l 10170)) :
    ∀ n g, ratO.le ratR.zero g → ratO.le (b2 g) (ratR.add (ratR.add B a) (ak a n)) → ∃ k, K ≤ k ∧ k ≤ J + 8 * n ∧ Ls g k (l 10170)
  | 0, g, hg, hl => ⟨J, hJ, Nat.le_refl J, h g hg (ratO.le_trans _ _ _ hl (R2aAbs.leq ratR ratO _ _ (by
      show ratR.add (ratR.add B a) (ratR.mul ratR.zero a) = ratR.add B a
      lib_ring)))⟩
  | n + 1, g, hg, hl => by
    cases ratO.le_total (b2 g) (ratR.add B a) with
    | inl x => exact ⟨J, hJ, Nat.le_add_right J _, h g hg x⟩
    | inr x =>
      obtain ⟨g', hg', b1, e⟩ := sub_g g a B hB x
      have hl' : ratO.le (b2 g') (ratR.add (ratR.add B a) (ak a n)) := by
        rw [ak_suc, e] at hl
        refine UVRec.of_cert ratR ratO _ _ _ (UVRec.to_sub ratR ratO _ _ hl) ?_
        generalize ak a n = q
        generalize b2 g' = y
        lib_ring
      obtain ⟨k, k1, k2, f⟩ := reach_rate a B K J hB hJ S h n g' hg' hl'
      exact ⟨k + 7 + 1, Nat.le_trans k1 (Nat.le_add_right k 8), Nat.add_le_add_right k2 8,
        S g g' hg hg' b1 e _ (Nat.le_trans k1 (Nat.le_add_right k 8)) (late_ls g' hg' k f (k + 7) (Nat.le_refl _))⟩

/-- **OneCell from the stability of closed boxes** -/
theorem one_rate (a B : Q) (K : Nat) (ha : Pos ratR ratO a) (hB : ratO.le ratR.zero B) (S : Rate a B K) (Z : UOne (ratR.add B a)) : OneCell := fun g hg => by
  obtain ⟨j, h⟩ := Z
  have c : ratO.le (l 10100) (l 10170) := le_dec (.l 10100) (.l 10170) (by decide +kernel)
  have h' : ∀ g, ratO.le ratR.zero g → ratO.le (b2 g) (ratR.add B a) → Ls g (j + 7 + K + 1) (l 10170) := fun g hg hl =>
    ls_mono g hg _ _ _ c (late_ls g hg j (h g hg hl) (j + 7 + K) (Nat.le_add_right _ _))
  obtain ⟨n, hn⟩ := UpperRat.harchQ a (b2 g) ha.1 ha.2
  have q : ratO.le (b2 g) (ratR.add (ratR.add B a) (ak a n)) := by
    cases ratO.le_total (ak a n) (b2 g) with
    | inl b => exact absurd b hn
    | inr b => exact ratO.le_trans _ _ _ b (StartSmall.le_r _ _ (LimLe.add_nn _ _ hB ha.1))
  obtain ⟨k, _, _, f⟩ := reach_rate a B K (j + 7 + K + 1) hB (Nat.le_succ_of_le (Nat.le_add_left K (j + 7))) S h' n g hg q
  obtain ⟨m, e, o⟩ := one_of_ls g k f
  exact ⟨k + 2, m, e, o⟩

/-- a comparison on the same box for the value 1.017 is a special case -/
theorem rate_carry (a B : Q) (K : Nat) (S : ∀ g g' : Q, ratO.le ratR.zero g → ratO.le ratR.zero g' → ratO.le B (b2 g') → b2 g = ratR.add (b2 g') a →
    ∀ k, K ≤ k → Ls g' k (l 10170) → Ls g k (l 10170)) : Rate a B K := fun g g' hg hg' b e k hk f =>
  S g g' hg hg' b e k hk (ls_mono g' hg' k _ _ (le_dec (.l 10100) (.l 10170) (by decide +kernel)) f)

end RateStep

#print axioms RateStep.reach_rate
#print axioms RateStep.one_rate
#print axioms RateStep.rate_carry
