/-
  ym/ScaleStep — T45, CL1-b3, step 4b, route 3, step 3-5b1g: OneCell from one comparison of neighbouring scales.
    Carry a B K   for β' ≥ B and k ≥ K: if the box k closes at β', then the box k + 1 closes at β' + a (open)
    sub_g         a coupling with coupling parameter β − a
    scale         **Carry and a uniform closing box J for β ≤ B + a: for β ≤ B + a + n a some box k ≤ J + n closes**
    one_carry     **Carry a B K and UOne (B + a) with a > 0 give OneCell**
  "Closes" means loss at most 1.017.  By scale the size of the closing box is at most 2^(J + 2 + n), a power of e^β: the size
  expected from the running of the coupling.  Only the one value 1.017 of the loss is compared, no bound of large losses is needed.
  For U(1) at large β no box is expected to close.  If B is above that threshold, Carry holds for the trivial reason that its
  hypothesis never does, and UOne (B + a) fails; if B is below it, Carry fails.  So the group may enter in UOne, at bounded β.
  Status: Carry and UOne for large G are not proved here.  Lean 4 core only, no axioms.
-/
import ym.BandReach

namespace ScaleStep

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.RatORing LimLe GSeq BoxDbl SideLim FluxSwap ClosedStep ClosedCyc ClosedOne
open YMChain (Pos)
open LossFall (Ls ls_mono)
open BandFall (ak ak_suc)
open BandReach (UOne late_ls one_of_ls)

/-- **one step of the scale against one step of the coupling (open)** -/
def Carry (a B : Q) (K : Nat) : Prop := ∀ g g' : Q, ratO.le ratR.zero g → ratO.le ratR.zero g' → ratO.le B (b2 g') → b2 g = ratR.add (b2 g') a →
  ∀ k, K ≤ k → Ls g' k (l 10170) → Ls g (k + 1) (l 10170)

theorem half : ratR.add (l 5000) (l 5000) = ratR.one :=
  ratO.le_antisymm _ _ (le_dec (.add (.l 5000) (.l 5000)) .o (by decide +kernel)) (le_dec .o (.add (.l 5000) (.l 5000)) (by decide +kernel))

theorem sub_g (g a B : Q) (hB : ratO.le ratR.zero B) (h : ratO.le (ratR.add B a) (b2 g)) :
    ∃ g', ratO.le ratR.zero g' ∧ ratO.le B (b2 g') ∧ b2 g = ratR.add (b2 g') a := by
  have e : b2 (ratR.mul (l 5000) (ratR.add (b2 g) (ratR.neg a))) = ratR.add (b2 g) (ratR.neg a) := by
    refine Eq.trans (b := ratR.mul (ratR.add (l 5000) (l 5000)) (ratR.add (b2 g) (ratR.neg a))) ?_ ?_
    · show ratR.mul (ratR.mul (l 5000) _) (ratR.add ratR.one ratR.one) = _
      generalize l 5000 = h
      generalize ratR.add (b2 g) (ratR.neg a) = x
      lib_ring
    · rw [half]
      generalize ratR.add (b2 g) (ratR.neg a) = x
      lib_ring
  have b : ratO.le B (ratR.add (b2 g) (ratR.neg a)) := UVRec.of_cert ratR ratO _ _ _ (UVRec.to_sub ratR ratO _ _ h) (by
    generalize b2 g = y
    lib_ring)
  have h0 : ratO.le ratR.zero (l 5000) := le_dec .z (.l 5000) (by decide +kernel)
  refine ⟨ratR.mul (l 5000) (ratR.add (b2 g) (ratR.neg a)), ratO.mul_nonneg _ _ h0 (ratO.le_trans _ _ _ hB b), ?_, ?_⟩
  · rw [e]
    exact b
  · rw [e]
    generalize b2 g = y
    lib_ring

/-- **the closing box and the coupling** -/
theorem scale (a B : Q) (K J : Nat) (hB : ratO.le ratR.zero B) (hJ : K ≤ J) (S : Carry a B K)
    (h : ∀ g, ratO.le ratR.zero g → ratO.le (b2 g) (ratR.add B a) → Ls g J (l 10170)) :
    ∀ n g, ratO.le ratR.zero g → ratO.le (b2 g) (ratR.add (ratR.add B a) (ak a n)) → ∃ k, K ≤ k ∧ k ≤ J + n ∧ Ls g k (l 10170)
  | 0, g, hg, hl => ⟨J, hJ, Nat.le_refl J, h g hg (ratO.le_trans _ _ _ hl (R2aAbs.leq ratR ratO _ _ (by
      show ratR.add (ratR.add B a) (ratR.mul ratR.zero a) = ratR.add B a
      lib_ring)))⟩
  | n + 1, g, hg, hl => by
    cases ratO.le_total (b2 g) (ratR.add B a) with
    | inl x => exact ⟨J, hJ, Nat.le_add_right J (n + 1), h g hg x⟩
    | inr x =>
      obtain ⟨g', hg', b1, e⟩ := sub_g g a B hB x
      have hl' : ratO.le (b2 g') (ratR.add (ratR.add B a) (ak a n)) := by
        rw [ak_suc, e] at hl
        refine UVRec.of_cert ratR ratO _ _ _ (UVRec.to_sub ratR ratO _ _ hl) ?_
        generalize ak a n = q
        generalize b2 g' = y
        lib_ring
      obtain ⟨k, k1, k2, f⟩ := scale a B K J hB hJ S h n g' hg' hl'
      exact ⟨k + 1, Nat.le_succ_of_le k1, Nat.succ_le_succ k2, S g g' hg hg' b1 e k k1 f⟩

/-- **OneCell from one step** -/
theorem one_carry (a B : Q) (K : Nat) (ha : Pos ratR ratO a) (hB : ratO.le ratR.zero B) (S : Carry a B K) (Z : UOne (ratR.add B a)) : OneCell := fun g hg => by
  obtain ⟨j, h⟩ := Z
  have c : ratO.le (l 10100) (l 10170) := le_dec (.l 10100) (.l 10170) (by decide +kernel)
  have h' : ∀ g, ratO.le ratR.zero g → ratO.le (b2 g) (ratR.add B a) → Ls g (j + 7 + K + 1) (l 10170) := fun g hg hl =>
    ls_mono g hg _ _ _ c (late_ls g hg j (h g hg hl) (j + 7 + K) (Nat.le_add_right _ _))
  obtain ⟨n, hn⟩ := UpperRat.harchQ a (b2 g) ha.1 ha.2
  have q : ratO.le (b2 g) (ratR.add (ratR.add B a) (ak a n)) := by
    cases ratO.le_total (ak a n) (b2 g) with
    | inl b => exact absurd b hn
    | inr b => exact ratO.le_trans _ _ _ b (StartSmall.le_r _ _ (LimLe.add_nn _ _ hB ha.1))
  obtain ⟨k, _, _, f⟩ := scale a B K (j + 7 + K + 1) hB (Nat.le_succ_of_le (Nat.le_add_left K (j + 7))) S h' n g hg q
  obtain ⟨m, e, o⟩ := one_of_ls g k f
  exact ⟨k + 2, m, e, o⟩

end ScaleStep

#print axioms ScaleStep.sub_g
#print axioms ScaleStep.scale
#print axioms ScaleStep.one_carry
