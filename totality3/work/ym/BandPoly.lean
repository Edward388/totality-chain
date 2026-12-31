/-
  ym/BandPoly — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47m-9a): only large boxes matter for Band0, at every β.
    fin        one constant for all boxes k < K and all g ≥ 0, with the exponent 28   (from ym/LossBox.box_loss)
    band_all   **Band0 C s K gives Band0 C' (28 + s) 0**: the bound from some box on gives the bound on all boxes
    BandP C s p K   the bound of Band0 at the pairs with (2^k)^p ≤ 1 + β only (open): the region in which the fluctuations are small on the
                    whole box, where the comparison with the Gaussian modes is expected
    of_zero    Band0 contains BandP;  bandp_all: the same reduction to large boxes for BandP
  Neither Band0 nor BandP is proved here.  Lean 4 core only, no axioms.
-/
import ym.LossBox

namespace BandPoly

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing LimLe
open UVRec (to_sub of_cert)
open SU2Char (cN)
open BoxDbl (b2 b2_nn)
open LossFall (Ls ls_mono)
open LinkIntegral (pwR)
open BandZero (Band0)

/-- 1 + β -/
def y (g : Q) : Q := ratR.add ratR.one (b2 g)

theorem y1 (g : Q) (hg : ratO.le ratR.zero g) : ratO.le ratR.one (y g) := of_cert ratR ratO _ _ _ (b2_nn g hg) (by
  unfold y
  lib_ring)

theorem pw1 (g : Q) (hg : ratO.le ratR.zero g) (n : Nat) : ratO.le ratR.one (pwR ratR (y g) n) := by
  have h := Count.pw_mono ratR ratO one_pos.1 (y g) (y1 g hg) 0 n
  rw [Nat.zero_add] at h
  exact h

/-- a larger constant and a larger exponent -/
theorem up (g : Q) (hg : ratO.le ratR.zero g) (k : Nat) (C D : Q) (C0 : ratO.le ratR.zero C) (D0 : ratO.le ratR.zero D) (s j : Nat)
    (h : Ls g k (ratR.mul C (pwR ratR (y g) s))) : Ls g k (ratR.mul (ratR.add C D) (pwR ratR (y g) (s + j))) := by
  refine ls_mono g hg k _ _ ?_ h
  have a := ratO.mul_nonneg _ _ C0 (to_sub ratR ratO _ _ (Count.pw_mono ratR ratO one_pos.1 (y g) (y1 g hg) s j))
  have b := ratO.mul_nonneg _ _ D0 (ratO.le_trans _ _ _ one_pos.1 (pw1 g hg (s + j)))
  refine of_cert ratR ratO _ _ _ (add_nn _ _ a b) ?_
  generalize pwR ratR (y g) s = x
  generalize pwR ratR (y g) (s + j) = z
  lib_ring

/-- **finitely many boxes** -/
theorem fin : ∀ K, ∃ C, ratO.le ratR.zero C ∧ ∀ k, k < K → ∀ g : Q, ratO.le ratR.zero g → Ls g k (ratR.mul C (pwR ratR (y g) 28))
  | 0 => ⟨ratR.zero, ratO.le_refl _, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | K + 1 => by
    obtain ⟨C, C0, hC⟩ := fin K
    obtain ⟨D, D0, hD⟩ := LossBox.box_loss K
    refine ⟨ratR.add C D, add_nn _ _ C0 D0, fun k hk g hg => ?_⟩
    cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with
    | inl h => exact up g hg k C D C0 D0 28 0 (hC k h g hg)
    | inr h =>
      rw [h, show ratR.add C D = ratR.add D C by lib_ring]
      exact up g hg K D C D0 C0 28 0 (hD g hg)

/-- **the reduction to large boxes** -/
theorem band_all (C : Q) (C0 : ratO.le ratR.zero C) (s K : Nat) (h : Band0 C s K) : ∃ C', ratO.le ratR.zero C' ∧ Band0 C' (28 + s) 0 := by
  obtain ⟨D, D0, hD⟩ := fin K
  refine ⟨ratR.add C D, add_nn _ _ C0 D0, fun g hg k _ => ?_⟩
  cases Nat.lt_or_ge k K with
  | inl l =>
    rw [show ratR.add C D = ratR.add D C by lib_ring]
    exact up g hg k D C D0 C0 28 s (hD k l g hg)
  | inr l =>
    rw [Nat.add_comm 28 s]
    exact up g hg k C D C0 D0 s 28 (h g hg k l)

/-- **the bound where β is at least a power of the side (open)** -/
def BandP (C : Q) (s p K : Nat) : Prop := ∀ g : Q, ratO.le ratR.zero g → ∀ k, K ≤ k → ratO.le (pwR ratR (cN ratR (2 ^ k)) p) (y g) →
  Ls g k (ratR.mul C (pwR ratR (y g) s))

theorem of_zero (C : Q) (s p K : Nat) (h : Band0 C s K) : BandP C s p K := fun g hg k hk _ => h g hg k hk

theorem bandp_all (C : Q) (C0 : ratO.le ratR.zero C) (s p K : Nat) (h : BandP C s p K) : ∃ C', ratO.le ratR.zero C' ∧ BandP C' (28 + s) p 0 := by
  obtain ⟨D, D0, hD⟩ := fin K
  refine ⟨ratR.add C D, add_nn _ _ C0 D0, fun g hg k _ hp => ?_⟩
  cases Nat.lt_or_ge k K with
  | inl l =>
    rw [show ratR.add C D = ratR.add D C by lib_ring]
    exact up g hg k D C D0 C0 28 s (hD k l g hg)
  | inr l =>
    rw [Nat.add_comm 28 s]
    exact up g hg k C D C0 D0 s 28 (h g hg k l hp)

end BandPoly

#print axioms BandPoly.fin
#print axioms BandPoly.band_all
#print axioms BandPoly.of_zero
#print axioms BandPoly.bandp_all
