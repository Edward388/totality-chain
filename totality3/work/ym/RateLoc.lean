/-
  ym/RateLoc — T45, CL1-b3, step 4b, route 3, step 3-5b1g: one local condition in place of the two of ym/RateStep.
    RateLoc     for every G there are a > 0 and K such that, for β' ≤ G and β' ≤ β ≤ β' + a, every box k ≥ K with loss at most 1.01
                at β' has loss at most 1.017 at β (open)
    one_small'  one closing box for all β ≤ G₀, for some G₀ > 0
    climb       from there to any G in finitely many steps
    loc_all     **RateLoc gives UOne G for every G**;  all_loc: the converse;  loc_iff: the equivalence
    one_loc     **RateLoc gives OneCell**
  Nothing is asked to be uniform in β: a and K may depend on G in any way.  What is asked is uniform in the box only, k ≥ K at bounded β:
  closed boxes stay closed under a small change of β, however large the box is.
  For U(1) this is expected to fail at the threshold, where the smallest closing box becomes infinite.
  By loc_iff the condition is not easier than UOne for every G; it is a local form of it.
  Status: RateLoc is not proved here.  Lean 4 core only, no axioms.
-/
import ym.RateStep

namespace RateLoc

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.RatORing LimLe GSeq BoxDbl SideLim FluxSwap ClosedStep ClosedCyc ClosedOne
open YMChain (Pos)
open LossFall (Ls ls_mono)
open BandFall (ak ak_suc)
open BandReach (UOne late_ls one_of_ls)
open ScaleStep (sub_g)

/-- **closed boxes stay closed under a small change of β, uniformly in the box (open)** -/
def RateLoc : Prop := ∀ G : Q, ratO.le ratR.zero G → ∃ (a : Q) (K : Nat), Pos ratR ratO a ∧ ∀ g g' : Q, ratO.le ratR.zero g → ratO.le ratR.zero g' →
  ratO.le (b2 g') G → ratO.le (b2 g') (b2 g) → ratO.le (b2 g) (ratR.add (b2 g') a) → ∀ k, K ≤ k → Ls g' k (l 10100) → Ls g k (l 10170)

theorem c17 : ratO.le (l 10100) (l 10170) := le_dec (.l 10100) (.l 10170) (by decide +kernel)

theorem one_small' : ∃ G, Pos ratR ratO G ∧ UOne G := by
  obtain ⟨n, e, b⟩ := LossSplit.hq_eq 0
  obtain ⟨g1, p1, h⟩ := one_small n
  refine ⟨g1, p1, 0, fun g hg hl => ?_⟩
  have o : One g n := h g hg (ratO.le_trans _ _ _ (UVRec.of_cert ratR ratO _ _ _ hg (by
    show ratR.add (ratR.mul g (ratR.add ratR.one ratR.one)) (ratR.neg g) = g
    lib_ring)) hl)
  unfold Ls LossFall.fq
  rw [b, ← e]
  exact o

theorem b2_0 : b2 ratR.zero = ratR.zero := by
  show ratR.mul ratR.zero (ratR.add ratR.one ratR.one) = ratR.zero
  lib_ring

/-- **finitely many steps** -/
theorem climb (G a : Q) (K J : Nat) (hG : ratO.le ratR.zero G) (ha : Pos ratR ratO a) (hJ : K ≤ J)
    (S : ∀ g g' : Q, ratO.le ratR.zero g → ratO.le ratR.zero g' → ratO.le (b2 g') G → ratO.le (b2 g') (b2 g) → ratO.le (b2 g) (ratR.add (b2 g') a) →
      ∀ k, K ≤ k → Ls g' k (l 10100) → Ls g k (l 10170))
    (h0 : Ls ratR.zero J (l 10170)) :
    ∀ n g, ratO.le ratR.zero g → ratO.le (b2 g) G → ratO.le (b2 g) (ak a n) → ∃ k, K ≤ k ∧ k ≤ J + 8 * n ∧ Ls g k (l 10170)
  | 0, g, hg, hG', hl => by
    have z : b2 g = ratR.zero := ratO.le_antisymm _ _ (ratO.le_trans _ _ _ hl (R2aAbs.leq ratR ratO _ _ (by
      show ratR.mul ratR.zero a = ratR.zero
      lib_ring))) (b2_nn g hg)
    refine ⟨J, hJ, Nat.le_refl J, ?_⟩
    unfold Ls at h0 ⊢
    rw [b2_0] at h0
    rw [z]
    exact h0
  | n + 1, g, hg, hG', hl => by
    have st : ∀ g', ratO.le ratR.zero g' → ratO.le (b2 g') (b2 g) → ratO.le (b2 g) (ratR.add (b2 g') a) →
        (∃ k, K ≤ k ∧ k ≤ J + 8 * n ∧ Ls g' k (l 10170)) → ∃ k, K ≤ k ∧ k ≤ J + 8 * (n + 1) ∧ Ls g k (l 10170) := fun g' hg' b1 b2' r => by
      obtain ⟨k, k1, k2, f⟩ := r
      exact ⟨k + 7 + 1, Nat.le_trans k1 (Nat.le_add_right k 8), Nat.add_le_add_right k2 8,
        S g g' hg hg' (ratO.le_trans _ _ _ b1 hG') b1 b2' _ (Nat.le_trans k1 (Nat.le_add_right k 8)) (late_ls g' hg' k f (k + 7) (Nat.le_refl _))⟩
    cases ratO.le_total (b2 g) (ratR.add ratR.zero a) with
    | inl x =>
      refine st ratR.zero (ratO.le_refl _) ?_ ?_ ⟨J, hJ, Nat.le_add_right J _, h0⟩
      · rw [b2_0]
        exact b2_nn g hg
      · rw [b2_0]
        exact x
    | inr x =>
      obtain ⟨g', hg', _, e⟩ := sub_g g a ratR.zero (ratO.le_refl _) x
      have y : ratO.le (b2 g') (b2 g) := by
        rw [e]
        exact StartSmall.le_l _ _ ha.1
      refine st g' hg' y (R2aAbs.leq ratR ratO _ _ e) (climb G a K J hG ha hJ S h0 n g' hg' (ratO.le_trans _ _ _ y hG') ?_)
      rw [ak_suc, e] at hl
      refine UVRec.of_cert ratR ratO _ _ _ (UVRec.to_sub ratR ratO _ _ hl) ?_
      generalize ak a n = q
      generalize b2 g' = y
      lib_ring

/-- **a closing box for all β ≤ G, for every G** -/
theorem loc_all (R : RateLoc) (G : Q) (hG : ratO.le ratR.zero G) : UOne G := by
  obtain ⟨a, K, ha, S⟩ := R G hG
  obtain ⟨G0, p0, j, h⟩ := one_small'
  have z : Ls ratR.zero j (l 10170) := h ratR.zero (ratO.le_refl _) (by
    rw [b2_0]
    exact p0.1)
  have z' : Ls ratR.zero (j + 7 + K + 1) (l 10170) := ls_mono _ (ratO.le_refl _) _ _ _ c17 (late_ls _ (ratO.le_refl _) j z (j + 7 + K) (Nat.le_add_right _ _))
  obtain ⟨n, hn⟩ := UpperRat.harchQ a G ha.1 ha.2
  have q : ratO.le G (ak a n) := by
    cases ratO.le_total (ak a n) G with
    | inl b => exact absurd b hn
    | inr b => exact b
  refine ⟨j + 7 + K + 1 + 8 * n + 7 + 1, fun g hg hl => ?_⟩
  obtain ⟨k, _, k2, f⟩ := climb G a K (j + 7 + K + 1) hG ha (Nat.le_succ_of_le (Nat.le_add_left K (j + 7))) S z' n g hg hl (ratO.le_trans _ _ _ hl q)
  exact ls_mono g hg _ _ _ c17 (late_ls g hg k f _ (Nat.add_le_add_right k2 7))

theorem all_loc (Z : ∀ G, ratO.le ratR.zero G → UOne G) : RateLoc := fun G hG => by
  obtain ⟨j, h⟩ := Z (ratR.add G ratR.one) (LimLe.add_nn _ _ hG one_nn)
  refine ⟨ratR.one, j + 8, one_pos, fun g g' hg _ hl _ h2 k hk _ => ?_⟩
  have b : ratO.le (b2 g) (ratR.add G ratR.one) := by
    refine ratO.le_trans _ _ _ h2 ?_
    refine UVRec.of_cert ratR ratO _ _ _ (UVRec.to_sub ratR ratO _ _ hl) ?_
    generalize b2 g' = y
    lib_ring
  obtain ⟨i, rfl⟩ := FallIff.ex_add (j + 8) k hk
  have t := late_ls g hg j (h g hg b) (j + 7 + i) (Nat.le_add_right _ _)
  have e : j + 7 + i + 1 = j + 8 + i := Nat.add_right_comm (j + 7) i 1
  rw [e] at t
  exact ls_mono g hg _ _ _ c17 t

/-- **equivalence** -/
theorem loc_iff : RateLoc ↔ ∀ G, ratO.le ratR.zero G → UOne G := ⟨loc_all, all_loc⟩

/-- **OneCell from the one local condition** -/
theorem one_loc (R : RateLoc) : OneCell := fun g hg => by
  obtain ⟨j, h⟩ := loc_all R (b2 g) (b2_nn g hg)
  obtain ⟨m, e, o⟩ := one_of_ls g j (h g hg (ratO.le_refl _))
  exact ⟨j + 2, m, e, o⟩

end RateLoc

#print axioms RateLoc.one_small'
#print axioms RateLoc.climb
#print axioms RateLoc.loc_all
#print axioms RateLoc.loc_iff
#print axioms RateLoc.one_loc
