/-
  ym/BandReach — T45, CL1-b3, step 4b, route 3, step 3-5b1g: the infrared part as a uniform number of doublings.
    Reach       below every constant U: a loss at most U on a box k ≥ K is at most 1.017 after N doublings, K and N the same for all β (open)
    UOne G      one box satisfies the closing condition for all β ≤ G
    late_ls     a box with loss at most 1.017 gives the loss 1.01 on every box from six doublings on
    reach_low   **LowAll of ym/BandTwo gives Reach**, so Reach asks for less
    bdd_iff     **under Reach, Bdd G and UOne G are equivalent**
    one_reach   **Band, UOne G for every G, and Reach give OneCell**
  So the open parts are: the running coupling (Band), a uniform closing box for bounded β (UOne), and a uniform number of doublings
  from a bounded loss to the closing condition (Reach).
  Status: Band, UOne for large G, and Reach are not proved here.  Lean 4 core only, no axioms.
-/
import ym.BandTwo

namespace BandReach

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.RatORing LimLe GSeq BoxDbl SideLim FluxSwap ClosedStep ClosedCyc ClosedOne
open YMChain (Pos)
open LinkIntegral (pwR)
open LossFall (Ls ls_mono lv_nn fq)
open LossSplit (hq_eq)
open BandFall (Band Low ak ak_suc)
open BandTwo (Bdd LowAll)

/-- **a bounded loss closes after a uniform number of doublings (open)** -/
def Reach : Prop := ∀ U : Q, ratO.le ratR.zero U → ∃ K N : Nat, ∀ g : Q, ratO.le ratR.zero g → ∀ k, K ≤ k → Ls g k U → Ls g (k + N) (l 10170)
/-- **one closing box for all β ≤ G (open for large G)** -/
def UOne (G : Q) : Prop := ∃ j, ∀ g : Q, ratO.le ratR.zero g → ratO.le (b2 g) G → Ls g j (l 10170)

theorem one_of_ls (g : Q) (j : Nat) (h : Ls g j (l 10170)) : ∃ n, sd n = 2 ^ (j + 2) ∧ One g n := by
  obtain ⟨n, e, b⟩ := hq_eq j
  refine ⟨n, e, ?_⟩
  unfold Ls fq at h
  rw [b, ← e] at h
  exact h

/-- **all later boxes** -/
theorem late_ls (g : Q) (hg : ratO.le ratR.zero g) (j : Nat) (h : Ls g j (l 10170)) (m : Nat) (hm : j + 7 ≤ m) : Ls g (m + 1) (l 10100) := by
  obtain ⟨n, e, o⟩ := one_of_ls g j h
  exact FallIff.late_loss g hg (j + 2) n e o m hm

theorem grow (U δ : Q) (K : Nat) (hδ : ratO.le ratR.zero δ) (F : Low U δ K) (g : Q) (hg : ratO.le ratR.zero g) (k : Nat) (hk : K ≤ k) (f : Ls g k U) :
    ∀ n, (∃ j, j ≤ n ∧ Ls g (k + j) (l 10170)) ∨ Ls g (k + n) (ratR.add U (ratR.neg (ak δ n)))
  | 0 => Or.inr (ls_mono g hg k U _ (R2aAbs.leq ratR ratO _ _ (by
    show U = ratR.add U (ratR.neg (ratR.mul ratR.zero δ))
    lib_ring)) f)
  | n + 1 => by
    cases grow U δ K hδ F g hg k hk f n with
    | inl a =>
      obtain ⟨j, hj, a⟩ := a
      exact Or.inl ⟨j, Nat.le_succ_of_le hj, a⟩
    | inr a =>
      cases ratO.le_total (l 10170) (ratR.add U (ratR.neg (ak δ n))) with
      | inr b => exact Or.inl ⟨n, Nat.le_succ n, ls_mono g hg _ _ _ b a⟩
      | inl b =>
        have x0 : ratO.le ratR.zero (ak δ n) := ratO.mul_nonneg _ _ (B2Box.cN_nn ratR ratO one_nn n) hδ
        have v : ratO.le (ratR.add U (ratR.neg (ak δ n))) U := by
          refine UVRec.of_cert ratR ratO _ _ _ x0 ?_
          generalize ak δ n = q
          lib_ring
        refine Or.inr (ls_mono g hg (k + n + 1) _ _ (R2aAbs.leq ratR ratO _ _ ?_) (F g hg (k + n) (Nat.le_trans hk (Nat.le_add_right k n)) _ b v a))
        rw [ak_suc]
        generalize ak δ n = q
        lib_ring

/-- **the fall by a fixed amount gives a uniform number of doublings** -/
theorem reach_low (L : LowAll) : Reach := fun U hU => by
  obtain ⟨δ, K, hδ, F⟩ := L U hU
  obtain ⟨n, hn⟩ := UpperRat.harchQ δ U hδ.1 hδ.2
  have c : ratO.le (l 10100) (l 10170) := le_dec (.l 10100) (.l 10170) (by decide +kernel)
  refine ⟨K, n + 8, fun g hg k hk f => ?_⟩
  have r : ∃ j, j ≤ n ∧ Ls g (k + j) (l 10170) := by
    cases grow U δ K hδ.1 F g hg k hk f n with
    | inl a => exact a
    | inr a =>
      refine ⟨n, Nat.le_refl n, ls_mono g hg _ _ _ (ratO.le_trans _ _ _ ?_ lv_nn) a⟩
      cases ratO.le_total (ak δ n) U with
      | inl b => exact absurd b hn
      | inr b =>
        refine UVRec.of_cert ratR ratO _ _ _ (UVRec.to_sub ratR ratO _ _ b) ?_
        generalize ak δ n = q
        lib_ring
  obtain ⟨j, hj, a⟩ := r
  exact ls_mono g hg _ _ _ c (late_ls g hg (k + j) a (k + (n + 7)) (Nat.add_le_add_right (Nat.add_le_add_left hj k) 7))

/-- a closing box gives one bound on all boxes -/
theorem bdd_of (G : Q) (hG : ratO.le ratR.zero G) (h : UOne G) : Bdd G := by
  obtain ⟨j, h⟩ := h
  exact BandTwo.bdd_ls G hG j h

theorem of_bdd (R : Reach) (G : Q) (h : Bdd G) : UOne G := by
  obtain ⟨U, U0, f⟩ := h
  obtain ⟨K, N, r⟩ := R U U0
  exact ⟨K + N, fun g hg hl => r g hg K (Nat.le_refl K) (f g hg hl K)⟩

/-- **equivalence under Reach** -/
theorem bdd_iff (R : Reach) (G : Q) (hG : ratO.le ratR.zero G) : Bdd G ↔ UOne G := ⟨of_bdd R G, bdd_of G hG⟩

/-- **OneCell from the three weaker parts** -/
theorem one_reach (a C B : Q) (s K : Nat) (ha : Pos ratR ratO a) (hC : ratO.le ratR.zero C) (hB : ratO.le ratR.zero B)
    (V : Band a C s B K) (Z : ∀ G, ratO.le ratR.zero G → UOne G) (R : Reach) : OneCell := fun g hg => by
  have U0 : ratO.le ratR.zero (ratR.mul C (pwR ratR (ratR.add B a) s)) := ratO.mul_nonneg _ _ hC (TwistGrow.pw_nn _ (LimLe.add_nn _ _ hB ha.1) s)
  obtain ⟨K', N, r⟩ := R _ U0
  have G0 : ratO.le ratR.zero (ratR.add B (ak a (K + K'))) := LimLe.add_nn _ _ hB (ratO.mul_nonneg _ _ (B2Box.cN_nn ratR ratO one_nn (K + K')) ha.1)
  have q : ∃ j, Ls g j (l 10170) := by
    cases ratO.le_total (b2 g) (ratR.add B (ak a (K + K'))) with
    | inl x =>
      obtain ⟨j, h⟩ := Z _ G0
      exact ⟨j, h g hg x⟩
    | inr x =>
      obtain ⟨k, hk, b, b1, b2', b3⟩ := BandFall.window a B (b2 g) (K + K') ha hB x
      have p := UVRec.to_sub ratR ratO _ _ (TwistGrow.pw_up b _ (ratO.le_trans _ _ _ hB b1) b2' s)
      have w : ratO.le (ratR.mul C (pwR ratR b s)) (ratR.mul C (pwR ratR (ratR.add B a) s)) := by
        refine UVRec.of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ hC p) ?_
        generalize pwR ratR b s = y
        generalize pwR ratR (ratR.add B a) s = z
        lib_ring
      exact ⟨k + N, r g hg k (Nat.le_trans (Nat.le_add_left K' K) hk) (ls_mono g hg k _ _ w (V g hg k (Nat.le_trans (Nat.le_add_right K K') hk) b b1 b3))⟩
  obtain ⟨j, f⟩ := q
  obtain ⟨n, e, o⟩ := one_of_ls g j f
  exact ⟨j + 2, n, e, o⟩

end BandReach

#print axioms BandReach.late_ls
#print axioms BandReach.grow
#print axioms BandReach.reach_low
#print axioms BandReach.bdd_of
#print axioms BandReach.bdd_iff
#print axioms BandReach.one_reach
