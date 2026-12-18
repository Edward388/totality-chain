/-
  ym/LinkMask — T45C-g5 step g5-8 (supports of the family observable, part 4): the plaquette set of a finite list of
  links.  For a list Lk of links (time, c₁, c₂, c₃, μ) of an observable F₀ and a time translation a, the set
  S_a = { plaquette (site (t + a) c, planeOf μ) : (t, c, μ) ∈ Lk } covers the links of the translate S^a F₀
  (ym/LinkShift.shP), so S^a F₀ depends only on the union mask of S_a (Indep.depOn), and every plaquette of S_a sits
  in the time slab [a, a + m] when the times of Lk are ≤ m (ym/SlabSepW.AtTimeW).  |S_a| = |Lk| does not depend on
  the box.
    memL_map, memL_map_inv   membership in a mapped list
    plaqOf                   the plaquette chosen for a link
    link_blocks, link_dep    LinkP P ⇒ variables on, and dependence on, the mask of a covering plaquette set
    shSet, shSet_cov         the plaquette set of the translated links, and its covering property
    shSet_time, shSet_len    its plaquettes lie in the slab [a, a + m]; its size is |Lk|
    low_of_link              links of Lk at times ≤ m ⇒ the time-width form ThetaShiftP.LowV m of ym/FamObs
    mirT, mirSet, mirSet_cov, mirSet_time, mirSet_len   the same for the mirror images (ym/LinkShift.mirP), in the
                             slab [lo′, lo′ + m + 1] with lo′ + m + a + 1 = 2H
  Lean 4 core only, no axioms.
-/
import ym.MaskCover
import ym.LinkShift
import ym.SlabSepW

namespace LinkMask

open YMChain hiding Site sites up planes tsh
open Closure Factor Seeds Degree Open.YangMills Open.YangMillsC TorusDeg TorusSlab SiteSum TorusRefl LinkShift

theorem memL_map {α β : Type} (f : α → β) : ∀ (l : List α) (a : α), memL a l → memL (f a) (l.map f)
  | [], _, h => False.elim h
  | x :: l, a, h => by
    cases h with
    | inl e => rw [e]; exact Or.inl rfl
    | inr h' => exact Or.inr (memL_map f l a h')

theorem memL_map_inv {α β : Type} (f : α → β) : ∀ (l : List α) (b : β), memL b (l.map f) → ∃ a, memL a l ∧ b = f a
  | [], _, h => False.elim h
  | x :: l, b, h => by
    cases h with
    | inl e => exact ⟨x, Or.inl rfl, e⟩
    | inr h' =>
      obtain ⟨a, ha, e⟩ := memL_map_inv f l b h'
      exact ⟨a, Or.inr ha, e⟩

/-- the plaquette chosen for a link -/
def plaqOf (H : Nat) (l : Lnk) : Site × (Dir × Dir) :=
  (site H l.1 l.2.1 l.2.2.1 l.2.2.2.1, MaskCover.planeOf l.2.2.2.2)

/-- **the variables of the links of P lie on the mask of a covering plaquette set** -/
theorem link_blocks (N H : Nat) (P : Lnk → Prop) (S : List (Site × (Dir × Dir)))
    (hcov : ∀ l, P l → memL (plaqOf H l) S) (F : MP) (hF : ThetaDep.VarsIn (LinkP N H P) F) :
    BlockDep.VarsIn (2 * N * N) ((maskOf H (nLinks H) S).map nzb) F := fun t ht v hv => by
  obtain ⟨t0, c1, c2, c3, μ, r, hp, ht0, h1, h2, h3, hμ, hr, e⟩ := hF t ht v hv
  refine ⟨idxL H t0 c1 c2 c3 μ, r, e, hr, ?_⟩
  have hlt : idxL H t0 c1 c2 c3 μ < nLinks H := by
    rw [LatSides.nLinks_eq]
    exact LatSides.idx_lt H t0 c1 c2 c3 μ ht0 h1 h2 h3 hμ
  exact MaskCover.mask_mem H (nLinks H) _ hlt S _ (hcov _ hp) (MaskCover.link_in_quad H t0 c1 c2 c3 μ hμ)

/-- **the dependence on the mask of a covering plaquette set** -/
theorem link_dep (N H : Nat) (P : Lnk → Prop) (S : List (Site × (Dir × Dir)))
    (hcov : ∀ l, P l → memL (plaqOf H l) S) (F : MP) (hF : ThetaDep.VarsIn (LinkP N H P) F) :
    Indep.depOn ((maskOf H (nLinks H) S).map nzb) (fun c => HaarGenI.evC N F c) :=
  BlockDep.dep_blocks N _ F (link_blocks N H P S hcov F hF)

/-! ## the translated links -/

/-- the plaquette set of the links of Lk translated by a -/
def shSet (H a : Nat) (Lk : List Lnk) : List (Site × (Dir × Dir)) := Lk.map (fun l => plaqOf H (l.1 + a, l.2))

theorem shSet_cov (H a : Nat) (Lk : List Lnk) : ∀ l, shP (fun x => memL x Lk) a l → memL (plaqOf H l) (shSet H a Lk) := by
  intro l hl
  obtain ⟨t, hm, et⟩ := hl
  have e : plaqOf H l = plaqOf H (t + a, l.2) := by
    show (site H l.1 l.2.1 l.2.2.1 l.2.2.2.1, MaskCover.planeOf l.2.2.2.2) =
      (site H (t + a) l.2.1 l.2.2.1 l.2.2.2.1, MaskCover.planeOf l.2.2.2.2)
    rw [et]
  rw [e]
  exact memL_map (fun l => plaqOf H (l.1 + a, l.2)) Lk (t, l.2) hm

theorem shSet_time (H a m : Nat) (Lk : List Lnk) (hT : ∀ l, memL l Lk → l.1 ≤ m) :
    ∀ b, memL b (shSet H a Lk) → SlabSepW.AtTimeW H a m b := by
  intro b hb
  obtain ⟨l, hl, e⟩ := memL_map_inv _ Lk b hb
  refine ⟨l.1, hT l hl, l.2.1, l.2.2.1, l.2.2.2.1, ?_⟩
  rw [e]
  show site H (l.1 + a) l.2.1 l.2.2.1 l.2.2.2.1 = site H (a + l.1) l.2.1 l.2.2.1 l.2.2.2.1
  rw [Nat.add_comm l.1 a]

theorem len_map {α β : Type} (f : α → β) : ∀ l : List α, (l.map f).length = l.length
  | [] => rfl
  | _ :: t => congrArg Nat.succ (len_map f t)

theorem shSet_len (H a : Nat) (Lk : List Lnk) : (shSet H a Lk).length = Lk.length := len_map _ Lk


/-! ## the bridge to the time-width form of ym/FamObs -/

/-- **an observable on the links of a list with times ≤ m lives at times ≤ m** (ym/ThetaShiftP.LowV) -/
theorem low_of_link (N H m : Nat) (Lk : List Lnk) (hT : ∀ l, memL l Lk → l.1 ≤ m) (F : MP)
    (hF : ThetaDep.VarsIn (LinkP N H (shP (fun x => memL x Lk) 0)) F) : ThetaDep.VarsIn (ThetaShiftP.LowV N H m) F :=
  fun t ht v hv => by
    obtain ⟨t0, c1, c2, c3, μ, r, ⟨t1, hm, e1⟩, _, h1, h2, h3, hμ, hr, e⟩ := hF t ht v hv
    have e1' : t0 = t1 + 0 := e1
    have k : t0 ≤ m := by rw [e1']; exact hT _ hm
    exact ⟨t0, c1, c2, c3, μ, r, k, h1, h2, h3, hμ, hr, e⟩

/-! ## the reflected links -/

/-- the time of the mirror image of a link (time-like: 2H − 1 − t, space-like: 2H − t) -/
def mirT (H : Nat) (l : Lnk) : Nat := cond (Nat.beq l.2.2.2.2 0) (2 * H - 1 - l.1) (2 * H - l.1)

/-- the plaquette set of the mirror images of the links of Lk translated by a -/
def mirSet (H a : Nat) (Lk : List Lnk) : List (Site × (Dir × Dir)) :=
  Lk.map (fun l => plaqOf H (mirT H (l.1 + a, l.2), l.2))

theorem beq_ne {μ : Nat} (h : μ ≠ 0) : Nat.beq μ 0 = false := by
  cases eb : Nat.beq μ 0 with
  | false => rfl
  | true => exact absurd (SMatLook.beq_t eb) h

theorem mirSet_cov (H a : Nat) (Lk : List Lnk) :
    ∀ l, mirP H (shP (fun x => memL x Lk) a) l → memL (plaqOf H l) (mirSet H a Lk) := by
  intro l hl
  obtain ⟨t, ⟨t0, hm, et⟩, hc⟩ := hl
  have et' : t = t0 + a := et
  have em : l.1 = mirT H (t0 + a, l.2) := by
    unfold mirT
    rw [← et']
    cases hc with
    | inl h =>
      show l.1 = cond (Nat.beq l.2.2.2.2 0) _ _
      rw [h.1]
      show l.1 = 2 * H - 1 - t
      rw [← h.2, LibNatSub.add_sub_r, LibNatSub.add_sub_l]
    | inr h =>
      show l.1 = cond (Nat.beq l.2.2.2.2 0) _ _
      rw [beq_ne h.1]
      show l.1 = 2 * H - t
      rw [← h.2, LibNatSub.add_sub_l]
  have e : plaqOf H l = plaqOf H (mirT H (t0 + a, l.2), l.2) := by
    show (site H l.1 l.2.1 l.2.2.1 l.2.2.2.1, MaskCover.planeOf l.2.2.2.2) =
      (site H (mirT H (t0 + a, l.2)) l.2.1 l.2.2.1 l.2.2.2.1, MaskCover.planeOf l.2.2.2.2)
    rw [← em]
  rw [e]
  exact memL_map (fun l => plaqOf H (mirT H (l.1 + a, l.2), l.2)) Lk (t0, l.2) hm

/-- **the mirror plaquettes lie in the slab [lo′, lo′ + m + 1] when lo′ + m + a + 1 = 2H** -/
theorem mirSet_time (H a m lo' : Nat) (Lk : List Lnk) (hT : ∀ l, memL l Lk → l.1 ≤ m)
    (e2 : lo' + m + a + 1 = 2 * H) : ∀ b, memL b (mirSet H a Lk) → SlabSepW.AtTimeW H lo' (m + 1) b := by
  intro b hb
  obtain ⟨l, hl, e⟩ := memL_map_inv _ Lk b hb
  obtain ⟨d, ed⟩ := LibNatSub.le_ex (hT l hl)
  -- ed : m = l.1 + d
  have hw : 2 * H = lo' + d + (l.1 + a) + 1 := by
    rw [← e2, ed]; lib_nat
  cases Nat.decEq l.2.2.2.2 0 with
  | isTrue h0 =>
    refine ⟨d, ?_, l.2.1, l.2.2.1, l.2.2.2.1, ?_⟩
    · rw [ed]; exact Nat.le_trans (Nat.le_add_left d l.1) (Nat.le_succ _)
    · rw [e]
      show site H (mirT H (l.1 + a, l.2)) l.2.1 l.2.2.1 l.2.2.2.1 = site H (lo' + d) l.2.1 l.2.2.1 l.2.2.2.1
      have em : mirT H (l.1 + a, l.2) = lo' + d := by
        unfold mirT
        show cond (Nat.beq l.2.2.2.2 0) _ _ = _
        rw [h0]
        show 2 * H - 1 - (l.1 + a) = lo' + d
        rw [hw, LibNatSub.add_sub_r, LibNatSub.add_sub_r]
      rw [em]
  | isFalse n0 =>
    refine ⟨d + 1, ?_, l.2.1, l.2.2.1, l.2.2.2.1, ?_⟩
    · rw [ed]; exact Nat.succ_le_succ (Nat.le_add_left d l.1)
    · rw [e]
      show site H (mirT H (l.1 + a, l.2)) l.2.1 l.2.2.1 l.2.2.2.1 = site H (lo' + (d + 1)) l.2.1 l.2.2.1 l.2.2.2.1
      have em : mirT H (l.1 + a, l.2) = lo' + (d + 1) := by
        unfold mirT
        show cond (Nat.beq l.2.2.2.2 0) _ _ = _
        rw [beq_ne n0]
        show 2 * H - (l.1 + a) = lo' + (d + 1)
        rw [hw, show lo' + d + (l.1 + a) + 1 = lo' + (d + 1) + (l.1 + a) by lib_nat, LibNatSub.add_sub_r]
      rw [em]

theorem mirSet_len (H a : Nat) (Lk : List Lnk) : (mirSet H a Lk).length = Lk.length := len_map _ Lk

end LinkMask

#print axioms LinkMask.memL_map
#print axioms LinkMask.memL_map_inv
#print axioms LinkMask.link_blocks
#print axioms LinkMask.link_dep
#print axioms LinkMask.shSet_cov
#print axioms LinkMask.shSet_time
#print axioms LinkMask.shSet_len
#print axioms LinkMask.mirSet_cov
#print axioms LinkMask.mirSet_time
#print axioms LinkMask.mirSet_len
#print axioms LinkMask.low_of_link
