/-
  ym/SliceTree — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47a): the tree of the periodic slice of a box.
  Sides L = (L1, L2, L3) with m + 1 sites.  From every site but the last one link goes to a site with a larger number (td): these m links
  form a tree.  The three links of the last site close the three periodic directions.  The links are numbered in this order (nu): the tree,
  the three closing links, the 2 m others.
    un_nu     the numbering has an inverse
    tree      **the first m links form a tree in the sense of ym/GaugeFix**
    closed    the plaquettes of the slice close
    slice     **the loss of the slice of a box from the condition on the blocks (HolLoss.SliceFib), with j = 3**
  The identification of this kernel, with the links in this order, with the box partition function is not made here.
  Lean 4 core only, no axioms.
-/
import ym.HolLoss
import ym.BoxKer

namespace SliceTree

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open GaussSum CellLoss GroupMv PairCube CubeMono PolyInv SliceGp PushProd LinkInv PolyMap PolyLoss GaugeAct SliceLoss
open BoxKer (Tr In up3 up3_in si si_lt sts3 sts3_in pl3)
open TwistBox (inc inc_lt rg rg_lt fm mem_fm mix)
open BoxMap (dm dm_eq dm_spec)
open GaugeFix (Tree rp rp_o)
open BoxLoss (Cw)
open CellMean (pk)

/-! ## links which go up -/

/-- if the first vertices of the links are different and no later link meets an earlier first vertex, the links form a tree -/
theorem tree_of (v : Nat) : ∀ (m : Nat) (s t : Nat → Nat), (∀ i, i < m → s i < v) → (∀ i, i < m → t i ≠ s i) →
    (∀ i j, i < j → j < m → s j ≠ s i ∧ t j ≠ s i) → Tree v m s t
  | 0, _, _, _, _, _ => trivial
  | m + 1, s, t, h1, h2, h3 => by
    have es : ∀ i, i < m → rp (s 0) (t 0) (s (i + 1)) = s (i + 1) := fun i hi => rp_o _ _ _ (h3 0 (i + 1) (Nat.succ_pos i) (Nat.succ_lt_succ hi)).1
    have et : ∀ i, i < m → rp (s 0) (t 0) (t (i + 1)) = t (i + 1) := fun i hi => rp_o _ _ _ (h3 0 (i + 1) (Nat.succ_pos i) (Nat.succ_lt_succ hi)).2
    refine ⟨h1 0 (Nat.succ_pos m), h2 0 (Nat.succ_pos m), tree_of v m _ _ (fun i hi => ?_) (fun i hi => ?_) (fun i j hij hj => ?_)⟩
    · show rp (s 0) (t 0) (s (i + 1)) < v
      rw [es i hi]
      exact h1 (i + 1) (Nat.succ_lt_succ hi)
    · show rp (s 0) (t 0) (t (i + 1)) ≠ rp (s 0) (t 0) (s (i + 1))
      rw [es i hi, et i hi]
      exact h2 (i + 1) (Nat.succ_lt_succ hi)
    · show rp (s 0) (t 0) (s (j + 1)) ≠ rp (s 0) (t 0) (s (i + 1)) ∧ rp (s 0) (t 0) (t (j + 1)) ≠ rp (s 0) (t 0) (s (i + 1))
      rw [es i (Nat.lt_trans hij hj), es j hj, et j hj]
      exact h3 (i + 1) (j + 1) (Nat.succ_lt_succ hij) (Nat.succ_lt_succ hj)

/-! ## small numbers -/

theorem ltp (n k : Nat) (h : 0 < k) : n < n + k := Nat.add_lt_add_left h n

theorem inc_low (s x : Nat) (h : x + 1 < s) : inc s x = x + 1 := by
  unfold inc
  rw [if_neg (fun e => by rw [e] at h; exact Nat.lt_irrefl _ h)]

theorem lt_ne (a b : Nat) (h : a < b + 1) (n : a ≠ b) : a < b := by
  cases Nat.lt_or_ge a b with
  | inl g => exact g
  | inr g => exact absurd (Nat.le_antisymm (Nat.le_of_lt_succ h) g) n

theorem up1 (a b : Nat) (h : a < b) (n : a + 1 ≠ b) : a + 1 < b := by
  cases Nat.lt_or_ge (a + 1) b with
  | inl g => exact g
  | inr g => exact absurd (Nat.le_antisymm h g) n

/-- k − m -/
def sb : Nat → Nat → Nat
  | 0, k => k
  | m + 1, k => sb m (Nat.pred k)
theorem sb_add : ∀ m k, sb m (m + k) = k
  | 0, k => Nat.zero_add k
  | m + 1, k => by
    rw [Nat.succ_add]
    exact sb_add m k

theorem lt3 (P : Nat → Prop) (h0 : P 0) (h1 : P 1) (h2 : P 2) : ∀ k, k < 3 → P k
  | 0, _ => h0
  | 1, _ => h1
  | 2, _ => h2
  | k + 3, h => absurd (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ h))) (Nat.not_lt_zero k)

/-- the place of the direction μ among the two directions other than d, and back -/
def ix : Nat → Nat → Nat
  | 0, μ => Nat.pred μ
  | 1, μ => cond (Nat.beq μ 0) 0 1
  | _ + 2, μ => μ
def xi : Nat → Nat → Nat
  | 0, e => e + 1
  | 1, e => cond (Nat.beq e 0) 0 2
  | _ + 2, e => e
theorem xi_ix : ∀ d, d < 3 → ∀ μ, μ < 3 → μ ≠ d → ix d μ < 2 ∧ xi d (ix d μ) = μ :=
  lt3 _ (lt3 _ (fun h => absurd rfl h) (fun _ => ⟨by decide, rfl⟩) (fun _ => ⟨by decide, rfl⟩))
    (lt3 _ (fun _ => ⟨by decide, rfl⟩) (fun h => absurd rfl h) (fun _ => ⟨by decide, rfl⟩))
    (lt3 _ (fun _ => ⟨by decide, rfl⟩) (fun _ => ⟨by decide, rfl⟩) (fun h => absurd rfl h))

/-! ## the direction of the tree -/

def tdn (B C b c : Nat) : Nat := match Nat.decEq (c + 1) C with
  | isFalse _ => 2
  | isTrue _ => match Nat.decEq (b + 1) B with
    | isFalse _ => 1
    | isTrue _ => 0

theorem tdn_spec (B C b c : Nat) : (c + 1 ≠ C ∧ tdn B C b c = 2) ∨ (c + 1 = C ∧ b + 1 ≠ B ∧ tdn B C b c = 1) ∨ (c + 1 = C ∧ b + 1 = B ∧ tdn B C b c = 0) := by
  unfold tdn
  cases Nat.decEq (c + 1) C with
  | isFalse h => exact Or.inl ⟨h, rfl⟩
  | isTrue h =>
    cases Nat.decEq (b + 1) B with
    | isFalse h' => exact Or.inr (Or.inl ⟨h, h', rfl⟩)
    | isTrue h' => exact Or.inr (Or.inr ⟨h, h', rfl⟩)

section
variable (L : Tr)

/-- the direction of the tree link at z -/
def td (z : Tr) : Nat := tdn L.2.1 L.2.2 z.2.1 z.2.2

theorem td_spec (z : Tr) : (z.2.2 + 1 ≠ L.2.2 ∧ td L z = 2) ∨ (z.2.2 + 1 = L.2.2 ∧ z.2.1 + 1 ≠ L.2.1 ∧ td L z = 1) ∨ (z.2.2 + 1 = L.2.2 ∧ z.2.1 + 1 = L.2.1 ∧ td L z = 0) :=
  tdn_spec L.2.1 L.2.2 z.2.1 z.2.2

theorem td_lt (z : Tr) : td L z < 3 := by
  rcases td_spec L z with ⟨_, e⟩ | ⟨_, _, e⟩ | ⟨_, _, e⟩
  · rw [e]; decide
  · rw [e]; decide
  · rw [e]; decide

/-- the site with the number i -/
def dz (i : Nat) : Tr := ((dm L.2.1 (dm L.2.2 i).1).1, (dm L.2.1 (dm L.2.2 i).1).2, (dm L.2.2 i).2)

theorem dz_si (z : Tr) (h : In L z) : dz L (si L z) = z := by
  unfold dz si
  rw [dm_eq L.2.2 _ _ h.2.2]
  show ((dm L.2.1 (z.1 * L.2.1 + z.2.1)).1, (dm L.2.1 (z.1 * L.2.1 + z.2.1)).2, z.2.2) = z
  rw [dm_eq L.2.1 _ _ h.2.1]

variable (m : Nat) (hV : L.1 * L.2.1 * L.2.2 = m + 1)

include hV in
theorem pos3 : 0 < L.2.2 := by
  cases Nat.lt_or_ge 0 L.2.2 with
  | inl g => exact g
  | inr g =>
    rw [Nat.le_antisymm g (Nat.zero_le _), Nat.mul_zero] at hV
    exact Nat.noConfusion hV
include hV in
theorem pos2 : 0 < L.2.1 := by
  cases Nat.lt_or_ge 0 L.2.1 with
  | inl g => exact g
  | inr g =>
    rw [Nat.le_antisymm g (Nat.zero_le _), Nat.mul_zero, Nat.zero_mul] at hV
    exact Nat.noConfusion hV

include hV in
theorem dz_in (i : Nat) (hi : i < m + 1) : In L (dz L i) ∧ si L (dz L i) = i := by
  obtain ⟨c1, c2⟩ := dm_spec L.2.2 (pos3 L m hV) i
  obtain ⟨b1, b2⟩ := dm_spec L.2.1 (pos2 L m hV) (dm L.2.2 i).1
  have e : si L (dz L i) = i := by
    show ((dm L.2.1 (dm L.2.2 i).1).1 * L.2.1 + (dm L.2.1 (dm L.2.2 i).1).2) * L.2.2 + (dm L.2.2 i).2 = i
    rw [← b2, ← c2]
  refine ⟨⟨?_, b1, c1⟩, e⟩
  cases Nat.lt_or_ge (dz L i).1 L.1 with
  | inl g => exact g
  | inr g =>
    have a1 : L.1 * L.2.1 * L.2.2 ≤ ((dz L i).1 * L.2.1 + (dz L i).2.1) * L.2.2 :=
      Nat.mul_le_mul (Nat.le_trans (Nat.mul_le_mul g (Nat.le_refl _)) (Nat.le_add_right _ _)) (Nat.le_refl _)
    have a2 : m + 1 ≤ i := by
      rw [← hV]
      exact Nat.le_trans (Nat.le_trans a1 (Nat.le_add_right _ (dz L i).2.2)) (Nat.le_of_eq e)
    exact absurd hi (Nat.not_lt_of_le a2)

include hV in
/-- **the tree link goes to a site with a larger number** -/
theorem td_gt (z : Tr) (h : In L z) (hm : si L z ≠ m) : si L z < si L (up3 L z (td L z)) := by
  rcases td_spec L z with ⟨q, e⟩ | ⟨_, q, e⟩ | ⟨q1, q2, e⟩
  · rw [e]
    show (z.1 * L.2.1 + z.2.1) * L.2.2 + z.2.2 < (z.1 * L.2.1 + z.2.1) * L.2.2 + inc L.2.2 z.2.2
    rw [inc_low _ _ (up1 _ _ h.2.2 q)]
    exact Nat.lt_succ_self _
  · rw [e]
    show (z.1 * L.2.1 + z.2.1) * L.2.2 + z.2.2 < (z.1 * L.2.1 + inc L.2.1 z.2.1) * L.2.2 + z.2.2
    rw [inc_low _ _ (up1 _ _ h.2.1 q), show (z.1 * L.2.1 + (z.2.1 + 1)) * L.2.2 = (z.1 * L.2.1 + z.2.1) * L.2.2 + L.2.2 by lib_nat]
    exact Nat.add_lt_add_right (ltp _ _ (pos3 L m hV)) _
  · rw [e]
    show (z.1 * L.2.1 + z.2.1) * L.2.2 + z.2.2 < (inc L.1 z.1 * L.2.1 + z.2.1) * L.2.2 + z.2.2
    have ne : z.1 + 1 ≠ L.1 := fun eA => hm (by
      have r : (z.1 * L.2.1 + z.2.1) * L.2.2 + z.2.2 + 1 = L.1 * L.2.1 * L.2.2 := by
        rw [← eA, ← q1, ← q2]
        lib_nat
      exact Nat.succ.inj (r.trans hV))
    rw [inc_low _ _ (up1 _ _ h.1 ne), show ((z.1 + 1) * L.2.1 + z.2.1) * L.2.2 = (z.1 * L.2.1 + z.2.1) * L.2.2 + L.2.1 * L.2.2 by lib_nat]
    have p : 1 * 1 ≤ L.2.1 * L.2.2 := Nat.mul_le_mul (pos2 L m hV) (pos3 L m hV)
    exact Nat.add_lt_add_right (ltp _ _ p) _

/-! ## the numbering of the links -/

/-- the number of the link (z, μ) -/
def nu (z : Tr) (μ : Nat) : Nat := match Nat.decEq (si L z) m with
  | isTrue _ => m + μ
  | isFalse _ => match Nat.decEq μ (td L z) with
    | isTrue _ => si L z
    | isFalse _ => m + 3 + (si L z * 2 + ix (td L z) μ)

theorem nu_c (z : Tr) (μ : Nat) (h : si L z = m) : nu L m z μ = m + μ := by
  unfold nu
  cases Nat.decEq (si L z) m with
  | isTrue _ => rfl
  | isFalse q => exact absurd h q
theorem nu_t (z : Tr) (μ : Nat) (h : si L z ≠ m) (e : μ = td L z) : nu L m z μ = si L z := by
  unfold nu
  cases Nat.decEq (si L z) m with
  | isTrue q => exact absurd q h
  | isFalse _ =>
    cases Nat.decEq μ (td L z) with
    | isTrue _ => rfl
    | isFalse q => exact absurd e q
theorem nu_r (z : Tr) (μ : Nat) (h : si L z ≠ m) (e : μ ≠ td L z) : nu L m z μ = m + 3 + (si L z * 2 + ix (td L z) μ) := by
  unfold nu
  cases Nat.decEq (si L z) m with
  | isTrue q => exact absurd q h
  | isFalse _ =>
    cases Nat.decEq μ (td L z) with
    | isTrue q => exact absurd q e
    | isFalse _ => rfl

/-- the number of the site and the direction of the link with the number k -/
def un (k : Nat) : Nat × Nat := match Nat.decLt k m with
  | isTrue _ => (k, td L (dz L k))
  | isFalse _ => match Nat.decLt k (m + 3) with
    | isTrue _ => (m, sb m k)
    | isFalse _ => ((dm 2 (sb (m + 3) k)).1, xi (td L (dz L (dm 2 (sb (m + 3) k)).1)) (dm 2 (sb (m + 3) k)).2)

theorem un_lo (k : Nat) (h : k < m) : un L m k = (k, td L (dz L k)) := by
  unfold un
  cases Nat.decLt k m with
  | isTrue _ => rfl
  | isFalse q => exact absurd h q
theorem un_mi (μ : Nat) (h : μ < 3) : un L m (m + μ) = (m, μ) := by
  unfold un
  cases Nat.decLt (m + μ) m with
  | isTrue q => exact absurd q (Nat.not_lt_of_le (Nat.le_add_right _ _))
  | isFalse _ =>
    cases Nat.decLt (m + μ) (m + 3) with
    | isTrue _ =>
      show (m, sb m (m + μ)) = (m, μ)
      rw [sb_add]
    | isFalse q => exact absurd (Nat.add_lt_add_left h m) q
theorem un_hi (q : Nat) : un L m (m + 3 + q) = ((dm 2 q).1, xi (td L (dz L (dm 2 q).1)) (dm 2 q).2) := by
  unfold un
  cases Nat.decLt (m + 3 + q) m with
  | isTrue g => exact absurd g (Nat.not_lt_of_le (Nat.le_trans (Nat.le_add_right m 3) (Nat.le_add_right _ _)))
  | isFalse _ =>
    cases Nat.decLt (m + 3 + q) (m + 3) with
    | isTrue g => exact absurd g (Nat.not_lt_of_le (Nat.le_add_right _ _))
    | isFalse _ =>
      show ((dm 2 (sb (m + 3) (m + 3 + q))).1, xi (td L (dz L (dm 2 (sb (m + 3) (m + 3 + q))).1)) (dm 2 (sb (m + 3) (m + 3 + q))).2) = _
      rw [sb_add]

include hV in
theorem si_m (z : Tr) (h : In L z) : si L z < m + 1 := by
  rw [← hV]
  exact si_lt L z h

include hV in
/-- **the numbering has an inverse** -/
theorem un_nu (z : Tr) (h : In L z) (μ : Nat) (hμ : μ < 3) : un L m (nu L m z μ) = (si L z, μ) := by
  cases Nat.decEq (si L z) m with
  | isTrue e => rw [nu_c L m z μ e, un_mi L m μ hμ, e]
  | isFalse n =>
    cases Nat.decEq μ (td L z) with
    | isTrue e => rw [nu_t L m z μ n e, un_lo L m _ (lt_ne _ _ (si_m L m hV z h) n), dz_si L z h, ← e]
    | isFalse q =>
      obtain ⟨x1, x2⟩ := xi_ix _ (td_lt L z) μ hμ q
      rw [nu_r L m z μ n q, un_hi, dm_eq 2 _ _ x1]
      show (si L z, xi (td L (dz L (si L z))) (ix (td L z) μ)) = (si L z, μ)
      rw [dz_si L z h, x2]

include hV in
theorem nu_lt (z : Tr) (h : In L z) (μ : Nat) (hμ : μ < 3) : nu L m z μ < m + m + 3 + m := by
  have e3 : m + 3 + m * 2 = m + m + 3 + m := by lib_nat
  cases Nat.decEq (si L z) m with
  | isTrue e =>
    rw [nu_c L m z μ e, ← e3]
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hμ m) (Nat.le_add_right _ _)
  | isFalse n =>
    have lt := lt_ne _ _ (si_m L m hV z h) n
    cases Nat.decEq μ (td L z) with
    | isTrue e =>
      rw [nu_t L m z μ n e]
      exact Nat.lt_of_lt_of_le lt (Nat.le_add_left _ _)
    | isFalse q =>
      rw [nu_r L m z μ n q, ← e3]
      exact Nat.add_lt_add_left (mix _ _ _ _ lt (xi_ix _ (td_lt L z) μ hμ q).1) _

/-! ## the ends of the links -/

def sL (k : Nat) : Nat := (un L m k).1
def tL (k : Nat) : Nat := si L (up3 L (dz L (un L m k).1) (un L m k).2)

include hV in
theorem sL_nu (z : Tr) (h : In L z) (μ : Nat) (hμ : μ < 3) : sL L m (nu L m z μ) = si L z := by
  unfold sL
  rw [un_nu L m hV z h μ hμ]
include hV in
theorem tL_nu (z : Tr) (h : In L z) (μ : Nat) (hμ : μ < 3) : tL L m (nu L m z μ) = si L (up3 L z μ) := by
  unfold tL
  rw [un_nu L m hV z h μ hμ]
  show si L (up3 L (dz L (si L z)) μ) = _
  rw [dz_si L z h]

include hV in
/-- **the first m links form a tree** -/
theorem tree : Tree (m + 1) m (sL L m) (tL L m) := by
  have es : ∀ i, i < m → sL L m i = i := fun i hi => by
    unfold sL
    rw [un_lo L m i hi]
  have et : ∀ i, i < m → i < tL L m i := fun i hi => by
    obtain ⟨a, b⟩ := dz_in L m hV i (Nat.lt_succ_of_lt hi)
    have g := td_gt L m hV (dz L i) a (fun e => Nat.lt_irrefl m (by rw [b] at e; rw [e] at hi; exact hi))
    unfold tL
    rw [un_lo L m i hi]
    exact Nat.lt_of_le_of_lt (Nat.le_of_eq b.symm) g
  refine tree_of (m + 1) m _ _ (fun i hi => ?_) (fun i hi => ?_) (fun i j hij hj => ?_)
  · rw [es i hi]
    exact Nat.lt_succ_of_lt hi
  · rw [es i hi]
    exact fun e => Nat.lt_irrefl i (Nat.lt_of_lt_of_le (et i hi) (Nat.le_of_eq e))
  · rw [es i (Nat.lt_trans hij hj), es j hj]
    exact ⟨fun e => Nat.lt_irrefl i (Nat.lt_of_lt_of_le hij (Nat.le_of_eq e)),
      fun e => Nat.lt_irrefl i (Nat.lt_of_lt_of_le (Nat.lt_trans hij (et j hj)) (Nat.le_of_eq e))⟩

/-! ## the plaquettes and the links of the slice -/

def pc (z : Tr) (p : Nat × Nat) : Nat × Nat × Nat × Nat := (nu L m z p.1, nu L m (up3 L z p.1) p.2, nu L m (up3 L z p.2) p.1, nu L m z p.2)
def Pb : List (Nat × Nat × Nat × Nat) := fm (fun z => fm (fun p => [pc L m z p]) pl3) (sts3 L)
def Lb : List Nat := fm (fun z => fm (fun μ => [nu L m z μ]) (rg 3)) (sts3 L)

include hV in
theorem links (l : Nat) (h : l ∈ Lb L m) : l < m + m + 3 + m := by
  obtain ⟨z, hz, h⟩ := mem_fm _ _ _ h
  obtain ⟨μ, hμ, h⟩ := mem_fm _ _ _ h
  cases h with
  | head => exact nu_lt L m hV z (sts3_in L z hz) μ (rg_lt _ _ hμ)
  | tail _ h' => nomatch h'

include hV in
/-- **the plaquettes close** -/
theorem closed (e : Nat × Nat × Nat × Nat) (h : e ∈ Pb L m) : Cl (m + m + 3 + m) (sL L m) (tL L m) e := by
  obtain ⟨z, hz, h⟩ := mem_fm _ _ _ h
  obtain ⟨p, hp, h⟩ := mem_fm _ _ _ h
  have iz := sts3_in L z hz
  have one : ∀ μ ν, μ < 3 → ν < 3 → up3 L (up3 L z ν) μ = up3 L (up3 L z μ) ν → Cl (m + m + 3 + m) (sL L m) (tL L m) (pc L m z (μ, ν)) := fun μ ν hμ hν c =>
    { l1 := nu_lt L m hV z iz μ hμ
      l2 := nu_lt L m hV _ (up3_in L z iz μ) ν hν
      l3 := nu_lt L m hV _ (up3_in L z iz ν) μ hμ
      l4 := nu_lt L m hV z iz ν hν
      c1 := (sL_nu L m hV _ (up3_in L z iz μ) ν hν).trans (tL_nu L m hV z iz μ hμ).symm
      c2 := (tL_nu L m hV _ (up3_in L z iz ν) μ hμ).trans ((congrArg (si L) c).trans (tL_nu L m hV _ (up3_in L z iz μ) ν hν).symm)
      c3 := (tL_nu L m hV z iz ν hν).trans (sL_nu L m hV _ (up3_in L z iz ν) μ hμ).symm
      c4 := (sL_nu L m hV z iz ν hν).trans (sL_nu L m hV z iz μ hμ).symm }
  have all := BoxKer.pl3_all (fun p => Cl (m + m + 3 + m) (sL L m) (tL L m) (pc L m z p)) (one 0 1 (by decide) (by decide) rfl) (one 0 2 (by decide) (by decide) rfl)
    (one 1 2 (by decide) (by decide) rfl) p hp
  cases h with
  | head => exact all
  | tail _ h' => nomatch h'

/-! ## the loss -/

variable (a b : Q) (N : Nat) (w1 : Un ratR → Q) (l1 : List (Un ratR)) (k M : Nat)

/-- the power of the kernel of the slice of the box, k + k + 2 steps -/
def Wb : Cf ratR (m + m + 3 + m) → Cf ratR (m + m + 3 + m) → Q := HolLoss.Wp (m + 1) (m + m) 3 m (sL L m) (tL L m) a b (Lb L m) (Pb L m) N w1 l1 k

/-- **the condition on the blocks for a box (open: with c uniform in the box and M a power of the coupling)** -/
def BoxFib (c : Q) : Prop := HolLoss.SliceFib (m + 1) (m + m) 3 m (sL L m) (tL L m) a b (Lb L m) (Pb L m) N w1 l1 k M c

variable (a0 : ratO.le ratR.zero a) (b0 : ratO.le ratR.zero b)
  (w0 : ∀ u, ratO.le ratR.zero (w1 u)) (w11 : sm ratR w1 l1 = ratR.one)
  (E D : Nat) (hq : ∀ f, Pd D f → Ri ratR (unG ratR) w1 l1 f ∧ Li ratR (unG ratR) w1 l1 f) (hx : ChiExp.Exa w1 l1 D)
  (hE : M + 11 + 12 * dgr a b (Lb L m) (Pb L m) N ≤ E) (hE' : (m + m + 3 + m) * (dgr a b (Lb L m) (Pb L m) N * 2) ≤ E) (hD : (M + 2) + 3 * E + 9 ≤ D)

include hV a0 b0 w0 w11 hq hx hE hE' hD in
/-- **the loss of the slice of a box: the power of M is 9 for every box** -/
theorem slice (c : Q) (c0 : ratO.le ratR.zero c) (F : BoxFib L m a b N w1 l1 k M c) :
    ratO.le (ratR.mul (I ratR (wn w1 (m + m + 3 + m)) (ln l1 (m + m + 3 + m)) (fun p => Wb L m a b N w1 l1 k p p)) (I ratR (wn w1 (m + m + 3 + m)) (ln l1 (m + m + 3 + m)) (fun p => Wb L m a b N w1 l1 k p p)))
      (ratR.mul (ratR.mul c (pk (Cw M) 3)) (I ratR (wn w1 (m + m + 3 + m)) (ln l1 (m + m + 3 + m)) (fun p => I ratR (wn w1 (m + m + 3 + m)) (ln l1 (m + m + 3 + m)) (fun q =>
        ratR.mul (Wb L m a b N w1 l1 k p q) (Wb L m a b N w1 l1 k p q))))) :=
  HolLoss.slice (m + 1) (m + m) 3 m (sL L m) (tL L m) a b (Lb L m) (Pb L m) N w1 l1 k M (links L m hV) (closed L m hV) a0 b0 w0 w11 E D hq hx hE hE' hD (tree L m hV) c c0 F
end

end SliceTree

#print axioms SliceTree.tree_of
#print axioms SliceTree.td_gt
#print axioms SliceTree.un_nu
#print axioms SliceTree.tree
#print axioms SliceTree.closed
#print axioms SliceTree.slice
