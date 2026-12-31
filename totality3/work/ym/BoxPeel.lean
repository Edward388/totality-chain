/-
  ym/BoxPeel — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47m-8e): the plaquettes which fix the links of the slice of
  a box one after the other.
  Outside the tree and the last site, the link (z, μ) of ym/SliceTree is fixed by the plaquette at z in the direction μ and in the direction
  d of the tree at z.  Its other links are (z, d), which is in the tree, (z + μ, d), which is in the tree or closing or has the smaller
  direction d < μ, and (z + d, μ), where z + d has a larger number than z.  So the order is: μ = 2, 1, 0, and for each μ the sites by number.
    pe       **the list ls has the property Pe of ym/LinkVol**: each link occurs once in its plaquette and in no later one
    len      it has 2 m elements, one for each link which is integrated
    sub      its plaquettes are among those of the slice, each taken once
  These are the hypotheses on the list of plaquettes in ym/VolLoss.  Lean 4 core only, no axioms.
-/
import ym.SliceTree
import ym.LinkVol

namespace BoxPeel

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec (of_cert nn_add)
open GaussSum CellLoss
open BoxKer (Tr In up3 up3_in si sts3 sts3_in pl3)
open TwistBox (rg rg_lt fm mem_fm mix)
open SliceTree
open LinkVol (At Av Pe)

abbrev It := Nat × (Nat × Nat × Nat × Nat)

/-! ## lists -/

theorem sm_fm {A B : Type} (h : B → Q) (f : A → List B) : ∀ l, sm ratR h (fm f l) = sm ratR (fun a => sm ratR h (f a)) l
  | [] => rfl
  | a :: l => by
    show sm ratR h (f a ++ fm f l) = ratR.add (sm ratR h (f a)) (sm ratR (fun a => sm ratR h (f a)) l)
    rw [sm_app, sm_fm h f l]

theorem len_ap {A : Type} (l' : List A) : ∀ l : List A, (l ++ l').length = l.length + l'.length
  | [] => (Nat.zero_add _).symm
  | _ :: l => by
    show (l ++ l').length + 1 = l.length + 1 + l'.length
    rw [len_ap l' l, Nat.succ_add]

theorem len_fm {A B : Type} (f : A → List B) (k : Nat) (h : ∀ a, (f a).length = k) : ∀ l, (fm f l).length = l.length * k
  | [] => (Nat.zero_mul k).symm
  | a :: l => by
    show (f a ++ fm f l).length = (l.length + 1) * k
    rw [len_ap, h a, len_fm f k h l]
    lib_nat

theorem len_rg : ∀ n, (rg n).length = n
  | 0 => rfl
  | n + 1 => congrArg Nat.succ (len_rg n)

/-- the numbers decrease along the list -/
def Ds {A : Type} (key : A → Nat) : List A → Prop
  | [] => True
  | a :: l => (∀ b, b ∈ l → key b < key a) ∧ Ds key l

theorem ds_ap {A : Type} (key : A → Nat) (l' : List A) (h' : Ds key l') : ∀ l, Ds key l → (∀ a, a ∈ l → ∀ b, b ∈ l' → key b < key a) → Ds key (l ++ l')
  | [], _, _ => h'
  | a :: l, h, c => ⟨fun b hb => by
      cases MPIdent.mem_app_or hb with
      | inl g => exact h.1 b g
      | inr g => exact c a (List.Mem.head _) b g, ds_ap key l' h' l h.2 (fun x hx => c x (List.Mem.tail _ hx))⟩

theorem ds_fm {A : Type} (key : A → Nat) (f : Nat → List A) (h : ∀ n, Ds key (f n)) (c : ∀ i j, j < i → ∀ a, a ∈ f i → ∀ b, b ∈ f j → key b < key a) :
    ∀ n, Ds key (fm f (rg n))
  | 0 => trivial
  | n + 1 => ds_ap key _ (ds_fm key f h c n) (f n) (h n) (fun a ha b hb => by
      obtain ⟨j, hj, hb⟩ := mem_fm _ _ _ hb
      exact c n j (rg_lt n j hj) a ha b hb)

theorem ds_len {A : Type} (key : A → Nat) : ∀ (l : List A) (k : Nat), Ds key l → (∀ a, a ∈ l → key a < k) → l.length ≤ k
  | [], _, _, _ => Nat.zero_le _
  | a :: l, _, h, b => Nat.le_trans (Nat.succ_le_succ (ds_len key l (key a) h.2 h.1)) (b a (List.Mem.head _))

section
variable (L : Tr)

theorem ds1 (a b : Nat) : Ds (si L) (fm (fun c => [((a, b, c) : Tr)]) (rg L.2.2)) := by
  refine ds_fm (si L) (fun c => [((a, b, c) : Tr)]) (fun c => ?_) (fun i j hij x hx y hy => ?_) L.2.2
  · exact And.intro (fun _ h => nomatch h) trivial
  · cases hx with
    | tail _ h => nomatch h
    | head =>
      cases hy with
      | tail _ h => nomatch h
      | head => exact Nat.add_lt_add_left hij _

theorem ds2 (a : Nat) : Ds (si L) (fm (fun b => fm (fun c => [((a, b, c) : Tr)]) (rg L.2.2)) (rg L.2.1)) := by
  refine ds_fm (si L) (fun b => fm (fun c => [((a, b, c) : Tr)]) (rg L.2.2)) (ds1 L a) (fun i j hij x hx y hy => ?_) L.2.1
  obtain ⟨c, _, hx⟩ := mem_fm _ _ _ hx
  obtain ⟨c', hc', hy⟩ := mem_fm _ _ _ hy
  cases hx with
  | tail _ h => nomatch h
  | head =>
    cases hy with
    | tail _ h => nomatch h
    | head => exact Nat.lt_of_lt_of_le (mix _ _ _ _ (Nat.add_lt_add_left hij _) (rg_lt _ _ hc')) (Nat.le_add_right _ _)

theorem ds_sts : Ds (si L) (sts3 L) := by
  refine ds_fm (si L) (fun a => fm (fun b => fm (fun c => [((a, b, c) : Tr)]) (rg L.2.2)) (rg L.2.1)) (ds2 L) (fun i j hij x hx y hy => ?_) L.1
  obtain ⟨b, _, hx⟩ := mem_fm _ _ _ hx
  obtain ⟨c, _, hx⟩ := mem_fm _ _ _ hx
  obtain ⟨b', hb', hy⟩ := mem_fm _ _ _ hy
  obtain ⟨c', hc', hy⟩ := mem_fm _ _ _ hy
  cases hx with
  | tail _ h => nomatch h
  | head =>
    cases hy with
    | tail _ h => nomatch h
    | head => exact Nat.lt_of_lt_of_le (mix _ _ _ _ (Nat.lt_of_lt_of_le (mix _ _ _ _ hij (rg_lt _ _ hb')) (Nat.le_add_right _ _)) (rg_lt _ _ hc')) (Nat.le_add_right _ _)

theorem len_sts : (sts3 L).length = L.1 * (L.2.1 * L.2.2) := by
  have h := len_fm (fun a => fm (fun b => fm (fun c => [(a, b, c)]) (rg L.2.2)) (rg L.2.1)) (L.2.1 * L.2.2) (fun a => by
    have h := len_fm (fun b => fm (fun c => [(a, b, c)]) (rg L.2.2)) L.2.2 (fun b => by
      have h := len_fm (fun c => [(a, b, c)]) 1 (fun _ => rfl) (rg L.2.2)
      rw [len_rg, Nat.mul_one] at h
      exact h) (rg L.2.1)
    rw [len_rg] at h
    exact h) (rg L.1)
  rw [len_rg] at h
  exact h

variable (m : Nat)

/-! ## the plaquette of a link -/

def wq (z : Tr) (μ d : Nat) : Nat × Nat × Nat × Nat := match Nat.decLt μ d with
  | isTrue _ => pc L m z (μ, d)
  | isFalse _ => pc L m z (d, μ)
def ws (z : Tr) (μ : Nat) : Nat × Nat × Nat × Nat := wq L m z μ (td L z)

def it (z : Tr) (μ : Nat) : It := (si L z * 2 + ix (td L z) μ, ws L m z μ)

theorem ws_av (z : Tr) (μ l : Nat) (h1 : nu L m z μ ≠ l) (h2 : nu L m z (td L z) ≠ l) (h3 : nu L m (up3 L z μ) (td L z) ≠ l) (h4 : nu L m (up3 L z (td L z)) μ ≠ l) :
    Av l (ws L m z μ) := by
  unfold ws wq
  cases Nat.decLt μ (td L z) with
  | isTrue _ => exact ⟨h1, h3, h4, h2⟩
  | isFalse _ => exact ⟨h2, h4, h3, h1⟩

theorem ws_at (z : Tr) (μ l : Nat) (h1 : nu L m z μ = l) (h2 : nu L m z (td L z) ≠ l) (h3 : nu L m (up3 L z μ) (td L z) ≠ l) (h4 : nu L m (up3 L z (td L z)) μ ≠ l) :
    At l (ws L m z μ) := by
  unfold ws wq
  cases Nat.decLt μ (td L z) with
  | isTrue _ => exact At.a h1 h3 h4 h2
  | isFalse _ => exact At.d h2 h4 h3 h1

/-- the direction of the tree does not change along a smaller direction -/
theorem td_up (z : Tr) : ∀ μ, μ < td L z → td L (up3 L z μ) = td L z
  | 0, _ => rfl
  | μ + 1, h => by
    have h3 := td_lt L z
    have e : td L z = 2 := Nat.le_antisymm (Nat.le_of_lt_succ h3) (Nat.lt_of_le_of_lt (Nat.succ_le_succ (Nat.zero_le μ)) h)
    have e0 : μ = 0 := Nat.le_antisymm (Nat.le_of_lt_succ (Nat.lt_of_succ_lt_succ (by rw [e] at h; exact h))) (Nat.zero_le _)
    subst e0
    rw [e]
    have hc : z.2.2 + 1 ≠ L.2.2 := by
      rcases td_spec L z with ⟨q, _⟩ | ⟨_, _, q⟩ | ⟨_, _, q⟩
      · exact q
      · exact absurd (e.symm.trans q) (by decide)
      · exact absurd (e.symm.trans q) (by decide)
    rcases td_spec L (up3 L z 1) with ⟨_, q⟩ | ⟨q, _, _⟩ | ⟨q, _, _⟩
    · exact q
    · exact absurd q hc
    · exact absurd q hc

variable (hV : L.1 * L.2.1 * L.2.2 = m + 1)

include hV in
theorem nu_inj (z z' : Tr) (h : In L z) (h' : In L z') (μ μ' : Nat) (hμ : μ < 3) (hμ' : μ' < 3) (e : nu L m z μ = nu L m z' μ') : z = z' ∧ μ = μ' := by
  have a := (un_nu L m hV z h μ hμ).symm.trans ((congrArg (un L m) e).trans (un_nu L m hV z' h' μ' hμ'))
  refine ⟨?_, congrArg Prod.snd a⟩
  have b : si L z = si L z' := congrArg Prod.fst a
  rw [← dz_si L z h, b, dz_si L z' h']

include hV in
/-- the link occurs once in its plaquette -/
theorem it_at (z : Tr) (h : In L z) (hm : si L z ≠ m) (μ : Nat) (hμ : μ < 3) (o : μ ≠ td L z) : At (m + 3 + (it L m z μ).1) (it L m z μ).2 := by
  have hd := td_lt L z
  refine ws_at L m z μ _ (nu_r L m z μ hm o) (fun e => ?_) (fun e => ?_) (fun e => ?_)
  · exact o (nu_inj L m hV _ _ h h _ _ hd hμ (e.trans (nu_r L m z μ hm o).symm)).2.symm
  · exact o (nu_inj L m hV _ _ (up3_in L z h μ) h _ _ hd hμ (e.trans (nu_r L m z μ hm o).symm)).2.symm
  · have q := (nu_inj L m hV _ _ (up3_in L z h (td L z)) h _ _ hμ hμ (e.trans (nu_r L m z μ hm o).symm)).1
    have g := td_gt L m hV z h hm
    rw [q] at g
    exact Nat.lt_irrefl _ g

include hV in
/-- **an earlier link does not occur in the plaquette of a later one** -/
theorem it_av (z : Tr) (h : In L z) (hm : si L z ≠ m) (μ : Nat) (hμ : μ < 3)
    (z' : Tr) (h' : In L z') (hm' : si L z' ≠ m) (μ' : Nat) (hμ' : μ' < 3) (o' : μ' ≠ td L z') (c : μ < μ' ∨ (μ = μ' ∧ si L z' < si L z)) :
    Av (m + 3 + (it L m z' μ').1) (it L m z μ).2 := by
  have hd := td_lt L z
  have le : μ ≤ μ' := by
    cases c with
    | inl a => exact Nat.le_of_lt a
    | inr a => exact Nat.le_of_eq a.1
  have en := (nu_r L m z' μ' hm' o').symm
  refine ws_av L m z μ _ (fun e => ?_) (fun e => ?_) (fun e => ?_) (fun e => ?_)
  · obtain ⟨a, b⟩ := nu_inj L m hV _ _ h h' _ _ hμ hμ' (e.trans en)
    subst a
    cases c with
    | inl g => exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le g (Nat.le_of_eq b.symm))
    | inr g => exact Nat.lt_irrefl _ g.2
  · obtain ⟨a, b⟩ := nu_inj L m hV _ _ h h' _ _ hd hμ' (e.trans en)
    subst a
    exact o' b.symm
  · obtain ⟨a, b⟩ := nu_inj L m hV _ _ (up3_in L z h μ) h' _ _ hd hμ' (e.trans en)
    cases Nat.lt_or_ge μ (td L z) with
    | inl g =>
      refine o' ?_
      rw [← a, td_up L z μ g]
      exact b.symm
    | inr g =>
      have e2 : μ = td L z := Nat.le_antisymm (Nat.le_trans le (Nat.le_of_eq b.symm)) g
      have e3 : μ = μ' := e2.trans b
      -- then z' = z + d with the same direction
      cases c with
      | inl q => exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le q (Nat.le_of_eq e3.symm))
      | inr q =>
        have w := td_gt L m hV z h hm
        rw [← e2, a] at w
        exact Nat.lt_irrefl _ (Nat.lt_trans w q.2)
  · obtain ⟨a, b⟩ := nu_inj L m hV _ _ (up3_in L z h (td L z)) h' _ _ hμ hμ' (e.trans en)
    cases c with
    | inl g => exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le g (Nat.le_of_eq b.symm))
    | inr g =>
      have w := td_gt L m hV z h hm
      rw [a] at w
      exact Nat.lt_irrefl _ (Nat.lt_trans w g.2)

/-! ## the list -/

/-- the item of (z, μ) is put in front, if the link is not in the tree and not at the last site -/
def st (z : Tr) (μ : Nat) (acc : List It) : List It := match Nat.decEq (si L z) m with
  | isTrue _ => acc
  | isFalse _ => match Nat.decEq μ (td L z) with
    | isTrue _ => acc
    | isFalse _ => it L m z μ :: acc

theorem st_m (z : Tr) (μ : Nat) (acc : List It) (h : si L z = m) : st L m z μ acc = acc := by
  unfold st
  cases Nat.decEq (si L z) m with
  | isTrue _ => rfl
  | isFalse q => exact absurd h q
theorem st_n (z : Tr) (μ : Nat) (acc : List It) (h : μ = td L z) : st L m z μ acc = acc := by
  unfold st
  cases Nat.decEq (si L z) m with
  | isTrue _ => rfl
  | isFalse _ =>
    cases Nat.decEq μ (td L z) with
    | isTrue _ => rfl
    | isFalse q => exact absurd h q
theorem st_y (z : Tr) (μ : Nat) (acc : List It) (h : si L z ≠ m) (h' : μ ≠ td L z) : st L m z μ acc = it L m z μ :: acc := by
  unfold st
  cases Nat.decEq (si L z) m with
  | isTrue q => exact absurd q h
  | isFalse _ =>
    cases Nat.decEq μ (td L z) with
    | isTrue q => exact absurd q h'
    | isFalse _ => rfl
theorem st_c (z : Tr) (μ : Nat) (acc : List It) : st L m z μ acc = acc ∨ (si L z ≠ m ∧ μ ≠ td L z ∧ st L m z μ acc = it L m z μ :: acc) := by
  cases Nat.decEq (si L z) m with
  | isTrue q => exact Or.inl (st_m L m z μ acc q)
  | isFalse a =>
    cases Nat.decEq μ (td L z) with
    | isTrue q => exact Or.inl (st_n L m z μ acc q)
    | isFalse b => exact Or.inr ⟨a, b, st_y L m z μ acc a b⟩

def go (μ : Nat) : List Tr → List It → List It
  | [], acc => acc
  | z :: zs, acc => go μ zs (st L m z μ acc)

/-- **the plaquettes in their order** -/
def ls : List It := go L m 2 (sts3 L) (go L m 1 (sts3 L) (go L m 0 (sts3 L) []))

theorem go_mem (μ : Nat) (q : It) : ∀ (zs : List Tr) (acc : List It), q ∈ go L m μ zs acc → q ∈ acc ∨ ∃ z, z ∈ zs ∧ si L z ≠ m ∧ q = it L m z μ
  | [], _, h => Or.inl h
  | z :: zs, acc, h => by
    cases go_mem μ q zs _ h with
    | inr g =>
      obtain ⟨y, a, b⟩ := g
      exact Or.inr ⟨y, List.Mem.tail _ a, b⟩
    | inl g =>
      rcases st_c L m z μ acc with e | ⟨e1, _, e⟩
      · rw [e] at g
        exact Or.inl g
      · rw [e] at g
        cases g with
        | head => exact Or.inr ⟨z, List.Mem.head _, e1, rfl⟩
        | tail _ g => exact Or.inl g

include hV in
theorem go_pe (μ : Nat) (hμ : μ < 3) : ∀ (zs : List Tr) (acc : List It), (∀ z, z ∈ zs → In L z) → Ds (si L) zs → Pe (m + m) (m + 3) acc →
    (∀ z, z ∈ zs → si L z ≠ m → μ ≠ td L z → ∀ q, q ∈ acc → Av (m + 3 + (it L m z μ).1) q.2) → Pe (m + m) (m + 3) (go L m μ zs acc)
  | [], _, _, _, h, _ => h
  | z :: zs, acc, hi, hd, h, hA => by
    have iz := hi z (List.Mem.head _)
    show Pe (m + m) (m + 3) (go L m μ zs (st L m z μ acc))
    rcases st_c L m z μ acc with e | ⟨e1, e2, e⟩
    · rw [e]
      exact go_pe μ hμ zs acc (fun y hy => hi y (List.Mem.tail _ hy)) hd.2 h (fun y hy => hA y (List.Mem.tail _ hy))
    · rw [e]
      refine go_pe μ hμ zs _ (fun y hy => hi y (List.Mem.tail _ hy)) hd.2 ⟨?_, it_at L m hV z iz e1 μ hμ e2, fun q hq => hA z (List.Mem.head _) e1 e2 q hq, h⟩
        (fun y hy a b q hq => ?_)
      · have g := mix _ _ _ _ (lt_ne _ _ (si_m L m hV z iz) e1) (xi_ix _ (td_lt L z) μ hμ e2).1
        exact Nat.lt_of_lt_of_le g (Nat.le_of_eq (by lib_nat))
      · cases hq with
        | head => exact it_av L m hV z iz e1 μ hμ y (hi y (List.Mem.tail _ hy)) a μ hμ b (Or.inr ⟨rfl, hd.1 y hy⟩)
        | tail _ hq => exact hA y (List.Mem.tail _ hy) a b q hq

include hV in
/-- **each link occurs once in its plaquette and in no later one** -/
theorem pe : Pe (m + m) (m + 3) (ls L m) := by
  have hi := sts3_in L
  have hd := ds_sts L
  have lo : ∀ μ μ', μ < μ' → μ' < 3 → ∀ z, z ∈ sts3 L → si L z ≠ m → μ' ≠ td L z → ∀ y, y ∈ sts3 L → si L y ≠ m → Av (m + 3 + (it L m z μ').1) (it L m y μ).2 :=
    fun μ μ' h h3 z hz a b y hy c => it_av L m hV y (hi y hy) c μ (Nat.lt_trans h h3) z (hi z hz) a μ' h3 b (Or.inl h)
  have p0 := go_pe L m hV 0 (by decide) (sts3 L) [] hi hd trivial (fun _ _ _ _ _ h => nomatch h)
  have p1 := go_pe L m hV 1 (by decide) (sts3 L) _ hi hd p0 (fun z hz a b q hq => by
    rcases go_mem L m 0 q _ _ hq with g | ⟨y, hy, c, e⟩
    · nomatch g
    · rw [e]
      exact lo 0 1 (by decide) (by decide) z hz a b y hy c)
  refine go_pe L m hV 2 (by decide) (sts3 L) _ hi hd p1 (fun z hz a b q hq => ?_)
  rcases go_mem L m 1 q _ _ hq with g | ⟨y, hy, c, e⟩
  · rcases go_mem L m 0 q _ _ g with g | ⟨y, hy, c, e⟩
    · nomatch g
    · rw [e]
      exact lo 0 2 (by decide) (by decide) z hz a b y hy c
  · rw [e]
    exact lo 1 2 (by decide) (by decide) z hz a b y hy c

/-! ## the number of the plaquettes -/

/-- the number of items with the direction μ -/
def cn (μ : Nat) : List Tr → Nat
  | [] => 0
  | z :: zs => (st L m z μ []).length + cn μ zs

theorem go_len (μ : Nat) : ∀ (zs : List Tr) (acc : List It), (go L m μ zs acc).length = cn L m μ zs + acc.length
  | [], _ => (Nat.zero_add _).symm
  | z :: zs, acc => by
    show (go L m μ zs (st L m z μ acc)).length = (st L m z μ []).length + cn L m μ zs + acc.length
    rw [go_len μ zs]
    rcases st_c L m z μ acc with e | ⟨e1, e2, e⟩
    · have e' : st L m z μ [] = [] := by
        rcases st_c L m z μ [] with q | ⟨q1, q2, _⟩
        · exact q
        · have w := e.symm.trans (st_y L m z μ acc q1 q2)
          have l : acc.length = acc.length + 1 := congrArg List.length w
          exact absurd (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_of_eq l.symm)) (Nat.lt_irrefl _)
      rw [e, e']
      show cn L m μ zs + acc.length = 0 + cn L m μ zs + acc.length
      rw [Nat.zero_add]
    · rw [e, st_y L m z μ [] e1 e2]
      show cn L m μ zs + (acc.length + 1) = 1 + cn L m μ zs + acc.length
      lib_nat

theorem two (z : Tr) (hm : si L z ≠ m) : (st L m z 2 []).length + ((st L m z 1 []).length + (st L m z 0 []).length) = 2 := by
  rcases td_spec L z with ⟨_, e⟩ | ⟨_, _, e⟩ | ⟨_, _, e⟩
  · rw [st_n L m z 2 [] e.symm, st_y L m z 1 [] hm (by rw [e]; decide), st_y L m z 0 [] hm (by rw [e]; decide)]; rfl
  · rw [st_y L m z 2 [] hm (by rw [e]; decide), st_n L m z 1 [] e.symm, st_y L m z 0 [] hm (by rw [e]; decide)]; rfl
  · rw [st_y L m z 2 [] hm (by rw [e]; decide), st_y L m z 1 [] hm (by rw [e]; decide), st_n L m z 0 [] e.symm]; rfl

theorem cn3 : ∀ zs : List Tr, (∀ z, z ∈ zs → si L z ≠ m) → cn L m 2 zs + (cn L m 1 zs + cn L m 0 zs) = zs.length + zs.length
  | [], _ => rfl
  | z :: zs, h => by
    have a := two L m z (h z (List.Mem.head _))
    have b := cn3 zs (fun y hy => h y (List.Mem.tail _ hy))
    show (st L m z 2 []).length + cn L m 2 zs + ((st L m z 1 []).length + cn L m 1 zs + ((st L m z 0 []).length + cn L m 0 zs)) = zs.length + 1 + (zs.length + 1)
    have c : (st L m z 2 []).length + cn L m 2 zs + ((st L m z 1 []).length + cn L m 1 zs + ((st L m z 0 []).length + cn L m 0 zs))
        = (st L m z 2 []).length + ((st L m z 1 []).length + (st L m z 0 []).length) + (cn L m 2 zs + (cn L m 1 zs + cn L m 0 zs)) := by lib_nat
    rw [c, a, b]
    lib_nat

include hV in
/-- **one plaquette for each link** -/
theorem len : (ls L m).length = m + m := by
  have hl : (sts3 L).length = m + 1 := (len_sts L).trans (Eq.trans (by lib_nat) hV)
  have hd := ds_sts L
  have hb : ∀ z, z ∈ sts3 L → si L z < m + 1 := fun z hz => si_m L m hV z (sts3_in L z hz)
  unfold ls
  rw [go_len, go_len, go_len]
  generalize sts3 L = zs at hl hd hb ⊢
  cases zs with
  | nil => exact Nat.noConfusion hl
  | cons z zs =>
    have l1 : zs.length = m := Nat.succ.inj hl
    have a := ds_len (si L) zs (si L z) hd.2 hd.1
    rw [l1] at a
    have ez : si L z = m := Nat.le_antisymm (Nat.le_of_lt_succ (hb z (List.Mem.head _))) a
    have c := cn3 L m zs (fun y hy e => by
      have g := hd.1 y hy
      rw [e, ez] at g
      exact Nat.lt_irrefl _ g)
    show (st L m z 2 []).length + cn L m 2 zs + ((st L m z 1 []).length + cn L m 1 zs + ((st L m z 0 []).length + cn L m 0 zs + 0)) = m + m
    rw [st_m L m z 2 [] ez, st_m L m z 1 [] ez, st_m L m z 0 [] ez]
    refine Eq.trans ?_ (c.trans (by rw [l1]))
    show 0 + cn L m 2 zs + (0 + cn L m 1 zs + (0 + cn L m 0 zs + 0)) = cn L m 2 zs + (cn L m 1 zs + cn L m 0 zs)
    lib_nat

/-! ## the plaquettes are among those of the slice -/

section
variable (h : Nat × Nat × Nat × Nat → Q)

theorem go_sm (μ : Nat) : ∀ (zs : List Tr) (acc : List It), sm ratR (fun q : It => h q.2) (go L m μ zs acc)
    = ratR.add (sm ratR (fun z => sm ratR (fun q : It => h q.2) (st L m z μ [])) zs) (sm ratR (fun q : It => h q.2) acc)
  | [], acc => by
    show sm ratR (fun q : It => h q.2) acc = ratR.add ratR.zero (sm ratR (fun q : It => h q.2) acc)
    generalize sm ratR (fun q : It => h q.2) acc = t
    lib_ring
  | z :: zs, acc => by
    have e : sm ratR (fun q : It => h q.2) (st L m z μ acc) = ratR.add (sm ratR (fun q : It => h q.2) (st L m z μ [])) (sm ratR (fun q : It => h q.2) acc) := by
      cases Nat.decEq (si L z) m with
      | isTrue a =>
        rw [st_m L m z μ acc a, st_m L m z μ [] a]
        show _ = ratR.add ratR.zero _
        generalize sm ratR (fun q : It => h q.2) acc = t
        lib_ring
      | isFalse a =>
        cases Nat.decEq μ (td L z) with
        | isTrue b =>
          rw [st_n L m z μ acc b, st_n L m z μ [] b]
          show _ = ratR.add ratR.zero _
          generalize sm ratR (fun q : It => h q.2) acc = t
          lib_ring
        | isFalse b =>
          rw [st_y L m z μ acc a b, st_y L m z μ [] a b]
          show ratR.add (h (it L m z μ).2) (sm ratR (fun q : It => h q.2) acc) = ratR.add (ratR.add (h (it L m z μ).2) ratR.zero) (sm ratR (fun q : It => h q.2) acc)
          generalize sm ratR (fun q : It => h q.2) acc = t
          generalize h (it L m z μ).2 = u
          lib_ring
    show sm ratR (fun q : It => h q.2) (go L m μ zs (st L m z μ acc)) = ratR.add (ratR.add (sm ratR (fun q : It => h q.2) (st L m z μ []))
      (sm ratR (fun z => sm ratR (fun q : It => h q.2) (st L m z μ [])) zs)) (sm ratR (fun q : It => h q.2) acc)
    rw [go_sm μ zs, e]
    generalize sm ratR (fun q : It => h q.2) acc = t
    generalize sm ratR (fun q : It => h q.2) (st L m z μ []) = u
    generalize sm ratR (fun z => sm ratR (fun q : It => h q.2) (st L m z μ [])) zs = v
    lib_ring

variable (h0 : ∀ p, ratO.le ratR.zero (h p))

include h0 in
theorem site (z : Tr) : ratO.le (ratR.add (sm ratR (fun q : It => h q.2) (st L m z 2 [])) (ratR.add (sm ratR (fun q : It => h q.2) (st L m z 1 [])) (sm ratR (fun q : It => h q.2) (st L m z 0 []))))
    (sm ratR h (fm (fun p => [pc L m z p]) pl3)) := by
  show ratO.le _ (ratR.add (h (pc L m z (0, 1))) (ratR.add (h (pc L m z (0, 2))) (ratR.add (h (pc L m z (1, 2))) ratR.zero)))
  have p01 := h0 (pc L m z (0, 1))
  have p02 := h0 (pc L m z (0, 2))
  have p12 := h0 (pc L m z (1, 2))
  cases Nat.decEq (si L z) m with
  | isTrue a =>
    rw [st_m L m z 2 [] a, st_m L m z 1 [] a, st_m L m z 0 [] a]
    refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ p01 (nn_add ratR ratO _ _ p02 p12)) ?_
    show ratR.add _ (ratR.neg (ratR.add ratR.zero (ratR.add ratR.zero ratR.zero))) = _
    generalize h (pc L m z (0, 1)) = x
    generalize h (pc L m z (0, 2)) = y
    generalize h (pc L m z (1, 2)) = w
    lib_ring
  | isFalse a =>
    rcases td_spec L z with ⟨_, e⟩ | ⟨_, _, e⟩ | ⟨_, _, e⟩
    · have w1 : ws L m z 1 = pc L m z (1, 2) := (congrArg (wq L m z _) e).trans rfl
      have w0 : ws L m z 0 = pc L m z (0, 2) := (congrArg (wq L m z _) e).trans rfl
      rw [st_n L m z 2 [] e.symm, st_y L m z 1 [] a (by rw [e]; decide), st_y L m z 0 [] a (by rw [e]; decide)]
      refine of_cert ratR ratO _ _ _ p01 ?_
      show ratR.add _ (ratR.neg (ratR.add ratR.zero (ratR.add (ratR.add (h (ws L m z 1)) ratR.zero) (ratR.add (h (ws L m z 0)) ratR.zero)))) = _
      rw [w1, w0]
      generalize h (pc L m z (0, 1)) = x
      generalize h (pc L m z (0, 2)) = y
      generalize h (pc L m z (1, 2)) = w
      lib_ring
    · have w1 : ws L m z 2 = pc L m z (1, 2) := (congrArg (wq L m z _) e).trans rfl
      have w0 : ws L m z 0 = pc L m z (0, 1) := (congrArg (wq L m z _) e).trans rfl
      rw [st_y L m z 2 [] a (by rw [e]; decide), st_n L m z 1 [] e.symm, st_y L m z 0 [] a (by rw [e]; decide)]
      refine of_cert ratR ratO _ _ _ p02 ?_
      show ratR.add _ (ratR.neg (ratR.add (ratR.add (h (ws L m z 2)) ratR.zero) (ratR.add ratR.zero (ratR.add (h (ws L m z 0)) ratR.zero)))) = _
      rw [w1, w0]
      generalize h (pc L m z (0, 1)) = x
      generalize h (pc L m z (0, 2)) = y
      generalize h (pc L m z (1, 2)) = w
      lib_ring
    · have w1 : ws L m z 2 = pc L m z (0, 2) := (congrArg (wq L m z _) e).trans rfl
      have w0 : ws L m z 1 = pc L m z (0, 1) := (congrArg (wq L m z _) e).trans rfl
      rw [st_y L m z 2 [] a (by rw [e]; decide), st_y L m z 1 [] a (by rw [e]; decide), st_n L m z 0 [] e.symm]
      refine of_cert ratR ratO _ _ _ p12 ?_
      show ratR.add _ (ratR.neg (ratR.add (ratR.add (h (ws L m z 2)) ratR.zero) (ratR.add (ratR.add (h (ws L m z 1)) ratR.zero) ratR.zero))) = _
      rw [w1, w0]
      generalize h (pc L m z (0, 1)) = x
      generalize h (pc L m z (0, 2)) = y
      generalize h (pc L m z (1, 2)) = w
      lib_ring

include h0 in
/-- **the plaquettes are among those of the slice, each taken once** -/
theorem sub : ratO.le (sm ratR (fun q : It => h q.2) (ls L m)) (sm ratR h (Pb L m)) := by
  unfold ls Pb
  rw [go_sm, go_sm, go_sm, sm_fm]
  refine ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ ?_) (sm_mo ratR ratO (fun z => ratR.add (sm ratR (fun q : It => h q.2) (st L m z 2 []))
    (ratR.add (sm ratR (fun q : It => h q.2) (st L m z 1 [])) (sm ratR (fun q : It => h q.2) (st L m z 0 [])))) _ (sts3 L) (fun z _ => site L m h h0 z))
  rw [sm_ad, sm_ad]
  show ratR.add _ (ratR.add _ (ratR.add _ ratR.zero)) = _
  generalize sm ratR (fun z => sm ratR (fun q : It => h q.2) (st L m z 2 [])) (sts3 L) = x
  generalize sm ratR (fun z => sm ratR (fun q : It => h q.2) (st L m z 1 [])) (sts3 L) = y
  generalize sm ratR (fun z => sm ratR (fun q : It => h q.2) (st L m z 0 [])) (sts3 L) = w
  lib_ring
end
end

end BoxPeel

#print axioms BoxPeel.pe
#print axioms BoxPeel.len
#print axioms BoxPeel.sub
