/-
  ym/SiteOrd — T45, CL1-b3 (Band0, region of BandP, step 47m-15ax): the numbering of the sites of a box and its tree.
    Par       every site but the root z0 is reached from a site of smaller number by one of the shifts, and there without a twist
    order     a ring times a numbered set has a numbering which grows along the ring and along the set
    par_ring, par_cons   so the tree of a box is built one direction at a time
    roots     two copies of the sites (a complex field) are numbered with the two roots first
    par_two   each of the other sites has its parent there
    box       **the box of ym/BoxShift with any twists has such a numbering**
  The numbering of the links is not treated here.  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.BoxShift

namespace SiteOrd

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open OrthSys HalfOb RingForm RingMode AddRing RingShift BoxShift
open NumSys (Nm' nj)
open PivFun (su)
open ModeSum (su_ext)
open BoxPiv (pick pick_t pick_f su_spl)

/-- every site has a parent -/
def Par {Y : Type} (n : Nat) (U : Nat → (Sum Y Y → Q) → Sum Y Y → Q) (κ' : Y → Nat) (z0 : Y) : Prop :=
  ∀ x, x = z0 ∨ ∃ d z, d < n ∧ κ' z < κ' x ∧ ∀ f, U d f (Sum.inl z) = f (Sum.inl x) ∧ U d f (Sum.inr z) = f (Sum.inr x)

/-! ## numberings of a ring times a set -/

/-- two numbered sets one after the other -/
theorem nm_cat {X Y Z : Type} {s : (X → Q) → Q} {t : (Y → Q) → Q} {u : (Z → Q) → Q} {V M : Nat} {κ : Nat → X} {κ' : X → Nat} {ν : Nat → Y} {ν' : Y → Nat} (n : Nm' s V κ κ') (n' : Nm' t M ν ν')
    (l : X → Z) (r : Y → Z) (w : Z → Nat) (w1 : ∀ x, w (l x) = κ' x) (w2 : ∀ y, w (r y) = V + ν' y) (c : ∀ z, (∃ x, z = l x) ∨ ∃ y, z = r y)
    (h : ∀ f : Z → Q, u f = ratR.add (s (fun x => f (l x))) (t (fun y => f (r y)))) : Nm' u (V + M) (fun i => pick (l (κ i)) (r (ν (i - V))) (Nat.decLt i V)) w := by
  obtain ⟨h1, h2, h3, h4⟩ := n
  obtain ⟨k1, k2, k3, k4⟩ := n'
  have lo : ∀ i, i < V → pick (l (κ i)) (r (ν (i - V))) (Nat.decLt i V) = l (κ i) := fun i hi => pick_t _ _ hi _
  have hi' : ∀ i, pick (l (κ (V + i))) (r (ν (V + i - V))) (Nat.decLt (V + i) V) = r (ν i) := fun i => by
    rw [pick_f _ _ (Nat.not_lt_of_ge (Nat.le_add_right V i)), PivCat.sb_ad]
  refine ⟨fun z => ?_, fun z => ?_, fun i hi => ?_, fun f => ?_⟩
  · cases c z with
    | inl q =>
      obtain ⟨x, e⟩ := q
      rw [e, w1]
      exact Nat.lt_of_lt_of_le (h1 x) (Nat.le_add_right V M)
    | inr q =>
      obtain ⟨y, e⟩ := q
      rw [e, w2]
      exact Nat.add_lt_add_left (k1 y) V
  · cases c z with
    | inl q =>
      obtain ⟨x, e⟩ := q
      rw [e, w1]
      exact (lo _ (h1 x)).trans (congrArg l (h2 x))
    | inr q =>
      obtain ⟨y, e⟩ := q
      rw [e, w2]
      exact (hi' _).trans (congrArg r (k2 y))
  · cases Nat.lt_or_ge i V with
    | inl q =>
      dsimp only
      rw [lo i q, w1]
      exact h3 i q
    | inr q =>
      have e : V + (i - V) = i := LibNatSub.add_sub_of_le q
      generalize i - V = k at e
      subst e
      dsimp only
      rw [hi' k, w2, k3 k (Nat.lt_of_add_lt_add_left hi)]
  · rw [h, su_spl, ratR.add_comm]
    refine congr (congrArg ratR.add ?_) ?_
    · exact (k4 _).trans (su_ext M _ _ (fun i _ => congrArg f (hi' i).symm))
    · exact (h4 _).trans (su_ext V _ _ (fun i hi => congrArg f (lo i hi).symm))

/-- the numbers on the doubled ring -/
def dn {Y : Type} (j M : Nat) (k : Pt j × Y → Nat) : Pt (j + 1) × Y → Nat
  | (Sum.inl x, y) => k (x, y)
  | (Sum.inr x, y) => M + k (x, y)

theorem el_i {α β : Type} {e : Option β} {g : α → β} : ∀ {o : Option α} {z : β}, el e (fun y => some (g y)) o = some z → (o = none ∧ e = some z) ∨ ∃ y, o = some y ∧ g y = z
  | none, _, h => Or.inl ⟨rfl, h⟩
  | some y, _, h => Or.inr ⟨y, rfl, Option.some.inj h⟩

/-- **a numbering which grows** -/
theorem order {Y : Type} {t : (Y → Q) → Q} {V : Nat} {κ : Nat → Y} {κ' : Y → Nat} (n : Nm' t V κ κ') (z0 : Y) (h0 : κ' z0 = 0) : ∀ j, ∃ K K', Nm' (sp (ps j) t) (nj j V) K K' ∧ K' (p0 j, z0) = 0 ∧
    (∀ x y y', κ' y' < κ' y → K' (x, y') < K' (x, y)) ∧ ∀ x x' y, sc j x' = some x → K' (x', y) < K' (x, y)
  | 0 => by
    obtain ⟨h1, h2, h3, h4⟩ := n
    exact ⟨fun i => ((), κ i), fun p => κ' p.2, ⟨fun p => h1 p.2, fun p => congrArg (fun y => ((), y)) (h2 p.2), h3, fun f => h4 (fun y => f ((), y))⟩, h0, fun _ _ _ h => h, fun _ _ _ h => nomatch h⟩
  | j + 1 => by
    obtain ⟨K, K', a, b, c, d⟩ := order n z0 h0 j
    have q := nm_cat (Z := Pt (j + 1) × Y) (u := sp (ps (j + 1)) t) a a (fun p => (Sum.inl p.1, p.2)) (fun p => (Sum.inr p.1, p.2)) (dn j (nj j V) K') (fun _ => rfl) (fun _ => rfl)
      (fun z => by
        obtain ⟨x, y⟩ := z
        cases x with
        | inl x => exact Or.inl ⟨(x, y), rfl⟩
        | inr x => exact Or.inr ⟨(x, y), rfl⟩) (fun _ => rfl)
    refine ⟨_, _, q, b, fun x y y' h => ?_, fun x x' y h => ?_⟩
    · cases x with
      | inl x => exact c x y y' h
      | inr x => exact Nat.add_lt_add_left (c x y y' h) _
    · cases x' with
      | inl x' =>
        cases el_i (g := Sum.inl) h with
        | inl p =>
          have e : Sum.inr (p0 j) = x := Option.some.inj p.2
          rw [← e]
          exact Nat.lt_of_lt_of_le (a.1 (x', y)) (Nat.le_add_right _ _)
        | inr p =>
          obtain ⟨z, p1, p2⟩ := p
          rw [← p2]
          exact d z x' y p1
      | inr x' =>
        cases el_i (g := Sum.inr) h with
        | inl p => exact nomatch p.2
        | inr p =>
          obtain ⟨z, p1, p2⟩ := p
          rw [← p2]
          exact Nat.add_lt_add_left (d z x' y p1) _

/-! ## the tree -/

theorem us_v (j : Nat) (c s : Q) (x x' : Pt j) (h : sc j x' = some x) (f : Sum (Pt j) (Pt j) → Q) : Us j c s f (Sum.inl x') = f (Sum.inl x) ∧ Us j c s f (Sum.inr x') = f (Sum.inr x) := by
  constructor
  · show el _ _ (sc j x') = _
    rw [h]
    rfl
  · show el _ _ (sc j x') = _
    rw [h]
    rfl

theorem par_ring (j : Nat) (c s : Q) : ∃ K K', Nm' (ps j) (nj j 1) K K' ∧ K' (p0 j) = 0 ∧ Par 1 (rU j c s) K' (p0 j) := by
  have u : Nm' (ps 0) 1 (fun _ => ()) (fun _ => 0) := ⟨fun _ => Nat.lt_succ_self 0, fun _ => rfl, fun i h => (Nat.le_antisymm (Nat.le_of_lt_succ h) (Nat.zero_le i)).symm, fun f => by
    show f () = ratR.add (f ()) ratR.zero
    generalize f () = z
    lib_ring⟩
  obtain ⟨K, K', ⟨a1, a2, a3, a4⟩, b, _, d⟩ := order u () rfl j
  refine ⟨fun i => (K i).1, fun x => K' (x, ()), ⟨fun x => a1 _, fun x => congrArg Prod.fst (a2 (x, ())), a3, fun f => a4 (fun p => f p.1)⟩, b, fun x => ?_⟩
  cases pr_c j x with
  | inl h => exact Or.inl h.2
  | inr h =>
    obtain ⟨x', _, h2⟩ := h
    exact Or.inr ⟨0, x', Nat.lt_succ_self 0, d x x' () h2, us_v j c s x x' h2⟩

/-- **one more direction** -/
theorem par_cons {Y : Type} {t : (Y → Q) → Q} {V m : Nat} {κ : Nat → Y} {κ' : Y → Nat} {U : Nat → (Sum Y Y → Q) → Sum Y Y → Q} (n : Nm' t V κ κ') (z0 : Y) (h0 : κ' z0 = 0) (h : Par m U κ' z0) (j : Nat) (c s : Q) :
    ∃ K K', Nm' (sp (ps j) t) (nj j V) K K' ∧ K' (p0 j, z0) = 0 ∧ Par (m + 1) (cU j c s U) K' (p0 j, z0) := by
  obtain ⟨K, K', a, b, o1, o2⟩ := order n z0 h0 j
  refine ⟨K, K', a, b, fun x => ?_⟩
  obtain ⟨x, y⟩ := x
  cases h y with
  | inr q =>
    obtain ⟨d, z, d1, d2, d3⟩ := q
    exact Or.inr ⟨d + 1, (x, z), Nat.succ_lt_succ d1, o1 x y z d2, fun f => d3 (a1 f x)⟩
  | inl q =>
    cases pr_c j x with
    | inl p => exact Or.inl (by rw [p.2, q])
    | inr p =>
      obtain ⟨x', _, p2⟩ := p
      exact Or.inr ⟨0, (x', y), Nat.succ_pos m, o2 x x' y p2, fun f => us_v j c s x x' p2 (a2 f y)⟩

/-! ## the two roots first -/

/-- the numbers of the first copy -/
def a0 : Nat → Nat
  | 0 => 0
  | i + 1 => i + 2

/-- the numbers of the second copy -/
def b0 (v : Nat) : Nat → Nat
  | 0 => 1
  | i + 1 => v + i + 2

theorem a0_lt : ∀ p q, p < q → a0 p < a0 q
  | _, 0, h => absurd h (Nat.not_lt_zero _)
  | 0, q + 1, _ => Nat.succ_pos (q + 1)
  | _ + 1, _ + 1, h => Nat.succ_lt_succ h

theorem b0_lt (v : Nat) : ∀ p q, p < q → b0 v p < b0 v q
  | _, 0, h => absurd h (Nat.not_lt_zero _)
  | 0, q + 1, _ => Nat.succ_lt_succ (Nat.succ_pos (v + q))
  | _ + 1, _ + 1, h => Nat.add_lt_add_right (Nat.add_lt_add_left (Nat.lt_of_succ_lt_succ h) v) 2

section
variable {X : Type} {s : (X → Q) → Q} {v : Nat} {κ : Nat → X} {κ' : X → Nat}

def Kr (v : Nat) (κ : Nat → X) : Nat → Sum X X
  | 0 => Sum.inl (κ 0)
  | 1 => Sum.inr (κ 0)
  | i + 2 => pick (Sum.inl (κ (i + 1))) (Sum.inr (κ (i - v + 1))) (Nat.decLt i v)

def Kr' (v : Nat) (κ' : X → Nat) : Sum X X → Nat
  | Sum.inl x => a0 (κ' x)
  | Sum.inr x => b0 v (κ' x)

theorem kr_l (i : Nat) (h : i < v) : Kr v κ (i + 2) = Sum.inl (κ (i + 1)) := pick_t _ _ h _

theorem kr_r (i : Nat) : Kr v κ (v + i + 2) = Sum.inr (κ (i + 1)) := by
  have e : Kr v κ (v + i + 2) = Sum.inr (κ (v + i - v + 1)) := pick_f _ _ (Nat.not_lt_of_ge (Nat.le_add_right v i)) _
  rw [e, PivCat.sb_ad]

/-- **two copies, the roots first** -/
theorem roots (n : Nm' s (v + 1) κ κ') : Nm' (sd s s) (2 + (v + v)) (Kr v κ) (Kr' v κ') := by
  obtain ⟨h1, h2, h3, h4⟩ := n
  refine ⟨fun z => ?_, fun z => ?_, fun i hi => ?_, fun f => ?_⟩
  · rw [Nat.add_comm 2 (v + v)]
    cases z with
    | inl x =>
      show a0 (κ' x) < _
      have b := h1 x
      generalize κ' x = p at b ⊢
      cases p with
      | zero => exact Nat.succ_pos _
      | succ i => exact Nat.add_lt_add_right (Nat.lt_of_lt_of_le (Nat.lt_of_succ_lt_succ b) (Nat.le_add_right v v)) 2
    | inr x =>
      show b0 v (κ' x) < _
      have b := h1 x
      generalize κ' x = p at b ⊢
      cases p with
      | zero => exact Nat.succ_lt_succ (Nat.succ_pos _)
      | succ i => exact Nat.add_lt_add_right (Nat.add_lt_add_left (Nat.lt_of_succ_lt_succ b) v) 2
  · cases z with
    | inl x =>
      show Kr v κ (a0 (κ' x)) = _
      have b := h1 x
      have e := h2 x
      generalize κ' x = p at b e ⊢
      cases p with
      | zero => exact congrArg Sum.inl e
      | succ i => exact (kr_l i (Nat.lt_of_succ_lt_succ b)).trans (congrArg Sum.inl e)
    | inr x =>
      show Kr v κ (b0 v (κ' x)) = _
      have e := h2 x
      generalize κ' x = p at e ⊢
      cases p with
      | zero => exact congrArg Sum.inr e
      | succ i => exact (kr_r i).trans (congrArg Sum.inr e)
  · rw [Nat.add_comm 2 (v + v)] at hi
    cases i with
    | zero => exact congrArg a0 (h3 0 (Nat.succ_pos v))
    | succ i =>
      cases i with
      | zero => exact congrArg (b0 v) (h3 0 (Nat.succ_pos v))
      | succ i =>
        have hi' : i < v + v := Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hi)
        cases Nat.lt_or_ge i v with
        | inl l =>
          rw [show Kr v κ (i + 1 + 1) = Sum.inl (κ (i + 1)) from kr_l i l]
          exact congrArg a0 (h3 (i + 1) (Nat.succ_lt_succ l))
        | inr l =>
          have e : v + (i - v) = i := LibNatSub.add_sub_of_le l
          generalize i - v = k at e
          subst e
          rw [show Kr v κ (v + k + 1 + 1) = Sum.inr (κ (k + 1)) from kr_r k]
          exact congrArg (b0 v) (h3 (k + 1) (Nat.succ_lt_succ (Nat.lt_of_add_lt_add_left hi')))
  · show ratR.add (s (fun x => f (Sum.inl x))) (s (fun x => f (Sum.inr x))) = _
    rw [h4, h4, su_0, su_0, su_spl 2, su_spl v,
      su_ext v (fun i => f (Kr v κ (2 + (v + i)))) (fun i => f (Sum.inr (κ (i + 1)))) (fun i _ => by rw [Nat.add_comm 2 (v + i), kr_r]),
      su_ext v (fun i => f (Kr v κ (2 + i))) (fun i => f (Sum.inl (κ (i + 1)))) (fun i hi => by rw [Nat.add_comm 2 i, kr_l i hi])]
    show _ = ratR.add _ (ratR.add (f (Sum.inr (κ 0))) (ratR.add (f (Sum.inl (κ 0))) ratR.zero))
    generalize su v (fun i => f (Sum.inr (κ (i + 1)))) = x1
    generalize su v (fun i => f (Sum.inl (κ (i + 1)))) = x2
    lib_ring

/-- **every other site has its parent** -/
theorem par_two (n : Nm' s (v + 1) κ κ') (z0 : X) (h0 : κ' z0 = 0) (m : Nat) (U : Nat → (Sum X X → Q) → Sum X X → Q) (h : Par m U κ' z0) (i : Nat) (hi : i < v + v) :
    ∃ d q, d < m ∧ q < 2 + i ∧ ∀ f, U d f (Kr v κ q) = f (Kr v κ (2 + i)) := by
  obtain ⟨_, k2, k3, _⟩ := roots n
  have e := k3 (2 + i) (Nat.add_lt_add_left hi 2)
  generalize Kr v κ (2 + i) = z at e ⊢
  cases z with
  | inl x =>
    cases h x with
    | inl q =>
      have c : (0 : Nat) = i + 2 := by
        rw [Nat.add_comm i 2, ← e, q]
        show 0 = a0 (κ' z0)
        rw [h0]
        rfl
      exact Nat.noConfusion c
    | inr q =>
      obtain ⟨d, z, d1, d2, d3⟩ := q
      refine ⟨d, Kr' v κ' (Sum.inl z), d1, ?_, fun f => ?_⟩
      · rw [← e]
        exact a0_lt _ _ d2
      · rw [k2]
        exact (d3 f).1
  | inr x =>
    cases h x with
    | inl q =>
      have c : (1 : Nat) = i + 2 := by
        rw [Nat.add_comm i 2, ← e, q]
        show 1 = b0 v (κ' z0)
        rw [h0]
        rfl
      exact Nat.noConfusion (Nat.succ.inj c)
    | inr q =>
      obtain ⟨d, z, d1, d2, d3⟩ := q
      refine ⟨d, Kr' v κ' (Sum.inr z), d1, ?_, fun f => ?_⟩
      · rw [← e]
        exact b0_lt v _ _ d2
      · rw [k2]
        exact (d3 f).2
end

/-! ## the box -/

/-- **the numbering of the box** -/
theorem box (i j : Nat) (w0 w1 w2 w3 : Q × Q) : ∃ v K K', v + 1 = nj i (nj j (nj j (nj j 1))) ∧ Nm' (sd (sp (ps i) (sp (ps j) (sp (ps j) (ps j)))) (sp (ps i) (sp (ps j) (sp (ps j) (ps j))))) (2 + (v + v)) K K' ∧
    ∀ k, k < v + v → ∃ d q, d < 4 ∧ q < 2 + k ∧ ∀ f, bU i w0 j w1 w2 w3 d f (K q) = f (K (2 + k)) := by
  obtain ⟨K1, K1', a1, b1, c1⟩ := par_ring j w3.1 w3.2
  obtain ⟨K2, K2', a2, b2, c2⟩ := par_cons a1 _ b1 c1 j w2.1 w2.2
  obtain ⟨K3, K3', a3, b3, c3⟩ := par_cons a2 _ b2 c2 j w1.1 w1.2
  obtain ⟨K4, K4', a4, b4, c4⟩ := par_cons a3 _ b3 c3 i w0.1 w0.2
  generalize nj i (nj j (nj j (nj j 1))) = V at a4 ⊢
  cases V with
  | zero => exact absurd (a4.1 (p0 i, (p0 j, (p0 j, p0 j)))) (Nat.not_lt_zero _)
  | succ v => exact ⟨v, _, _, rfl, roots a4, fun k hk => par_two a4 _ b4 4 _ c4 k hk⟩

end SiteOrd
#print axioms SiteOrd.nm_cat
#print axioms SiteOrd.el_i
#print axioms SiteOrd.order
#print axioms SiteOrd.us_v
#print axioms SiteOrd.par_ring
#print axioms SiteOrd.par_cons
#print axioms SiteOrd.a0_lt
#print axioms SiteOrd.b0_lt
#print axioms SiteOrd.kr_l
#print axioms SiteOrd.kr_r
#print axioms SiteOrd.roots
#print axioms SiteOrd.par_two
#print axioms SiteOrd.box
