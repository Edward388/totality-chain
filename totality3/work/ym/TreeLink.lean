/-
  ym/TreeLink — T45, CL1-b3 (Band0, region of BandP, step 47m-15ay): the numbering of the links of a box, the tree first.
    ext    an injection of the first a numbers into the first M is the beginning of a permutation of them
    link   if every site r + i is reached by a shift d from a site q < r + i, the links have a numbering Nb (ym/GaugeLow) in which the link i < a is that one,
           and the difference dφ there is φ_i minus the value at the parent (0 at a root)
    box    **the box of ym/BoxShift with any twists satisfies all hypotheses on the numbering and the tree in ym/GaugeTwo**
  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.SiteOrd
import ym.GaugeTwo

namespace TreeLink

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open OrthSys OpHodge SiteForm LinkBox GaugeLow HalfOb BoxShift
open NumSys (Nm' nj bas bas_e bas_n)
open PivFun (su)
open ModeSum (su_ext su_mul su_zero)
open BoxPiv (pick pick_t pick_f fin)
open RootLow (cj)

/-! ## a permutation with a given beginning -/

/-- the exchange of a and p -/
def sw (a p x : Nat) : Nat := pick p (pick a x (Nat.decEq x p)) (Nat.decEq x a)

theorem sw_a (a p : Nat) : sw a p a = p := pick_t _ _ rfl _

theorem sw_p (a p : Nat) : sw a p p = a := by
  cases Nat.decEq p a with
  | isTrue h =>
    have e : sw a p p = p := pick_t _ _ h _
    exact e.trans h
  | isFalse h =>
    have e : sw a p p = pick a p (Nat.decEq p p) := pick_f _ _ h _
    exact e.trans (pick_t _ _ rfl _)

theorem sw_o (a p x : Nat) (h : x ≠ a) (h' : x ≠ p) : sw a p x = x := by
  have e : sw a p x = pick a x (Nat.decEq x p) := pick_f _ _ h _
  exact e.trans (pick_f _ _ h' _)

theorem sw_i (a p x : Nat) : sw a p (sw a p x) = x := by
  cases Nat.decEq x a with
  | isTrue h => rw [h, sw_a, sw_p]
  | isFalse h =>
    cases Nat.decEq x p with
    | isTrue h' => rw [h', sw_p, sw_a]
    | isFalse h' => rw [sw_o a p x h h', sw_o a p x h h']

theorem sw_l (a p x M : Nat) (ha : a < M) (hp : p < M) (hx : x < M) : sw a p x < M := by
  cases Nat.decEq x a with
  | isTrue h =>
    rw [h, sw_a]
    exact hp
  | isFalse h =>
    cases Nat.decEq x p with
    | isTrue h' =>
      rw [h', sw_p]
      exact ha
    | isFalse h' =>
      rw [sw_o a p x h h']
      exact hx

/-- **a permutation which begins as prescribed** -/
theorem ext (M : Nat) (τ : Nat → Nat) : ∀ a, a ≤ M → (∀ i, i < a → τ i < M) → (∀ i j, i < a → j < a → τ i = τ j → i = j) →
    ∃ t t' : Nat → Nat, (∀ l, l < M → t l < M ∧ t' (t l) = l) ∧ (∀ k, k < M → t' k < M ∧ t (t' k) = k) ∧ ∀ i, i < a → t i = τ i
  | 0, _, _, _ => ⟨fun x => x, fun x => x, fun _ h => ⟨h, rfl⟩, fun _ h => ⟨h, rfl⟩, fun i h => absurd h (Nat.not_lt_zero i)⟩
  | a + 1, h, m, inj => by
    have la := Nat.lt_succ_self a
    obtain ⟨t, t', h1, h2, h3⟩ := ext M τ a (Nat.le_of_succ_le h) (fun i hi => m i (Nat.lt_succ_of_lt hi)) (fun i j hi hj => inj i j (Nat.lt_succ_of_lt hi) (Nat.lt_succ_of_lt hj))
    obtain ⟨p1, p2⟩ := h2 (τ a) (m a la)
    generalize t' (τ a) = p at p1 p2
    have ge : a ≤ p := by
      cases Nat.lt_or_ge p a with
      | inr l => exact l
      | inl l =>
        have e := inj p a (Nat.lt_succ_of_lt l) la ((h3 p l).symm.trans p2)
        rw [e] at l
        exact absurd l (Nat.lt_irrefl a)
    refine ⟨fun x => t (sw a p x), fun x => sw a p (t' x), fun l hl => ?_, fun k hk => ?_, fun i hi => ?_⟩
    · obtain ⟨q1, q2⟩ := h1 (sw a p l) (sw_l a p l M h p1 hl)
      exact ⟨q1, (congrArg (sw a p) q2).trans (sw_i a p l)⟩
    · obtain ⟨q1, q2⟩ := h2 k hk
      exact ⟨sw_l a p _ M h p1 q1, (congrArg t (sw_i a p _)).trans q2⟩
    · cases Nat.lt_or_ge i a with
      | inl l =>
        have e : sw a p i = i := sw_o a p i (fun e => Nat.lt_irrefl a (by rw [e] at l; exact l)) (fun e => Nat.lt_irrefl p (Nat.lt_of_lt_of_le (by rw [e] at l; exact l) ge))
        show t (sw a p i) = _
        rw [e]
        exact h3 i l
      | inr l =>
        have e : i = a := Nat.le_antisymm (Nat.le_of_lt_succ hi) l
        show t (sw a p i) = _
        rw [e, sw_a]
        exact p2

/-! ## the links -/

theorem ad_c : ∀ n a b : Nat, n + a = n + b → a = b
  | n, a, b, h => Nat.le_antisymm (Nat.le_of_not_lt (fun l => Nat.lt_irrefl _ (by
      have q := Nat.add_lt_add_left l n
      rw [h] at q
      exact q))) (Nat.le_of_not_lt (fun l => Nat.lt_irrefl _ (by
      have q := Nat.add_lt_add_left l n
      rw [h] at q
      exact q)))

theorem dm_u (N i y i' y' : Nat) (h : y < N) (h' : y' < N) (e : N * i + y = N * i' + y') : i = i' ∧ y = y' := by
  have q : ∀ i y i' y', y < N → N * i + y = N * i' + y' → ¬ i < i' := fun i y i' y' h e l => by
    have a : N * i + y < N * i + N := Nat.add_lt_add_left h _
    have b : N * (i + 1) ≤ N * i' := Nat.mul_le_mul_left N l
    have c : N * i + y < N * i' + y' := Nat.lt_of_lt_of_le a (Nat.le_trans b (Nat.le_add_right _ _))
    rw [e] at c
    exact Nat.lt_irrefl _ c
  have r : i = i' := Nat.le_antisymm (Nat.le_of_not_lt (q i' y' i y h' e.symm)) (Nat.le_of_not_lt (q i y i' y' h e))
  subst r
  exact ⟨rfl, ad_c _ _ _ e⟩

section
variable {X : Type} {s : (X → Q) → Q} (U : Nat → (X → Q) → X → Q) (n r a : Nat) (κ : Nat → X) (κ' : X → Nat) (hN : Nm' s (r + a) κ κ')
  (h : ∀ i, i < a → ∃ d q, d < n ∧ q < r + i ∧ ∀ f, U d f (κ q) = f (κ (r + i)))

include hN h in
/-- **the tree links first** -/
theorem link (M : Nat) (hM : (r + a) * n = M) (ha : a ≤ M) : ∃ (σ t1 t2 : Nat → Nat) (p : Nat → Nat → Q), Nb n (r + a) M σ t1 t2 ∧
    (∀ φ i, i < a → dd' U r κ κ' t1 t2 φ i = ratR.add (φ i) (su i (fun j => ratR.mul (p i j) (φ j)))) ∧
    ∀ i, i < a → (∀ φ : Nat → Q, su i (fun j => ratR.mul (p i j) (φ j)) = ratR.zero) ∨ ∃ q, q < i ∧ ∀ φ : Nat → Q, su i (fun j => ratR.mul (p i j) (φ j)) = ratR.neg (φ q) := by
  subst hM
  obtain ⟨g, hg⟩ := fin ((0, 0) : Nat × Nat) (fun i x => x.1 < n ∧ x.2 < r + i ∧ ∀ f, U x.1 f (κ x.2) = f (κ (r + i))) a (fun i hi => by
    obtain ⟨d, q, c⟩ := h i hi
    exact ⟨(d, q), c⟩)
  obtain ⟨g', hg'⟩ := fin ((0, 0) : Nat × Nat) (fun k x => x.1 < n ∧ x.2 < r + a ∧ k = (r + a) * x.1 + x.2) ((r + a) * n) (fun k hk => by
    obtain ⟨i, y, c⟩ := split_n (r + a) n k hk
    exact ⟨(i, y), c⟩)
  have lt : ∀ i y, i < n → y < r + a → (r + a) * i + y < (r + a) * n := fun i y hi hy =>
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left hy ((r + a) * i)) (Nat.mul_le_mul_left (r + a) hi)
  have q2 : ∀ i, i < a → (g i).2 < r + a := fun i hi => Nat.lt_trans (hg i hi).2.1 (Nat.add_lt_add_left hi r)
  obtain ⟨t, t', h1, h2, h3⟩ := ext ((r + a) * n) (fun i => (r + a) * (g i).1 + (g i).2) a ha (fun i hi => lt _ _ (hg i hi).1 (q2 i hi)) (fun i j hi hj e => by
    obtain ⟨e1, e2⟩ := dm_u (r + a) _ _ _ _ (q2 i hi) (q2 j hj) e
    have c := (hg i hi).2.2 (fun x => bas (r + i) (κ' x))
    have c' := (hg j hj).2.2 (fun x => bas (r + i) (κ' x))
    rw [← e1, ← e2] at c'
    have c2 := c.symm.trans c'
    rw [hN.2.2.1 _ (Nat.add_lt_add_left hi r), hN.2.2.1 _ (Nat.add_lt_add_left hj r), bas_e] at c2
    cases Nat.decEq (r + j) (r + i) with
    | isTrue z => exact (ad_c _ _ _ z).symm
    | isFalse z =>
      rw [bas_n _ _ z] at c2
      exact absurd c2 HaarGenS.one_ne)
  have gu : ∀ i y, i < n → y < r + a → (g' ((r + a) * i + y)).1 = i ∧ (g' ((r + a) * i + y)).2 = y := fun i y hi hy => by
    obtain ⟨_, c2, c3⟩ := hg' _ (lt i y hi hy)
    obtain ⟨u1, u2⟩ := dm_u (r + a) _ _ _ _ hy c2 c3
    exact ⟨u1.symm, u2.symm⟩
  refine ⟨t', fun l => (g' (t l)).1, fun l => (g' (t l)).2, fun i j => pick ratR.zero (ratR.neg (bas ((g i).2 - r) j)) (Nat.decLt (g i).2 r), ⟨fun i y hi hy => (h2 _ (lt i y hi hy)).1, fun l hl => ?_, fun i y hi hy => ?_⟩, ?_⟩
  · obtain ⟨c1, c2⟩ := h1 l hl
    obtain ⟨d1, d2, d3⟩ := hg' (t l) c1
    exact ⟨d1, d2, (congrArg t' d3.symm).trans c2⟩
  · rw [(h2 _ (lt i y hi hy)).2]
    exact gu i y hi hy
  · have key : ∀ i, i < a → ((g i).2 < r ∧ ∀ φ : Nat → Q, su i (fun j => ratR.mul (pick ratR.zero (ratR.neg (bas ((g i).2 - r) j)) (Nat.decLt (g i).2 r)) (φ j)) = ratR.zero) ∨
        ∃ q, (g i).2 = r + q ∧ q < i ∧ ∀ φ : Nat → Q, su i (fun j => ratR.mul (pick ratR.zero (ratR.neg (bas ((g i).2 - r) j)) (Nat.decLt (g i).2 r)) (φ j)) = ratR.neg (φ q) := fun i hi => by
      obtain ⟨_, b, _⟩ := hg i hi
      generalize (g i).2 = m at b ⊢
      cases Nat.lt_or_ge m r with
      | inl l =>
        refine Or.inl ⟨l, fun φ => ?_⟩
        rw [su_ext i _ (fun _ => ratR.zero) (fun j _ => by
          rw [pick_t _ _ l]
          generalize φ j = z
          lib_ring), su_zero]
      | inr l =>
        have e : r + (m - r) = m := LibNatSub.add_sub_of_le l
        generalize hk : m - r = k at e
        have lk : k < i := by
          rw [← e] at b
          exact Nat.lt_of_add_lt_add_left b
        refine Or.inr ⟨k, e.symm, lk, fun φ => ?_⟩
        rw [su_ext i _ (fun j => ratR.mul (ratR.neg ratR.one) (ratR.mul (bas k j) (φ j))) (fun j _ => by
          rw [pick_f _ _ (Nat.not_lt_of_ge l)]
          generalize φ j = z
          generalize bas k j = z'
          lib_ring), su_mul, RootUp.bas_su i k lk φ]
        generalize φ k = z
        lib_ring
    refine ⟨fun φ i hi => ?_, fun i hi => ?_⟩
    · obtain ⟨b1, _, b3⟩ := hg i hi
      obtain ⟨u1, u2⟩ := gu (g i).1 (g i).2 b1 (q2 i hi)
      have e : dd' U r κ κ' (fun l => (g' (t l)).1) (fun l => (g' (t l)).2) φ i = ratR.add (Pf r κ' φ (κ (r + i))) (ratR.neg (Pf r κ' φ (κ (g i).2))) := by
        unfold dd'
        dsimp only
        rw [h3 i hi, u1, u2]
        show ratR.add (U (g i).1 (Pf r κ' φ) (κ (g i).2)) (ratR.neg (Pf r κ' φ (κ (g i).2))) = _
        rw [b3]
      have f1 : Pf r κ' φ (κ (r + i)) = φ i := by
        show cj r (fun _ => ratR.zero) φ (κ' (κ (r + i))) = _
        rw [hN.2.2.1 _ (Nat.add_lt_add_left hi r)]
        exact (pick_f _ _ (Nat.not_lt_of_ge (Nat.le_add_right r i)) _).trans (congrArg φ (PivCat.sb_ad r i))
      have f2 : Pf r κ' φ (κ (g i).2) = cj r (fun _ => ratR.zero) φ (g i).2 := by
        show cj r (fun _ => ratR.zero) φ (κ' (κ (g i).2)) = _
        rw [hN.2.2.1 _ (q2 i hi)]
      rw [e, f1, f2]
      cases key i hi with
      | inl c =>
        have f3 : cj r (fun _ => ratR.zero) φ (g i).2 = ratR.zero := pick_t _ _ c.1 _
        rw [f3]
        refine congrArg (ratR.add (φ i)) (Eq.trans ?_ (c.2 φ).symm)
        lib_ring
      | inr c =>
        obtain ⟨q, c1, _, c3⟩ := c
        have f3 : cj r (fun _ => ratR.zero) φ (g i).2 = φ q := by
          rw [c1]
          exact (pick_f _ _ (Nat.not_lt_of_ge (Nat.le_add_right r q)) _).trans (congrArg φ (PivCat.sb_ad r q))
        rw [f3]
        exact congrArg (ratR.add (φ i)) (c3 φ).symm
    · cases key i hi with
      | inl c => exact Or.inl c.2
      | inr c =>
        obtain ⟨q, _, c2, c3⟩ := c
        exact Or.inr ⟨q, c2, c3⟩
end

/-- **the box** -/
theorem box (i j : Nat) (w0 w1 w2 w3 : Q × Q) : ∃ (v a b : Nat) (κ : _) (κ' : _) (σ t1 t2 : Nat → Nat) (p : Nat → Nat → Q), v + 1 = nj i (nj j (nj j (nj j 1))) ∧ a = v + v ∧ (2 + a) * 4 = a + b ∧
    Nm' (sd (sp (ps i) (sp (ps j) (sp (ps j) (ps j)))) (sp (ps i) (sp (ps j) (sp (ps j) (ps j))))) (2 + a) κ κ' ∧ Nb 4 (2 + a) (a + b) σ t1 t2 ∧
    (∀ φ k, k < a → dd' (bU i w0 j w1 w2 w3) 2 κ κ' t1 t2 φ k = ratR.add (φ k) (su k (fun l => ratR.mul (p k l) (φ l)))) ∧
    ∀ k, k < a → (∀ φ : Nat → Q, su k (fun l => ratR.mul (p k l) (φ l)) = ratR.zero) ∨ ∃ q, q < k ∧ ∀ φ : Nat → Q, su k (fun l => ratR.mul (p k l) (φ l)) = ratR.neg (φ q) := by
  obtain ⟨v, κ, κ', e, hN, h⟩ := SiteOrd.box i j w0 w1 w2 w3
  have m : (2 + (v + v)) * 4 = (v + v) + (8 + (v + v) * 3) := by lib_nat
  obtain ⟨σ, t1, t2, p, a1, a2, a3⟩ := link (bU i w0 j w1 w2 w3) 4 2 (v + v) κ κ' hN h _ m (Nat.le_add_right _ _)
  exact ⟨v, v + v, 8 + (v + v) * 3, κ, κ', σ, t1, t2, p, e, rfl, m, hN, a1, a2, a3⟩

end TreeLink
#print axioms TreeLink.sw_a
#print axioms TreeLink.sw_p
#print axioms TreeLink.sw_o
#print axioms TreeLink.sw_i
#print axioms TreeLink.sw_l
#print axioms TreeLink.ext
#print axioms TreeLink.dm_u
#print axioms TreeLink.link
#print axioms TreeLink.box
#print axioms TreeLink.ad_c
