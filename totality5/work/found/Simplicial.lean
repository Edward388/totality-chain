/-
  T134. found/Simplicial — simplicial sets as a point: the simplex category
  Δ is a value of the category parameter, simplicial sets are setoid
  presheaves on Δ (T61's Psh), representables Δ[n] = yo Δ n.
  * Δ: objects n ↦ [n] = {0,…,n}; maps = monotone, bounded functions,
    compared pointwise on [n].
  * The nerve of a preorder: n-simplices = chains c₀ ≤ … ≤ cₙ.
  * Inner horn Λ²₁ fills in every nerve (composition = transitivity): the
    quasi-category condition in dimension 2.  Kan complexes and higher horns
    are the known continuation (cited).

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.Cat

namespace Found

namespace Simp

structure DHom (n m : Nat) where
  f : Nat → Nat
  mono : ∀ i, i < n → f i ≤ f (i + 1)
  bound : ∀ i, i ≤ n → f i ≤ m

def Delta : ECat.{0, 0} where
  Ob := Nat
  Hom := DHom
  heq {n _} g h := ∀ i, i ≤ n → g.f i = h.f i
  hrefl _ _ _ := rfl
  hsymm h i hi := (h i hi).symm
  htrans h k i hi := (h i hi).trans (k i hi)
  id n := ⟨fun i => i, fun _ _ => Nat.le_succ _, fun _ h => h⟩
  comp g h := ⟨fun i => h.f (g.f i),
    fun i hi => mono_of_succ h (g.mono i hi) (g.bound (i + 1) hi),
    fun i hi => h.bound _ (g.bound i hi)⟩
  comp_resp {_ _ _ g g' h h'} e e' i hi := by
    show h.f (g.f i) = h'.f (g'.f i)
    rw [e i hi]
    exact e' _ (g'.bound i hi)
  id_comp _ _ _ := rfl
  comp_id _ _ _ := rfl
  assoc _ _ _ _ _ := rfl
where
  mono_of_succ {n m : Nat} (h : DHom n m) {a b : Nat} (hab : a ≤ b) (hb : b ≤ n) : h.f a ≤ h.f b := by
    induction hab with
    | refl => exact Nat.le_refl _
    | step hle ih =>
      exact Nat.le_trans (ih (Nat.le_trans (Nat.le_succ _) hb)) (h.mono _ (Nat.lt_of_succ_le hb))

/-! ## the nerve of a preorder -/

structure Preorder' where
  P : Type
  le : P → P → Prop
  refl : ∀ a, le a a
  trans : ∀ {a b c}, le a b → le b c → le a c

structure Chain (Q : Preorder') (n : Nat) where
  c : Nat → Q.P
  mono : ∀ i, i < n → Q.le (c i) (c (i + 1))

theorem chain_le {Q : Preorder'} {n : Nat} (x : Chain Q n) {a b : Nat} (hab : a ≤ b) (hb : b ≤ n) :
    Q.le (x.c a) (x.c b) := by
  induction hab with
  | refl => exact Q.refl _
  | step hle ih => exact Q.trans (ih (Nat.le_trans (Nat.le_succ _) hb)) (x.mono _ (Nat.lt_of_succ_le hb))

def nerve (Q : Preorder') : Psh.{0, 0, 0} Delta where
  obj := fun (n : Nat) => ⟨Chain Q n, fun x y => ∀ i : Nat, i ≤ n → x.c i = y.c i, fun _ _ _ => rfl,
    fun h i hi => (h i hi).symm, fun h k i hi => (h i hi).trans (k i hi)⟩
  map {n m} g x := ⟨fun i => x.c (g.f i), fun i hi =>
    chain_le x (g.mono i hi) (g.bound (i + 1) hi)⟩
  map_eqv g := fun {_ _} h i hi => h _ (g.bound i hi)
  map_resp {n m g g'} x e i hi := by
    show x.c (g.f i) = x.c (g'.f i)
    rw [e i hi]
  map_id _ _ _ _ := rfl
  map_comp _ _ _ _ _ := rfl

/-! ## inner horn Λ²₁ -/

theorem lt_two {i : Nat} (h : i < 2) : i = 0 ∨ i = 1 := by
  cases i with
  | zero => exact Or.inl rfl
  | succ k => cases k with
    | zero => exact Or.inr rfl
    | succ k => exact absurd (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ h)) (Nat.not_lt_zero k)

/-- given 1-simplices a = (a₀ ≤ a₁), b = (b₀ ≤ b₁) with a₁ = b₀, a 2-simplex filling the horn -/
def fill {Q : Preorder'} (a b : Chain Q 1) (e : a.c 1 = b.c 0) : Chain Q 2 :=
  ⟨fun i => match i with
    | 0 => a.c 0
    | 1 => a.c 1
    | _ + 2 => b.c 1,
   fun i hi => (lt_two hi).elim (fun h0 => by
      cases h0
      exact a.mono 0 (Nat.lt_succ_self 0))
    (fun h1 => by
      cases h1
      show Q.le (a.c 1) (b.c 1)
      rw [e]
      exact b.mono 0 (Nat.lt_succ_self 0))⟩

theorem fill_d2 {Q : Preorder'} (a b : Chain Q 1) (e : a.c 1 = b.c 0) :
    (fill a b e).c 0 = a.c 0 ∧ (fill a b e).c 1 = a.c 1 := ⟨rfl, rfl⟩

theorem fill_d0 {Q : Preorder'} (a b : Chain Q 1) (e : a.c 1 = b.c 0) :
    (fill a b e).c 1 = b.c 0 ∧ (fill a b e).c 2 = b.c 1 := ⟨e, rfl⟩

end Simp

end Found

#print axioms Found.Simp.Delta
#print axioms Found.Simp.chain_le
#print axioms Found.Simp.nerve
#print axioms Found.Simp.fill
#print axioms Found.Simp.fill_d2
#print axioms Found.Simp.fill_d0
#print axioms Found.Simp.lt_two
