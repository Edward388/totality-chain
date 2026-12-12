/-
  hodge/IndecPerm.lean — T41 cycle 313 (goal G51): balance and irreducibility depend only on the multiset of
  entries (List.Perm), every m, axiom-free.

  Lean 4 core plus hodge/APPairIrrGen (splitsG, splits_eq), hodge/Indecomp (bal, indec, tsum), lib/Semi.
    perm_len, perm_nil      own versions (core's Perm.length_eq / isEmpty_eq use propext)
    tsum_perm', bal_perm    T_t and bal are Perm-invariant
    mem_flatMap'            hand membership in flatMap
    splits_perm             every splitting of c' is a Perm-image of a splitting of c (c ~ c')
    indec_perm              c ~ c' ⇒ (indec m c = true → indec m c' = true)
-/
import hodge.APPairIrrGen

namespace IndecPerm
open Indecomp APPairIrrGen

theorem perm_len {α : Type} {a b : List α} (h : a.Perm b) : a.length = b.length := by
  induction h with
  | nil => rfl
  | cons x _ ih => show _ + 1 = _ + 1; rw [ih]
  | swap x y l => rfl
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem perm_isEmpty {α : Type} {a b : List α} (h : a.Perm b) : a.isEmpty = b.isEmpty := by
  induction h with
  | nil => rfl
  | cons x _ _ => rfl
  | swap x y l => rfl
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem tsum_perm' (m t : Nat) {a b : List Nat} (h : a.Perm b) : tsum m t a = tsum m t b := by
  induction h with
  | nil => rfl
  | cons x _ ih => show (t * x) % m + tsum m t _ = (t * x) % m + tsum m t _; rw [ih]
  | swap x y l => show (t * y) % m + ((t * x) % m + tsum m t l) = (t * x) % m + ((t * y) % m + tsum m t l); lib_nat
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem all_congr' {α : Type} (f g : α → Bool) (h : ∀ x, f x = g x) : ∀ l : List α, l.all f = l.all g
  | [] => rfl
  | x :: l => by show (f x && l.all f) = (g x && l.all g); rw [h x, all_congr' f g h l]

theorem bal_perm (m : Nat) {a b : List Nat} (h : a.Perm b) : bal m a = bal m b := by
  unfold bal
  rw [perm_len h]
  exact all_congr' _ _ (fun t => by rw [tsum_perm' m t h]) _

theorem mem_append_l {α : Type} {x : α} : ∀ {l1 : List α} (l2 : List α), x ∈ l1 → x ∈ l1 ++ l2
  | _ :: _, _, List.Mem.head _ => List.Mem.head _
  | _ :: _, l2, List.Mem.tail _ m => List.Mem.tail _ (mem_append_l l2 m)

theorem mem_append_r {α : Type} {x : α} : ∀ (l1 : List α) {l2 : List α}, x ∈ l2 → x ∈ l1 ++ l2
  | [], _, m => m
  | _ :: l1, _, m => List.Mem.tail _ (mem_append_r l1 m)

theorem mem_append_or {α : Type} {x : α} : ∀ (l1 l2 : List α), x ∈ l1 ++ l2 → x ∈ l1 ∨ x ∈ l2
  | [], _, m => Or.inr m
  | _ :: _, _, List.Mem.head _ => Or.inl (List.Mem.head _)
  | _ :: l1, l2, List.Mem.tail _ m => (mem_append_or l1 l2 m).elim (fun h => Or.inl (List.Mem.tail _ h)) Or.inr

theorem mem_flatMap_of {α β : Type} (f : α → List β) {y : β} {x : α} : ∀ {l : List α}, x ∈ l → y ∈ f x → y ∈ l.flatMap f
  | _ :: _, List.Mem.head _, hy => by
    show y ∈ f x ++ List.flatMap f _
    exact mem_append_l _ hy
  | z :: l, List.Mem.tail _ m, hy => by
    show y ∈ f z ++ List.flatMap f l
    exact mem_append_r _ (mem_flatMap_of f m hy)

theorem of_mem_flatMap {α β : Type} (f : α → List β) {y : β} : ∀ (l : List α), y ∈ l.flatMap f → ∃ x, x ∈ l ∧ y ∈ f x
  | [], m => by cases m
  | z :: l, m => by
    have m' : y ∈ f z ++ List.flatMap f l := m
    cases mem_append_or _ _ m' with
    | inl h => exact ⟨z, List.Mem.head _, h⟩
    | inr h =>
      have ⟨x, hx, hy⟩ := of_mem_flatMap f l h
      exact ⟨x, List.Mem.tail _ hx, hy⟩

/-- the two ways to place an entry into a splitting -/
def place {α : Type} (x : α) (p : List α × List α) : List (List α × List α) := [(x :: p.1, p.2), (p.1, x :: p.2)]

theorem splitsG_cons {α : Type} (x : α) (l : List α) : splitsG (x :: l) = (splitsG l).flatMap (place x) := rfl

def PP {α : Type} (p q : List α × List α) : Prop := p.1.Perm q.1 ∧ p.2.Perm q.2

/-- **Every splitting of c' is a Perm-image of one of c.** -/
theorem splits_perm {α : Type} {c c' : List α} (h : c.Perm c') :
    ∀ p', p' ∈ splitsG c' → ∃ p, p ∈ splitsG c ∧ PP p p' := by
  induction h with
  | nil => intro p' hp; exact ⟨p', hp, List.Perm.refl _, List.Perm.refl _⟩
  | cons x _ ih =>
    intro p' hp
    rw [splitsG_cons] at hp
    have ⟨q', hq', hp'⟩ := of_mem_flatMap _ _ hp
    have ⟨q, hq, h1, h2⟩ := ih q' hq'
    cases hp' with
    | head => exact ⟨(x :: q.1, q.2), mem_flatMap_of _ hq (List.Mem.head _), h1.cons x, h2⟩
    | tail _ hp'' =>
      cases hp'' with
      | head => exact ⟨(q.1, x :: q.2), mem_flatMap_of _ hq (List.Mem.tail _ (List.Mem.head _)), h1, h2.cons x⟩
      | tail _ h3 => cases h3
  | swap x y l =>
    intro p' hp
    rw [splitsG_cons, splitsG_cons] at hp
    have ⟨q1, hq1, hp1⟩ := of_mem_flatMap _ _ hp
    have ⟨q, hq, hq1'⟩ := of_mem_flatMap _ _ hq1
    -- q1 is q with y placed, p' is q1 with x placed; build the same with x first then y
    have mem2 : ∀ r, r ∈ place y q → ∀ s, s ∈ place x r →
        ∃ p, p ∈ ((splitsG l).flatMap (place x)).flatMap (place y) ∧ PP p s := by
      intro r hr s hs
      cases hr with
      | head =>
        cases hs with
        | head => exact ⟨(y :: x :: q.1, q.2), mem_flatMap_of _ (mem_flatMap_of _ hq (List.Mem.head _)) (List.Mem.head _),
            List.Perm.swap x y q.1, List.Perm.refl _⟩
        | tail _ hs' => cases hs' with
          | head => exact ⟨(y :: q.1, x :: q.2),
              mem_flatMap_of _ (mem_flatMap_of _ hq (List.Mem.tail _ (List.Mem.head _))) (List.Mem.head _),
              List.Perm.refl _, List.Perm.refl _⟩
          | tail _ h3 => cases h3
      | tail _ hr' => cases hr' with
        | head =>
          cases hs with
          | head => exact ⟨(x :: q.1, y :: q.2),
              mem_flatMap_of _ (mem_flatMap_of _ hq (List.Mem.head _)) (List.Mem.tail _ (List.Mem.head _)),
              List.Perm.refl _, List.Perm.refl _⟩
          | tail _ hs' => cases hs' with
            | head => exact ⟨(q.1, y :: x :: q.2),
                mem_flatMap_of _ (mem_flatMap_of _ hq (List.Mem.tail _ (List.Mem.head _))) (List.Mem.tail _ (List.Mem.head _)),
                List.Perm.refl _, List.Perm.swap x y q.2⟩
            | tail _ h3 => cases h3
        | tail _ h3 => cases h3
    have ⟨p, hp0, hpp⟩ := mem2 q1 hq1' p' hp1
    exact ⟨p, by rw [splitsG_cons, splitsG_cons]; exact hp0, hpp⟩
  | trans _ _ ih1 ih2 =>
    intro p'' hp''
    have ⟨p', hp', h1, h2⟩ := ih2 p'' hp''
    have ⟨p, hp, h3, h4⟩ := ih1 p' hp'
    exact ⟨p, hp, h3.trans h1, h4.trans h2⟩

theorem all_of_mem {α : Type} (f : α → Bool) : ∀ (l : List α), (∀ x, x ∈ l → f x = true) → l.all f = true
  | [], _ => rfl
  | x :: l, h => by
    show (f x && l.all f) = true
    rw [h x (List.Mem.head _), all_of_mem f l (fun y hy => h y (List.Mem.tail _ hy))]; rfl

theorem mem_of_all {α : Type} (f : α → Bool) {x : α} : ∀ {l : List α}, l.all f = true → x ∈ l → f x = true
  | _ :: _, h, List.Mem.head _ => by
    have h' : (f x && _) = true := h
    cases e : f x with
    | true => rfl
    | false => rw [e] at h'; exact Bool.noConfusion h'
  | y :: l, h, List.Mem.tail _ m => by
    have h' : (f y && l.all f) = true := h
    cases e : l.all f with
    | true => exact mem_of_all f e m
    | false => rw [e] at h'; cases e2 : f y <;> rw [e2] at h' <;> exact Bool.noConfusion h'

/-- **Irreducibility is invariant under reordering.** -/
theorem indec_perm (m : Nat) {c c' : List Nat} (h : c.Perm c') (hc : indec m c = true) : indec m c' = true := by
  unfold indec at *
  rw [splits_eq] at *
  apply all_of_mem
  intro p' hp'
  have ⟨p, hp, h1, h2⟩ := splits_perm h p' hp'
  have := mem_of_all _ hc hp
  rw [← perm_isEmpty h1, ← perm_isEmpty h2, ← bal_perm m h1, ← bal_perm m h2]
  exact this

end IndecPerm

#print axioms IndecPerm.bal_perm
#print axioms IndecPerm.splits_perm
#print axioms IndecPerm.indec_perm
