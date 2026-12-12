/-
  hodge/AlgSplit2.lean — T41 goal G758a-6 (tool): one more cut of the coverage pieces of hodge/AlgSplit, by the
  second entry. For m ≥ 37 the rfl `piece m 5 1 = T.map (·.1)` enumerates too many tuples (stack and memory), so
      piece m (k+1) x = cat over y ∈ ys m x of piece2 m k x y,
      piece2 m k x y = ((nd m k y).map (fun t => x :: y :: t)).filter (Indecomp.bal m),   ys m x = {y < m | x ≤ y},
  (piece_succ) and a table given per second entry, TT2 y, checks the whole piece (piece_split):
      (∀ y < m, x ≤ y → (TT2 y).all rowOk ∧ piece2 m k x y = (TT2 y).map (·.1))
        ⇒  (gcat (ys.map TT2)).all rowOk ∧ piece m (k+1) x = (gcat (ys.map TT2)).map (·.1).
  All list lemmas by induction (core List.map_append etc. are avoided).
    gcat, cat_eq, map_app, filter_app, map_gcat, filter_gcat, map_map', map_ext_mem, all_gcat, mem_ys,
    ys, piece2, piece_succ, piece_split
  Lean 4 core plus hodge/AlgSplit, hodge/AlgChunk.
-/
import hodge.AlgSplit
import hodge.AlgChunk

namespace AlgSplit2
open AlgPred AlgPerm AlgCheck AlgLat AlgSplit

def gcat {α : Type} : List (List α) → List α
  | [] => []
  | l :: t => l ++ gcat t

theorem cat_eq : ∀ L : List (List (List Nat)), cat L = gcat L
  | [] => rfl
  | l :: t => by show l ++ cat t = l ++ gcat t; rw [cat_eq t]

theorem map_app {α β : Type} (f : α → β) : ∀ (a b : List α), (a ++ b).map f = a.map f ++ b.map f
  | [], _ => rfl
  | x :: a, b => by show f x :: (a ++ b).map f = f x :: (a.map f ++ b.map f); rw [map_app f a b]

theorem filter_app {α : Type} (p : α → Bool) : ∀ (a b : List α), (a ++ b).filter p = a.filter p ++ b.filter p
  | [], _ => rfl
  | x :: a, b => by
    cases h : p x with
    | true =>
      rw [show (x :: a) ++ b = x :: (a ++ b) from rfl, filter_t p x _ h, filter_t p x _ h, filter_app p a b]; rfl
    | false =>
      rw [show (x :: a) ++ b = x :: (a ++ b) from rfl, filter_f p x _ h, filter_f p x _ h, filter_app p a b]

theorem map_gcat {α β : Type} (f : α → β) : ∀ L : List (List α), (gcat L).map f = gcat (L.map (fun l => l.map f))
  | [] => rfl
  | l :: t => by
    show (l ++ gcat t).map f = l.map f ++ gcat (t.map (fun l => l.map f))
    rw [map_app, map_gcat f t]

theorem filter_gcat {α : Type} (p : α → Bool) : ∀ L : List (List α), (gcat L).filter p = gcat (L.map (fun l => l.filter p))
  | [] => rfl
  | l :: t => by
    show (l ++ gcat t).filter p = l.filter p ++ gcat (t.map (fun l => l.filter p))
    rw [filter_app, filter_gcat p t]

theorem map_map' {α β γ : Type} (f : β → γ) (g : α → β) : ∀ l : List α, (l.map g).map f = l.map (fun t => f (g t))
  | [] => rfl
  | x :: l => by show f (g x) :: (l.map g).map f = f (g x) :: l.map (fun t => f (g t)); rw [map_map' f g l]

theorem map_ext_mem {α β : Type} (f g : α → β) : ∀ l : List α, (∀ a, a ∈ l → f a = g a) → l.map f = l.map g
  | [], _ => rfl
  | x :: l, h => by
    show f x :: l.map f = g x :: l.map g
    rw [h x (List.Mem.head l), map_ext_mem f g l (fun a ha => h a (List.Mem.tail x ha))]

theorem all_gcat {α : Type} (p : α → Bool) : ∀ L : List (List α), (∀ l, l ∈ L → l.all p = true) → (gcat L).all p = true
  | [], _ => rfl
  | l :: t, h => AlgChunk.all_app p l (gcat t) (h l (List.Mem.head t)) (all_gcat p t (fun a ha => h a (List.Mem.tail l ha)))

def ys (m x : Nat) : List Nat := (List.range m).filter (fun y => Nat.ble x y)

def piece2 (m k x y : Nat) : List (List Nat) := ((nd m k y).map (fun t => x :: y :: t)).filter (Indecomp.bal m)

theorem mem_ys (m x y : Nat) (h : y ∈ ys m x) : y < m ∧ Nat.ble x y = true :=
  match mem_filter _ _ y h with
  | ⟨h1, h2⟩ => ⟨mem_range m y h1, h2⟩

/-- **A piece is the concatenation of its sub-pieces by second entry.** -/
theorem piece_succ (m k x : Nat) : piece m (k + 1) x = cat ((ys m x).map (fun y => piece2 m k x y)) := by
  show ((cat ((ys m x).map (fun y => (nd m k y).map (fun l => y :: l)))).map (fun t => x :: t)).filter (Indecomp.bal m)
    = cat ((ys m x).map (fun y => piece2 m k x y))
  rw [cat_eq, cat_eq, map_gcat, filter_gcat, map_map', map_map']
  apply congrArg gcat
  apply map_ext_mem
  intro y _
  show (((nd m k y).map (fun l => y :: l)).map (fun t => x :: t)).filter (Indecomp.bal m) = piece2 m k x y
  rw [map_map']
  rfl

/-- **A piece checked through its sub-pieces.** -/
theorem piece_split (m : Nat) (G : List (List Nat)) (f k x : Nat) (TT2 : Nat → List Row)
    (h : allLt (fun y => Nat.ble x y = true →
      (TT2 y).all (rowOk m G f) = true ∧ piece2 m k x y = (TT2 y).map (fun e => e.1)) m) :
    (gcat ((ys m x).map TT2)).all (rowOk m G f) = true ∧
      piece m (k + 1) x = (gcat ((ys m x).map TT2)).map (fun e => e.1) := by
  have hy : ∀ y, y ∈ ys m x → (TT2 y).all (rowOk m G f) = true ∧ piece2 m k x y = (TT2 y).map (fun e => e.1) :=
    fun y hy => match mem_ys m x y hy with
      | ⟨h1, h2⟩ => of_allLt _ m h y h1 h2
  refine ⟨all_gcat _ _ (fun l hl => ?_), ?_⟩
  · obtain ⟨y, hy', e⟩ := mem_map TT2 (ys m x) l hl
    rw [← e]
    exact (hy y hy').1
  · rw [piece_succ, cat_eq, map_gcat, map_map',
      map_ext_mem (fun y => piece2 m k x y) (fun y => (TT2 y).map (fun e => e.1)) (ys m x) (fun y hy' => (hy y hy').2)]

end AlgSplit2

#print axioms AlgSplit2.cat_eq
#print axioms AlgSplit2.map_app
#print axioms AlgSplit2.filter_app
#print axioms AlgSplit2.map_gcat
#print axioms AlgSplit2.filter_gcat
#print axioms AlgSplit2.map_map'
#print axioms AlgSplit2.map_ext_mem
#print axioms AlgSplit2.all_gcat
#print axioms AlgSplit2.mem_ys
#print axioms AlgSplit2.piece_succ
#print axioms AlgSplit2.piece_split
