/-
  hodge/GridIdx.lean — HODGE goal HC-T3c-3g2c (the grid is finite): the explicit list tuples d K of all index lists
  of length d with entries <= K + 1 contains every such list (mem_tuples). Together with hodge/GridVec (every point of
  the simplex is s-close to a grid point gridPt s js) and hodge/FinN (one index for finitely many eventual statements)
  this reduces a uniform statement on the simplex to finitely many points.
    rng, mem_rng              0, ..., m - 1
    lb, mem_lb                concatenation of a family of lists
    mem_map'                  membership in a map
    tuples, mem_tuples        the statement
  Lean 4 core. Proofs by hand.
-/

namespace GridIdx

/-- m - 1, ..., 0. -/
def rng : Nat → List Nat
  | 0 => []
  | m + 1 => m :: rng m

theorem mem_rng : ∀ (m j : Nat), j < m → j ∈ rng m
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | m + 1, j, h =>
    match Nat.lt_or_ge j m with
    | Or.inl hl => List.Mem.tail _ (mem_rng m j hl)
    | Or.inr hg => by
      have e : j = m := Nat.le_antisymm (Nat.le_of_lt_succ h) hg
      rw [e]
      exact List.Mem.head _

/-- The concatenation of f x over x in l. -/
def lb {α β : Type} (l : List α) (f : α → List β) : List β :=
  match l with
  | [] => []
  | x :: xs => f x ++ lb xs f

theorem mem_app_l {β : Type} (y : β) : ∀ (a b : List β), y ∈ a → y ∈ a ++ b
  | [], _, h => nomatch h
  | z :: zs, b, h => by
    cases h with
    | head => exact List.Mem.head _
    | tail _ h' => exact List.Mem.tail _ (mem_app_l y zs b h')

theorem mem_app_r {β : Type} (y : β) : ∀ (a b : List β), y ∈ b → y ∈ a ++ b
  | [], _, h => h
  | _ :: zs, b, h => List.Mem.tail _ (mem_app_r y zs b h)

theorem mem_lb {α β : Type} (f : α → List β) (x : α) (y : β) (hy : y ∈ f x) : ∀ l : List α, x ∈ l → y ∈ lb l f
  | [], h => nomatch h
  | z :: zs, h => by
    cases h with
    | head => exact mem_app_l y (f x) (lb zs f) hy
    | tail _ h' => exact mem_app_r y (f z) (lb zs f) (mem_lb f x y hy zs h')

theorem mem_map' {α β : Type} (f : α → β) (y : α) : ∀ l : List α, y ∈ l → f y ∈ l.map f
  | [], h => nomatch h
  | _ :: zs, h => by
    cases h with
    | head => exact List.Mem.head _
    | tail _ h' => exact List.Mem.tail _ (mem_map' f y zs h')

/-- All index lists of length d with entries <= K + 1. -/
def tuples (K : Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | d + 1 => lb (rng (K + 2)) (fun j => (tuples K d).map (fun js => j :: js))

/-- **Every index list of length d with entries <= K + 1 is in tuples K d.** -/
theorem mem_tuples (K : Nat) : ∀ (d : Nat) (js : List Nat), js.length = d → (∀ j, j ∈ js → j ≤ K + 1) →
    js ∈ tuples K d
  | 0, [], _, _ => List.Mem.head _
  | d + 1, j :: js, hl, hb =>
    mem_lb (fun j => (tuples K d).map (fun js => j :: js)) j (j :: js)
      (mem_map' (fun js => j :: js) js (tuples K d)
        (mem_tuples K d js (Nat.succ.inj hl) (fun i hi => hb i (List.Mem.tail _ hi))))
      (rng (K + 2)) (mem_rng (K + 2) j (Nat.lt_succ_of_le (hb j (List.Mem.head _))))
  | 0, _ :: _, hl, _ => nomatch hl
  | _ + 1, [], hl, _ => nomatch hl

end GridIdx

#print axioms GridIdx.rng
#print axioms GridIdx.mem_rng
#print axioms GridIdx.lb
#print axioms GridIdx.mem_app_l
#print axioms GridIdx.mem_app_r
#print axioms GridIdx.mem_lb
#print axioms GridIdx.mem_map'
#print axioms GridIdx.tuples
#print axioms GridIdx.mem_tuples
