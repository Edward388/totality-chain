/-
  lang/KronNodes2 — the d + 1 nodes of Kronecker's search (TowerExists step T4, number-field route, step K6c-1).
  nodes f d takes the first d + 1 of the points 0, …, |f| + d − 1 at which f is not zero (lang/KronNodes); they are
  d + 1 in number when f is not the zero list, pairwise distinct, f is nonzero at each, and their casts to ℚ are
  pairwise distinct (the hypothesis of lang/KronUniq.factor_interp).
    len_take_of, mem_take, dist_take    take on lists: length, membership, distinctness
    mem_map_ex                          y ∈ l.map f ⇒ y = f b for some b ∈ l
    distL_cast                          distinct integers have distinct casts
    nodes, nodes_len, nodes_dist, nodes_nz, nodes_cast
  Lean 4 core plus lang/KronNodes and lang/KronCast; proofs by hand, no axioms.
-/
import lang.KronNodes
import lang.KronCast

namespace KronNodes2

open LibPoly (ev AllZ Dist)
open LibInt (intR)
open RatFieldT (isZI)
open KronZero (DistL)
open KronCast (castQ castQ_inj)

theorem len_take_of {α : Type} : ∀ (n : Nat) (l : List α), n ≤ l.length → (l.take n).length = n
  | 0, _, _ => rfl
  | n + 1, [], h => absurd h (Nat.not_succ_le_zero n)
  | n + 1, _ :: l, h => congrArg Nat.succ (len_take_of n l (Nat.le_of_succ_le_succ h))

theorem mem_take {α : Type} (y : α) : ∀ (n : Nat) (l : List α), List.Mem y (l.take n) → List.Mem y l
  | 0, _, h => nomatch h
  | _ + 1, [], h => nomatch h
  | n + 1, a :: l, h => by
    cases h with
    | head => exact List.Mem.head _
    | tail _ ht => exact List.Mem.tail _ (mem_take y n l ht)

theorem dist_take : ∀ (n : Nat) (l : List Int), Dist l → Dist (l.take n)
  | 0, _, _ => True.intro
  | _ + 1, [], _ => True.intro
  | n + 1, _ :: l, h => ⟨fun b hb => h.1 b (mem_take b n l hb), dist_take n l h.2⟩

theorem mem_map_ex {α β : Type} (f : α → β) (y : β) : ∀ l : List α, List.Mem y (l.map f) →
    Exists fun b => List.Mem b l ∧ f b = y
  | [], h => nomatch h
  | a :: l, h => by
    cases h with
    | head => exact ⟨a, List.Mem.head _, rfl⟩
    | tail _ ht =>
      match mem_map_ex f y l ht with
      | ⟨b, hb, e⟩ => exact ⟨b, List.Mem.tail _ hb, e⟩

/-- distinct integers have distinct casts to ℚ. -/
theorem distL_cast : ∀ l : List Int, Dist l → DistL (l.map castQ)
  | [], _ => True.intro
  | a :: l, h => ⟨fun y hy e =>
      match mem_map_ex castQ y l hy with
      | ⟨b, hb, eb⟩ => h.1 b hb (castQ_inj b a (eb.trans e)),
    distL_cast l h.2⟩

/-- the first d + 1 nodes of 0, …, |f| + d − 1 at which f is not zero. -/
def nodes (f : List Int) (d : Nat) : List Int := (KronNodes.nz f (f.length + d)).take (d + 1)

theorem nodes_len (f : List Int) (hf : ¬ AllZ intR f) (d : Nat) : (nodes f d).length = d + 1 :=
  len_take_of _ _ (KronNodes.many_nodes f hf d)

theorem nodes_dist (f : List Int) (d : Nat) : Dist (nodes f d) :=
  dist_take _ _ (KronNodes.nz_dist f _)

theorem nodes_nz (f : List Int) (d : Nat) : ∀ y, List.Mem y (nodes f d) → isZI (ev intR f y) = false :=
  fun y hy => KronNodes.nz_val f _ y (mem_take y _ _ hy)

theorem nodes_cast (f : List Int) (d : Nat) : DistL ((nodes f d).map castQ) :=
  distL_cast _ (nodes_dist f d)

end KronNodes2

#print axioms KronNodes2.len_take_of
#print axioms KronNodes2.mem_take
#print axioms KronNodes2.dist_take
#print axioms KronNodes2.mem_map_ex
#print axioms KronNodes2.distL_cast
#print axioms KronNodes2.nodes
#print axioms KronNodes2.nodes_len
#print axioms KronNodes2.nodes_dist
#print axioms KronNodes2.nodes_nz
#print axioms KronNodes2.nodes_cast
