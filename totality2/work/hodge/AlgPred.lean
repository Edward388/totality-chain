/-
  hodge/AlgPred.lean — T41 goal G758a (a4, first piece): the in-chain algebraicity predicate for characters of the
  Fermat fourfold of degree m. Alg m G is the least class of characters (lists, up to permutation) that contains
  the complementary pairs [x, m − x] (fibres of a projection, Shioda's standard elements), the members of an
  explicit generator table G (characters with an explicit algebraic cycle, given as data), and is closed under
  concatenation (the inductive structure: products of lower-dimensional characters) and permutation.
    Alg           the predicate
    alg_pairs     a concatenation of complementary pairs is in Alg
    alg_len2      a balanced character of length 2 is in Alg, every m (with Len2Pair.len2_pair)
    alg_gen_app   a generator times pairs is in Alg
  Lean 4 core plus hodge/Len2Pair.
-/
import hodge.Len2Pair

namespace AlgPred
open Indecomp

/-- the algebraicity predicate: pairs, a generator table, concatenation, permutation -/
inductive Alg (m : Nat) (G : List (List Nat)) : List Nat → Prop
  | nil : Alg m G []
  | pair (x y : Nat) (h : x + y = m) : Alg m G [x, y]
  | gen (a : List Nat) (h : a ∈ G) : Alg m G a
  | app {a b : List Nat} : Alg m G a → Alg m G b → Alg m G (a ++ b)
  | perm {a b : List Nat} : List.Perm a b → Alg m G a → Alg m G b

/-- the pair list [x₁, y₁, x₂, y₂, …] of a list of complementary pairs -/
def flat : List (Nat × Nat) → List Nat
  | [] => []
  | p :: ps => [p.1, p.2] ++ flat ps

def allPair (m : Nat) : List (Nat × Nat) → Prop
  | [] => True
  | p :: ps => p.1 + p.2 = m ∧ allPair m ps

theorem alg_pairs (m : Nat) (G : List (List Nat)) : ∀ ps, allPair m ps → Alg m G (flat ps)
  | [], _ => Alg.nil
  | p :: ps, h => Alg.app (Alg.pair p.1 p.2 h.1) (alg_pairs m G ps h.2)

/-- **Length 2.** -/
theorem alg_len2 (m a b : Nat) (G : List (List Nat)) (hm : 1 < m) (ha : a < m) (hb : b < m)
    (hbal : bal m [a, b] = true) : Alg m G [a, b] :=
  Alg.pair a b (Len2Pair.len2_pair m a b hm ha hb hbal)

theorem alg_gen_app (m : Nat) (G : List (List Nat)) (g : List Nat) (hg : g ∈ G) (ps : List (Nat × Nat))
    (h : allPair m ps) : Alg m G (g ++ flat ps) :=
  Alg.app (Alg.gen g hg) (alg_pairs m G ps h)

end AlgPred

#print axioms AlgPred.alg_pairs
#print axioms AlgPred.alg_len2
#print axioms AlgPred.alg_gen_app
