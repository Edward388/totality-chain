/-
  hodge/AlgPerm.lean — T41 goal G758a-2: permutations for the algebraicity predicate. Removing an entry that occurs
  is a permutation onto the front, and so the pair-peeling results lift to Alg:
    perm_erase   l.contains x  ⇒  l ~ x :: l.erase x
    perm_two     l.contains x, (l.erase x).contains y  ⇒  l ~ x :: y :: (l.erase x).erase y
    alg_peel     the same, with [x, y] a complementary pair and the rest in Alg  ⇒  l ∈ Alg
    alg_len4     a balanced length-4 character with entries in (0, m) that contains a complementary pair is in Alg
                 (Len4OnePair.len4_one_pair), every m ≥ 2
  Lean 4 core plus hodge/AlgPred, hodge/Len4OnePair, hodge/PairsSplit (erase_head, erase_tail, contains_tail).
-/
import hodge.AlgPred
import hodge.Len4OnePair
import hodge.MailletSplit

namespace AlgPerm
open Indecomp PairsSplit AlgPred

theorem perm_erase (x : Nat) : ∀ l : List Nat, l.contains x = true → List.Perm l (x :: l.erase x)
  | [], h => Bool.noConfusion h
  | b :: l, h => by
    cases hxb : (x == b) with
    | true =>
      have e : x = b := Nat.eq_of_beq_eq_true hxb
      rw [← e, erase_head]
    | false =>
      rw [erase_tail x b l hxb]
      have ih := perm_erase x l (contains_tail x b l hxb h)
      exact List.Perm.trans (List.Perm.cons b ih) (List.Perm.swap x b _)

theorem perm_two (x y : Nat) (l : List Nat) (hx : l.contains x = true) (hy : (l.erase x).contains y = true) :
    List.Perm l (x :: y :: (l.erase x).erase y) :=
  List.Perm.trans (perm_erase x l hx) (List.Perm.cons x (perm_erase y (l.erase x) hy))

theorem alg_peel (m : Nat) (G : List (List Nat)) (x y : Nat) (l : List Nat) (hxy : x + y = m)
    (hx : l.contains x = true) (hy : (l.erase x).contains y = true) (hr : Alg m G ((l.erase x).erase y)) :
    Alg m G l :=
  Alg.perm (List.Perm.symm (perm_two x y l hx hy)) (Alg.app (Alg.pair x y hxy) hr)

/-- **Length 4 with one complementary pair.** -/
theorem alg_len4 (m' x : Nat) (G : List (List Nat)) (c : List Nat) (hm : 1 < m' + 1) (hlen : c.length = 4)
    (hr : c.all (inR (m' + 1)) = true) (hb : bal (m' + 1) c = true) (hx0 : 0 < x) (hxm : x < m' + 1)
    (h1 : c.contains x = true) (h2 : (c.erase x).contains (m' + 1 - x) = true) : Alg (m' + 1) G c := by
  have ⟨u, v, e, huv⟩ := Len4OnePair.len4_one_pair m' x c hm hlen hr hb hx0 hxm h1 h2
  have hxy : x + (m' + 1 - x) = m' + 1 := MailletSplit.add_sub_of_le' x (m' + 1) (Nat.le_of_lt hxm)
  refine alg_peel (m' + 1) G x (m' + 1 - x) c hxy h1 h2 ?_
  rw [e]
  exact Alg.pair u v huv

end AlgPerm

#print axioms AlgPerm.perm_erase
#print axioms AlgPerm.perm_two
#print axioms AlgPerm.alg_peel
#print axioms AlgPerm.alg_len4
