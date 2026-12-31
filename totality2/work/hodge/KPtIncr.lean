/-
  hodge/KPtIncr.lean — HODGE goal HC-T1d-2c-8c2b (the point of a strictly increasing simplex): when the vertex list s
  is strictly increasing, the coordinate of kPoint V s t at the k-th vertex of s is the k-th barycentric weight
  (kp_incr). Every simplex of the product complex hodge/ProdOct.prodK is strictly increasing (prod_complex), so the
  point of a staircase simplex has the chain weights at its vertices (prod_kp) and 0 at the other vertices
  (hodge/KPtAt.kp_none).
    incr_tail, incr_head, incr_nth   facts about strictly increasing lists
    kp_incr                          the coordinate at the k-th vertex of an increasing simplex
    prod_kp                          the same for the simplices of prodK
  Lean 4 core plus hodge/KPtAt, hodge/ProdOct. Proofs by hand.
-/
import hodge.KPtAt
import hodge.ProdOct

namespace KPtIncr
open Open.HodgeF LibRat Open.RQ

theorem incr_tail (a : Nat) : ∀ l : List Nat, Incr (a :: l) → Incr l
  | [], _ => trivial
  | _ :: _, h => h.2

/-- The head of an increasing list is below every later entry. -/
theorem incr_head (a : Nat) : ∀ (l : List Nat), Incr (a :: l) → ∀ j, j < l.length → a < nthD l j 0
  | [], _, j, hj => absurd hj (Nat.not_lt_zero j)
  | _ :: _, h, 0, _ => h.1
  | b :: l, h, j + 1, hj => Nat.lt_trans h.1 (incr_head b l h.2 j (Nat.lt_of_succ_lt_succ hj))

/-- **Entries of an increasing list increase with the position.** -/
theorem incr_nth : ∀ (s : List Nat), Incr s → ∀ k i, k < i → i < s.length → nthD s k 0 < nthD s i 0
  | [], _, _, i, _, hi => absurd hi (Nat.not_lt_zero i)
  | _ :: _, _, _, 0, hki, _ => absurd hki (Nat.not_lt_zero _)
  | a :: l, h, 0, i + 1, _, hi => incr_head a l h i (Nat.lt_of_succ_lt_succ hi)
  | a :: l, h, k + 1, i + 1, hki, hi =>
    incr_nth l (incr_tail a l h) k i (Nat.lt_of_succ_lt_succ hki) (Nat.lt_of_succ_lt_succ hi)

/-- **The coordinate at the k-th vertex of an increasing simplex is the k-th barycentric weight.** -/
theorem kp_incr (V : Nat) (s : Simp) (t : List Q) (hs : Incr s) (k : Nat) (hk : k < s.length)
    (hV : nthD s k 0 < V) : nthD (kPoint V s t) (nthD s k 0) zeroQ = nthD (bary t) k zeroQ :=
  KPtAt.kp_last V s t (nthD s k 0) k hV hk rfl (fun i h1 h2 e => by
    have hl := incr_nth s hs k i h1 h2
    rw [e] at hl
    exact Nat.lt_irrefl _ hl)

/-- **The point of a simplex of the product complex has the barycentric weights at its vertices.** -/
theorem prod_kp (s : Simp) (hs : s ∈ ProdOct.prodK) (t : List Q) (k : Nat) (hk : k < s.length)
    (hV : nthD s k 0 < 36) : nthD (kPoint 36 s t) (nthD s k 0) zeroQ = nthD (bary t) k zeroQ :=
  kp_incr 36 s t (ProdOct.prod_complex.1 s hs).2 k hk hV

end KPtIncr

#print axioms KPtIncr.incr_tail
#print axioms KPtIncr.incr_head
#print axioms KPtIncr.incr_nth
#print axioms KPtIncr.kp_incr
#print axioms KPtIncr.prod_kp
