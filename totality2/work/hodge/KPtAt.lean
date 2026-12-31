/-
  hodge/KPtAt.lean — HODGE goal HC-T1d-2c-8c2a (the coordinates of a point of |K|): the v-th coordinate of
  kPoint V s t is the barycentric weight at the last position of v in s, and 0 when v does not occur in s. Used to
  compute the coordinates of a point of a staircase simplex of the product complex (its vertices are distinct, so
  the last position is the only one) for the injective clause of the P1 x P1 triangulation.
    foldl_snoc       foldl over l ++ [x]
    fold_none        the folded coordinate is the start value when v does not occur
    fold_last        the folded coordinate is the weight at the last position of v
    kp_at, kp_len    the v-th coordinate of kPoint is that fold; kPoint has V coordinates
    kp_none, kp_last the two cases for kPoint
  Lean 4 core plus hodge/P1OctBump. Proofs by hand.
-/
import hodge.P1OctBump

namespace KPtAt
open Open.HodgeF LibRat Open.RQ

/-- foldl over a list with one more entry at the end. -/
theorem foldl_snoc {α β : Type} (f : α → β → α) : ∀ (l : List β) (x : β) (a : α),
    (l ++ [x]).foldl f a = f (l.foldl f a) x
  | [], _, _ => rfl
  | y :: l, x, a => foldl_snoc f l x (f a y)

/-- **No occurrence of v: the fold keeps its start value.** -/
theorem fold_none (s : Simp) (b : List Q) (v : Nat) (a : Q) : ∀ n : Nat, (∀ i, i < n → nthD s i 0 ≠ v) →
    (List.range n).foldl (fun a i => if nthD s i 0 = v then nthD b i zeroQ else a) a = a
  | 0, _ => rfl
  | n + 1, h => by
    rw [P1OctBump.range_succ, foldl_snoc, fold_none s b v a n (fun i hi => h i (Nat.lt_succ_of_lt hi))]
    exact ite_eq_right (h n (Nat.lt_succ_self n))

/-- **The last occurrence k of v: the fold is the weight at k.** -/
theorem fold_last (s : Simp) (b : List Q) (v : Nat) (a : Q) (k : Nat) : ∀ n : Nat, k < n → nthD s k 0 = v →
    (∀ i, k < i → i < n → nthD s i 0 ≠ v) →
    (List.range n).foldl (fun a i => if nthD s i 0 = v then nthD b i zeroQ else a) a = nthD b k zeroQ
  | 0, hk, _, _ => absurd hk (Nat.not_lt_zero _)
  | n + 1, hk, hv, hn => by
    rw [P1OctBump.range_succ, foldl_snoc]
    cases Nat.lt_or_ge k n with
    | inl hl =>
      rw [fold_last s b v a k n hl hv (fun i h1 h2 => hn i h1 (Nat.lt_succ_of_lt h2))]
      exact ite_eq_right (hn n hl (Nat.lt_succ_self n))
    | inr hge =>
      have e : k = n := Nat.le_antisymm (Nat.le_of_lt_succ hk) hge
      subst e
      exact ite_eq_left hv

/-- The v-th coordinate of kPoint is the fold. -/
theorem kp_at (V : Nat) (s : Simp) (t : List Q) (v : Nat) (hv : v < V) :
    nthD (kPoint V s t) v zeroQ =
      (List.range s.length).foldl (fun a i => if nthD s i 0 = v then nthD (bary t) i zeroQ else a) zeroQ :=
  P1OctBump.nthD_range _ zeroQ V v hv

/-- kPoint has V coordinates. -/
theorem kp_len (V : Nat) (s : Simp) (t : List Q) : (kPoint V s t).length = V := by
  show ((List.range V).map _).length = V
  rw [P1OctBump.len_map', P1OctBump.len_range]

/-- **A vertex outside s has coordinate 0.** -/
theorem kp_none (V : Nat) (s : Simp) (t : List Q) (v : Nat) (hv : v < V)
    (h : ∀ i, i < s.length → nthD s i 0 ≠ v) : nthD (kPoint V s t) v zeroQ = zeroQ := by
  rw [kp_at V s t v hv]
  exact fold_none s (bary t) v zeroQ s.length h

/-- **A vertex at position k of s (and not later) has the barycentric weight at k.** -/
theorem kp_last (V : Nat) (s : Simp) (t : List Q) (v k : Nat) (hv : v < V) (hk : k < s.length)
    (hsv : nthD s k 0 = v) (hn : ∀ i, k < i → i < s.length → nthD s i 0 ≠ v) :
    nthD (kPoint V s t) v zeroQ = nthD (bary t) k zeroQ := by
  rw [kp_at V s t v hv]
  exact fold_last s (bary t) v zeroQ k s.length hk hsv hn

end KPtAt

#print axioms KPtAt.foldl_snoc
#print axioms KPtAt.fold_none
#print axioms KPtAt.fold_last
#print axioms KPtAt.kp_at
#print axioms KPtAt.kp_len
#print axioms KPtAt.kp_none
#print axioms KPtAt.kp_last
