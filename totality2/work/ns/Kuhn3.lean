/-
  ns/Kuhn3.lean — T37 goal NS-CN1c-1 (third piece): the facet-neighbour involution of the Kuhn triangulation of the
  grid cube {0, …, M}ⁿ. A configuration (b, ps, i) is the simplex with base b (a list of n naturals, each < M),
  direction list ps (a permutation of 0, …, n − 1) and the facet opposite its vertex i (0 ≤ i ≤ n). The neighbour
  across that facet is
    i = 0:        (b + e_{p₀}, p₁ … p_{n−1} p₀, n)    if b_{p₀} + 1 < M     (Kuhn2.verts_rot)
    i = n:        (b − e_{q}, q p₀ … p_{n−2}, 0)       if b_q ≥ 1, q = p_{n−1}  (the inverse rotation)
    0 < i < n:    (b, ps with p_{i−1}, p_i swapped, i)                         (Kuhn1.verts_swap)
  and the configuration itself when the neighbour would leave the cube (a boundary facet).
    incAt, decAt, atN, swapAt, initL, lastL   list operations (all by structural recursion, Bool tests only)
    nb                                       the neighbour map
    nb_nb                                    nb is an involution on configurations whose base lies in the cube
  Lean 4 core only. Proofs by hand.
-/

namespace Kuhn3

/-- Entry k of a list (0 outside). -/
def atN : List Nat → Nat → Nat
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, k + 1 => atN xs k

/-- Add 1 at entry k. -/
def incAt : List Nat → Nat → List Nat
  | [], _ => []
  | x :: xs, 0 => (x + 1) :: xs
  | x :: xs, k + 1 => x :: incAt xs k

/-- Subtract 1 at entry k (truncated). -/
def decAt : List Nat → Nat → List Nat
  | [], _ => []
  | x :: xs, 0 => (x - 1) :: xs
  | x :: xs, k + 1 => x :: decAt xs k

/-- Swap entries k and k + 1. -/
def swapAt : List Nat → Nat → List Nat
  | [], _ => []
  | [x], _ => [x]
  | x :: y :: r, 0 => y :: x :: r
  | x :: y :: r, k + 1 => x :: swapAt (y :: r) k

/-- All entries but the last. -/
def initL : List Nat → List Nat
  | [] => []
  | [_] => []
  | x :: y :: r => x :: initL (y :: r)

/-- The last entry (0 for the empty list). -/
def lastL : List Nat → Nat
  | [] => 0
  | [x] => x
  | _ :: y :: r => lastL (y :: r)

theorem at_inc : ∀ (b : List Nat) (p : Nat), Nat.blt p b.length = true → atN (incAt b p) p = atN b p + 1
  | [], _, h => Bool.noConfusion h
  | _ :: _, 0, _ => rfl
  | _ :: xs, k + 1, h => at_inc xs k h

theorem dec_inc : ∀ (b : List Nat) (p : Nat), decAt (incAt b p) p = b
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | x :: xs, k + 1 => by
    show x :: decAt (incAt xs k) k = x :: xs
    rw [dec_inc xs k]

theorem at_dec : ∀ (b : List Nat) (q x : Nat), atN b q = x + 1 → atN (decAt b q) q = x
  | [], _, _, h => Nat.noConfusion h
  | y :: _, 0, x, h => by
    have hy : y = x + 1 := h
    show y - 1 = x
    rw [hy]
    rfl
  | _ :: xs, k + 1, x, h => at_dec xs k x h

theorem inc_dec : ∀ (b : List Nat) (q x : Nat), atN b q = x + 1 → incAt (decAt b q) q = b
  | [], _, _, h => Nat.noConfusion h
  | y :: ys, 0, x, h => by
    have hy : y = x + 1 := h
    show (y - 1 + 1) :: ys = y :: ys
    rw [hy]
    rfl
  | y :: ys, k + 1, x, h => by
    show y :: incAt (decAt ys k) k = y :: ys
    rw [inc_dec ys k x h]

theorem len_swap : ∀ (l : List Nat) (k : Nat), (swapAt l k).length = l.length
  | [], _ => rfl
  | [_], _ => rfl
  | _ :: _ :: _, 0 => rfl
  | x :: y :: r, k + 1 => by
    show (swapAt (y :: r) k).length + 1 = (y :: r).length + 1
    rw [len_swap (y :: r) k]

theorem swap_cons (x : Nat) (k : Nat) : ∀ m : List Nat, m ≠ [] → swapAt (x :: m) (k + 1) = x :: swapAt m k
  | [], h => (h rfl).elim
  | _ :: _, _ => rfl

theorem swap_swap : ∀ (l : List Nat) (k : Nat), swapAt (swapAt l k) k = l
  | [], _ => rfl
  | [_], _ => rfl
  | _ :: _ :: _, 0 => rfl
  | x :: y :: r, k + 1 => by
    show swapAt (x :: swapAt (y :: r) k) (k + 1) = x :: y :: r
    have hl : (swapAt (y :: r) k).length = r.length + 1 := len_swap (y :: r) k
    have hne : swapAt (y :: r) k ≠ [] := fun h => by
      rw [h] at hl
      exact Nat.noConfusion hl
    rw [swap_cons x k _ hne, swap_swap (y :: r) k]

theorem init_snoc (p : Nat) : ∀ r : List Nat, initL (r ++ [p]) = r
  | [] => rfl
  | [x] => rfl
  | x :: y :: r => by
    show x :: initL ((y :: r) ++ [p]) = x :: y :: r
    rw [init_snoc p (y :: r)]

theorem last_snoc (p : Nat) : ∀ r : List Nat, lastL (r ++ [p]) = p
  | [] => rfl
  | [_] => rfl
  | _ :: y :: r => last_snoc p (y :: r)

theorem len_snoc (p : Nat) : ∀ r : List Nat, (r ++ [p]).length = r.length + 1
  | [] => rfl
  | _ :: r => by
    show (r ++ [p]).length + 1 = r.length + 1 + 1
    rw [len_snoc p r]

theorem snoc_init : ∀ (l : List Nat), 0 < l.length → initL l ++ [lastL l] = l
  | [], h => absurd h (Nat.not_succ_le_zero 0)
  | [_], _ => rfl
  | x :: y :: r, _ => by
    show x :: (initL (y :: r) ++ [lastL (y :: r)]) = x :: y :: r
    rw [snoc_init (y :: r) (Nat.succ_pos r.length)]

theorem len_init : ∀ (l : List Nat), 0 < l.length → (initL l).length + 1 = l.length
  | [], h => absurd h (Nat.not_succ_le_zero 0)
  | [_], _ => rfl
  | x :: y :: r, _ => by
    show (initL (y :: r)).length + 1 + 1 = (y :: r).length + 1
    rw [len_init (y :: r) (Nat.succ_pos r.length)]

theorem beq_self : ∀ n : Nat, Nat.beq n n = true
  | 0 => rfl
  | n + 1 => beq_self n

theorem eq_of_beq : ∀ m n : Nat, Nat.beq m n = true → m = n
  | 0, 0, _ => rfl
  | 0, _ + 1, h => Bool.noConfusion h
  | _ + 1, 0, h => Bool.noConfusion h
  | m + 1, n + 1, h => congrArg Nat.succ (eq_of_beq m n h)

/-- The neighbour of the configuration (b, ps, i) across the facet opposite vertex i, inside the cube {0, …, M}ⁿ. -/
def nb (M : Nat) : List Nat × List Nat × Nat → List Nat × List Nat × Nat
  | (b, ps, i) =>
    match i with
    | 0 =>
      match ps with
      | [] => (b, [], 0)
      | p :: r =>
        match Nat.blt (atN b p + 1) M with
        | true => (incAt b p, r ++ [p], r.length + 1)
        | false => (b, p :: r, 0)
    | j + 1 =>
      match Nat.beq (j + 1) ps.length with
      | true =>
        match atN b (lastL ps) with
        | 0 => (b, ps, j + 1)
        | _ + 1 => (decAt b (lastL ps), lastL ps :: initL ps, 0)
      | false => (b, swapAt ps j, j + 1)

/-- The first direction is a coordinate of the base. -/
def HeadIn (b ps : List Nat) : Prop :=
  match ps with
  | [] => True
  | p :: _ => Nat.blt p b.length = true

/-- **The neighbour map is an involution** on configurations whose base lies in the cube (every entry < M). -/
theorem nb_nb (M : Nat) (b ps : List Nat) (i : Nat) (hM : ∀ q, Nat.blt (atN b q) M = true) (hh : HeadIn b ps) :
    nb M (nb M (b, ps, i)) = (b, ps, i) := by
  match ps, i, hh with
  | [], 0, _ => rfl
  | p :: r, 0, hh =>
    have hp : Nat.blt p b.length = true := hh
    show nb M (match Nat.blt (atN b p + 1) M with
      | true => (incAt b p, r ++ [p], r.length + 1)
      | false => (b, p :: r, 0)) = (b, p :: r, 0)
    cases hc : Nat.blt (atN b p + 1) M with
    | false =>
      show (match Nat.blt (atN b p + 1) M with
        | true => (incAt b p, r ++ [p], r.length + 1)
        | false => (b, p :: r, 0)) = (b, p :: r, 0)
      rw [hc]
    | true =>
      show (match Nat.beq (r.length + 1) (r ++ [p]).length with
        | true =>
          match atN (incAt b p) (lastL (r ++ [p])) with
          | 0 => (incAt b p, r ++ [p], r.length + 1)
          | _ + 1 => (decAt (incAt b p) (lastL (r ++ [p])), lastL (r ++ [p]) :: initL (r ++ [p]), 0)
        | false => (incAt b p, swapAt (r ++ [p]) r.length, r.length + 1)) = (b, p :: r, 0)
      rw [len_snoc p r, beq_self (r.length + 1), last_snoc p r, at_inc b p hp, init_snoc p r, dec_inc b p]
  | ps, j + 1, _ =>
    cases hc : Nat.beq (j + 1) ps.length with
    | false =>
      show nb M (match Nat.beq (j + 1) ps.length with
        | true =>
          match atN b (lastL ps) with
          | 0 => (b, ps, j + 1)
          | _ + 1 => (decAt b (lastL ps), lastL ps :: initL ps, 0)
        | false => (b, swapAt ps j, j + 1)) = (b, ps, j + 1)
      rw [hc]
      show (match Nat.beq (j + 1) (swapAt ps j).length with
        | true =>
          match atN b (lastL (swapAt ps j)) with
          | 0 => (b, swapAt ps j, j + 1)
          | _ + 1 => (decAt b (lastL (swapAt ps j)), lastL (swapAt ps j) :: initL (swapAt ps j), 0)
        | false => (b, swapAt (swapAt ps j) j, j + 1)) = (b, ps, j + 1)
      rw [len_swap ps j, hc, swap_swap ps j]
    | true =>
      have hlen : j + 1 = ps.length := eq_of_beq _ _ hc
      have hpos : 0 < ps.length := hlen ▸ Nat.succ_pos j
      cases ha : atN b (lastL ps) with
      | zero =>
        show nb M (match Nat.beq (j + 1) ps.length with
          | true =>
            match atN b (lastL ps) with
            | 0 => (b, ps, j + 1)
            | _ + 1 => (decAt b (lastL ps), lastL ps :: initL ps, 0)
          | false => (b, swapAt ps j, j + 1)) = (b, ps, j + 1)
        rw [hc, ha]
        show (match Nat.beq (j + 1) ps.length with
          | true =>
            match atN b (lastL ps) with
            | 0 => (b, ps, j + 1)
            | _ + 1 => (decAt b (lastL ps), lastL ps :: initL ps, 0)
          | false => (b, swapAt ps j, j + 1)) = (b, ps, j + 1)
        rw [hc, ha]
      | succ x =>
        show nb M (match Nat.beq (j + 1) ps.length with
          | true =>
            match atN b (lastL ps) with
            | 0 => (b, ps, j + 1)
            | _ + 1 => (decAt b (lastL ps), lastL ps :: initL ps, 0)
          | false => (b, swapAt ps j, j + 1)) = (b, ps, j + 1)
        rw [hc, ha]
        have hb : Nat.blt (atN (decAt b (lastL ps)) (lastL ps) + 1) M = true := by
          rw [at_dec b (lastL ps) x ha, ← ha]
          exact hM (lastL ps)
        show (match Nat.blt (atN (decAt b (lastL ps)) (lastL ps) + 1) M with
          | true => (incAt (decAt b (lastL ps)) (lastL ps), initL ps ++ [lastL ps], (initL ps).length + 1)
          | false => (decAt b (lastL ps), lastL ps :: initL ps, 0)) = (b, ps, j + 1)
        rw [hb, inc_dec b (lastL ps) x ha, snoc_init ps hpos, len_init ps hpos, hlen]

end Kuhn3

#print axioms Kuhn3.at_inc
#print axioms Kuhn3.dec_inc
#print axioms Kuhn3.at_dec
#print axioms Kuhn3.inc_dec
#print axioms Kuhn3.len_swap
#print axioms Kuhn3.swap_cons
#print axioms Kuhn3.swap_swap
#print axioms Kuhn3.init_snoc
#print axioms Kuhn3.last_snoc
#print axioms Kuhn3.len_snoc
#print axioms Kuhn3.snoc_init
#print axioms Kuhn3.len_init
#print axioms Kuhn3.beq_self
#print axioms Kuhn3.eq_of_beq
#print axioms Kuhn3.nb_nb
