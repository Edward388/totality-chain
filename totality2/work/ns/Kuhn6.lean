/-
  ns/Kuhn6.lean — T37 goal NS-CN1c-2 (third piece): the facet-neighbour map of ns/Kuhn3 keeps the facet. The vertex
  list of a configuration (b, ps, i) is vl b ps = b, b + e_{p₀}, …; its facet is that list without entry i. Then
    inc_comm        adding 1 at p and at q commutes
    erase_snoc      dropping the last vertex of vl c (r ++ [p]) gives vl c r
    erase_swap      swapping directions j, j + 1 changes only vertex j + 1
    le_ne_lt        a ≤ b, a ≠ b (Bool) ⇒ a < b
    facet_nb        facet (nb M x) = facet x   for every configuration with i ≤ |ps|
  so nb maps doors to doors (the facet labels are the same list).
  Lean 4 core plus ns/Kuhn3. Proofs by hand.
-/
import ns.Kuhn3

namespace Kuhn6
open Kuhn3

/-- The vertices b, b + e_{p₀}, b + e_{p₀} + e_{p₁}, … as lists. -/
def vl (b : List Nat) : List Nat → List (List Nat)
  | [] => [b]
  | p :: r => b :: vl (incAt b p) r

/-- Remove entry i. -/
def eraseG {α : Type} : List α → Nat → List α
  | [], _ => []
  | _ :: xs, 0 => xs
  | x :: xs, i + 1 => x :: eraseG xs i

/-- The facet of a configuration: its vertices without vertex i. -/
def facet (x : List Nat × List Nat × Nat) : List (List Nat) := eraseG (vl x.1 x.2.1) x.2.2

theorem inc_comm : ∀ (b : List Nat) (p q : Nat), incAt (incAt b p) q = incAt (incAt b q) p
  | [], _, _ => rfl
  | _ :: _, 0, 0 => rfl
  | _ :: _, 0, _ + 1 => rfl
  | _ :: _, _ + 1, 0 => rfl
  | x :: xs, p + 1, q + 1 => by
    show x :: incAt (incAt xs p) q = x :: incAt (incAt xs q) p
    rw [inc_comm xs p q]

theorem erase_snoc (p : Nat) : ∀ (r : List Nat) (c : List Nat), eraseG (vl c (r ++ [p])) (r.length + 1) = vl c r
  | [], _ => rfl
  | q :: r, c => by
    show c :: eraseG (vl (incAt c q) (r ++ [p])) (r.length + 1) = c :: vl (incAt c q) r
    rw [erase_snoc p r (incAt c q)]

theorem erase_swap : ∀ (j : Nat) (b ps : List Nat), j + 1 < ps.length →
    eraseG (vl b (swapAt ps j)) (j + 1) = eraseG (vl b ps) (j + 1)
  | _, _, [], h => absurd h (Nat.not_succ_le_zero _)
  | _, _, [_], h => absurd (Nat.le_of_succ_le_succ h) (Nat.not_succ_le_zero _)
  | 0, b, p :: q :: r, _ => by
    show b :: vl (incAt (incAt b q) p) r = b :: vl (incAt (incAt b p) q) r
    rw [inc_comm b q p]
  | j + 1, b, p :: q :: r, h => by
    show b :: eraseG (vl (incAt b p) (swapAt (q :: r) j)) (j + 1) = b :: eraseG (vl (incAt b p) (q :: r)) (j + 1)
    rw [erase_swap j (incAt b p) (q :: r) (Nat.le_of_succ_le_succ h)]

theorem le_ne_lt : ∀ a b : Nat, a ≤ b → Nat.beq a b = false → a < b
  | 0, 0, _, h => Bool.noConfusion h
  | 0, _ + 1, _, _ => Nat.succ_pos _
  | _ + 1, 0, h, _ => absurd h (Nat.not_succ_le_zero _)
  | a + 1, b + 1, h, e => Nat.succ_lt_succ (le_ne_lt a b (Nat.le_of_succ_le_succ h) e)

/-- **The facet-neighbour map keeps the facet.** -/
theorem facet_nb (M : Nat) (b ps : List Nat) (i : Nat) (hi : i ≤ ps.length) :
    facet (nb M (b, ps, i)) = facet (b, ps, i) := by
  match ps, i, hi with
  | [], 0, _ => rfl
  | p :: r, 0, _ =>
    show facet (match Nat.blt (atN b p + 1) M with
      | true => (incAt b p, r ++ [p], r.length + 1)
      | false => (b, p :: r, 0)) = vl (incAt b p) r
    cases Nat.blt (atN b p + 1) M with
    | false => rfl
    | true => exact erase_snoc p r (incAt b p)
  | ps, j + 1, hi =>
    show facet (match Nat.beq (j + 1) ps.length with
      | true =>
        match atN b (lastL ps) with
        | 0 => (b, ps, j + 1)
        | _ + 1 => (decAt b (lastL ps), lastL ps :: initL ps, 0)
      | false => (b, swapAt ps j, j + 1)) = eraseG (vl b ps) (j + 1)
    cases hc : Nat.beq (j + 1) ps.length with
    | false =>
      exact erase_swap j b ps (le_ne_lt _ _ hi hc)
    | true =>
      have hlen : j + 1 = ps.length := eq_of_beq _ _ hc
      have hpos : 0 < ps.length := hlen ▸ Nat.succ_pos j
      cases ha : atN b (lastL ps) with
      | zero => rfl
      | succ x =>
        show vl (incAt (decAt b (lastL ps)) (lastL ps)) (initL ps) = eraseG (vl b ps) (j + 1)
        rw [inc_dec b (lastL ps) x ha]
        have e : eraseG (vl b ps) (j + 1) = eraseG (vl b (initL ps ++ [lastL ps])) ((initL ps).length + 1) := by
          rw [snoc_init ps hpos, len_init ps hpos, hlen]
        rw [e, erase_snoc (lastL ps) (initL ps) b]

end Kuhn6

#print axioms Kuhn6.vl
#print axioms Kuhn6.eraseG
#print axioms Kuhn6.facet
#print axioms Kuhn6.inc_comm
#print axioms Kuhn6.erase_snoc
#print axioms Kuhn6.erase_swap
#print axioms Kuhn6.le_ne_lt
#print axioms Kuhn6.facet_nb
