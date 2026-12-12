/-
  ns/TriadSparse.lean — T37 cycle 961 (goal G624c, last piece): triad sparsity of Fourier modes, the hypotheses
  spA, spB of ForceSob. For modes k : I → ℤ³ that are pairwise distinct on the list l and the triad indicator
  δ(p, q, r) = [k_p + k_q + k_r = 0] ∈ {0, 1}:
    spA   Σ_{q∈l} δ(p, q, r) ≤ 1     (for fixed p, r),
    spB   Σ_{r∈l} δ(p, q, r) ≤ 1     (for fixed p, q),
  over any commutative ring with a nonnegative cone. Generic form at_most_one: an indicator whose true set has a
  single k-value sums to at most 1 over a list with distinct k-values. The cancellation k_p + x + k_r = 0 =
  k_p + y + k_r ⇒ x = y is checked componentwise by lib_int (core Int.add_comm, add_left_cancel use propext).

  Lean 4 core plus ns/ForceBound (lsum_le), ns/RatModel (nn_one'), lib/IntRing (lib_int).
-/
import ns.ForceBound
import ns.RatModel
import lib.IntRing

namespace TriadSparse
open DetChain NSChain LibRing DyadicLarge

abbrev Mode := Int × Int × Int

def tadd (a b : Mode) : Mode := (a.1 + b.1, a.2.1 + b.2.1, a.2.2 + b.2.2)

def zero3 : Mode := (0, 0, 0)

theorem cancel1 (a c x y : Int) (hx : a + x + c = 0) (hy : a + y + c = 0) : x = y := by
  have ex : x = (a + x + c) + (-a) + (-c) := by lib_int
  have ey : y = (a + y + c) + (-a) + (-c) := by lib_int
  rw [ex, ey, hx, hy]

theorem triad_uniq (a c x y : Mode) (hx : tadd (tadd a x) c = zero3) (hy : tadd (tadd a y) c = zero3) : x = y := by
  have h1x : a.1 + x.1 + c.1 = 0 := congrArg Prod.fst hx
  have h1y : a.1 + y.1 + c.1 = 0 := congrArg Prod.fst hy
  have h2x : a.2.1 + x.2.1 + c.2.1 = 0 := congrArg (fun t => t.2.1) hx
  have h2y : a.2.1 + y.2.1 + c.2.1 = 0 := congrArg (fun t => t.2.1) hy
  have h3x : a.2.2 + x.2.2 + c.2.2 = 0 := congrArg (fun t => t.2.2) hx
  have h3y : a.2.2 + y.2.2 + c.2.2 = 0 := congrArg (fun t => t.2.2) hy
  have e1 := cancel1 _ _ _ _ h1x h1y
  have e2 := cancel1 _ _ _ _ h2x h2y
  have e3 := cancel1 _ _ _ _ h3x h3y
  cases x with
  | mk x1 x23 => cases x23 with
    | mk x2 x3 => cases y with
      | mk y1 y23 => cases y23 with
        | mk y2 y3 =>
          have e1' : x1 = y1 := e1
          have e2' : x2 = y2 := e2
          have e3' : x3 = y3 := e3
          rw [e1', e2', e3']

section Gen
variable {R : Type} (K : CRing R) (P : Cone K) {I : Type}

def ind (b : Bool) : R := cond b K.one K.zero

theorem sum_zero (t : I → Bool) : ∀ (l : List I), (∀ q, q ∈ l → t q = false) → lsum K (fun q => ind K (t q)) l = K.zero
  | [], _ => rfl
  | x :: l, h => by
    show K.add (cond (t x) K.one K.zero) (lsum K (fun q => ind K (t q)) l) = K.zero
    rw [h x (List.Mem.head _), sum_zero t l (fun q hq => h q (List.Mem.tail _ hq))]
    show K.add K.zero K.zero = K.zero; lib_ring

/-- an indicator whose true set has a single k-value sums to at most 1 over distinct k-values -/
theorem at_most_one {β : Type} (k : I → β) (t : I → Bool) (uniq : ∀ q q', t q = true → t q' = true → k q = k q') :
    ∀ (l : List I), List.Pairwise (fun a b => k a ≠ k b) l → Le K P (lsum K (fun q => ind K (t q)) l) K.one
  | [], _ => ⟨K.one, RatModel.nn_one' K P, by show K.add K.zero K.one = K.one; lib_ring⟩
  | x :: l, hp => by
    cases hp with
    | cons hx hl =>
      show Le K P (K.add (cond (t x) K.one K.zero) (lsum K (fun q => ind K (t q)) l)) K.one
      cases htx : t x with
      | true =>
        have hz : lsum K (fun q => ind K (t q)) l = K.zero := sum_zero K t l (fun q hq => by
          cases htq : t q with
          | false => rfl
          | true => exact absurd (uniq x q htx htq) (hx q hq))
        rw [hz]
        exact ⟨K.zero, P.nn_zero, by show K.add (K.add K.one K.zero) K.zero = K.one; lib_ring⟩
      | false =>
        have ih := at_most_one k t uniq l hl
        cases ih with
        | intro d hd => exact ⟨d, hd.1, by rw [← hd.2]; show K.add (K.add K.zero _) d = _; lib_ring⟩

/-- the triad indicator [k_p + k_q + k_r = 0] -/
def delta [DecidableEq Mode] (k : I → Mode) (p q r : I) : R :=
  ind K (decide (tadd (tadd (k p) (k q)) (k r) = zero3))

theorem spA (k : I → Mode) (l : List I) (hd : List.Pairwise (fun a b => k a ≠ k b) l) (p r : I) :
    Le K P (lsum K (fun q => delta K k p q r) l) K.one :=
  at_most_one K P k (fun q => decide (tadd (tadd (k p) (k q)) (k r) = zero3))
    (fun _ _ hq hq' => triad_uniq _ _ _ _ (of_decide_eq_true hq) (of_decide_eq_true hq')) l hd

theorem spB (k : I → Mode) (l : List I) (hd : List.Pairwise (fun a b => k a ≠ k b) l) (p q : I) :
    Le K P (lsum K (fun r => delta K k p q r) l) K.one := by
  refine at_most_one K P k (fun r => decide (tadd (tadd (k p) (k q)) (k r) = zero3)) ?_ l hd
  intro r r' hr hr'
  have h1 := of_decide_eq_true hr
  have h2 := of_decide_eq_true hr'
  -- k_p + k_q + x = 0 = k_p + k_q + y, i.e. (k_p + k_q) + x + 0 = 0
  have z : ∀ a x : Mode, tadd a x = zero3 → tadd (tadd a x) zero3 = zero3 := fun a x h => by
    rw [h]; rfl
  exact triad_uniq (tadd (k p) (k q)) zero3 (k r) (k r') (z _ _ h1) (z _ _ h2)

end Gen

end TriadSparse

#print axioms TriadSparse.triad_uniq
#print axioms TriadSparse.at_most_one
#print axioms TriadSparse.spA
#print axioms TriadSparse.spB
