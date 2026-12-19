/-
  hodge/SimplexDec.lean — HODGE goal HC-T3c-3g2d (membership in the simplex is decidable): leQ on Q is an integer
  inequality, so InSimplex d t is decided by the length, the signs of the coordinates and the sum. Used to collect
  per-point bounds over the grid points that lie in the simplex (the others are skipped).
    decLe          leQ is decidable
    decAllNN       all coordinates nonnegative is decidable
    decSimplex     the statement
  Lean 4 core plus stmt/hodgef/Simplex. Proofs by hand.
-/
import stmt.hodgef.Simplex

namespace SimplexDec
open Open.HodgeF LibRat Open.RQ

/-- **leQ is decidable.** -/
def decLe (x y : Q) : Decidable (leQ x y) :=
  Int.decLe (x.num * Int.ofNat y.den) (y.num * Int.ofNat x.den)

/-- **All members nonnegative is decidable.** -/
def decAllNN : (t : List Q) → Decidable (∀ x, x ∈ t → NNQ x)
  | [] => isTrue (fun _ h => nomatch h)
  | y :: ys =>
    match decLe zeroQ y with
    | isFalse hy => isFalse (fun h => hy (h y (List.Mem.head _)))
    | isTrue hy =>
      match decAllNN ys with
      | isFalse hn => isFalse (fun h => hn (fun x hx => h x (List.Mem.tail _ hx)))
      | isTrue hn => isTrue (fun x hx => by
          cases hx with
          | head => exact hy
          | tail _ h' => exact hn x h')

/-- **InSimplex d t is decidable.** -/
def decSimplex (d : Nat) (t : List Q) : Decidable (InSimplex d t) :=
  match Nat.decEq t.length d with
  | isFalse h => isFalse (fun h' => h h'.1)
  | isTrue h =>
    match decAllNN t with
    | isFalse hn => isFalse (fun h' => hn h'.2.1)
    | isTrue hn =>
      match decLe (sumQL t) oneQ with
      | isFalse hs => isFalse (fun h' => hs h'.2.2)
      | isTrue hs => isTrue ⟨h, hn, hs⟩

end SimplexDec

#print axioms SimplexDec.decLe
#print axioms SimplexDec.decAllNN
#print axioms SimplexDec.decSimplex
