/-
  ns/HalfBox.lean — T37 goal NS-CN1c-9e4j (2) (the half box, second step of the global Bessel inequality): the
  modes k of box R with pos k (first nonzero coordinate positive) meet every pair {k, −k} once, and
      Σ_{k ∈ box R} F(k) = Σ_{k ∈ box R} [pos k] (F(k) + F(−k)).
  pos is a match with non-overlapping arms; pos(−k) = not pos(k) for every k of the box (k ≠ 0).
    pos, and_false', box_zero, pos_neg
    split_pt, flip_pt        pointwise case splits on pos k
    half_split               the statement
  Lean 4 core plus ns/BoxNeg. Proofs by hand.
-/
import ns.BoxNeg

namespace HalfBox
open LibRat LibRing GalerkinQ FlatV TriZero BoxDelta LsumPerm BoxNeg

local notation "A" => ratR.add

/-- The first nonzero coordinate of k is positive. -/
def pos : K3 → Bool
  | (.ofNat (_ + 1), _, _) => true
  | (.negSucc _, _, _) => false
  | (.ofNat 0, .ofNat (_ + 1), _) => true
  | (.ofNat 0, .negSucc _, _) => false
  | (.ofNat 0, .ofNat 0, .ofNat (_ + 1)) => true
  | (.ofNat 0, .ofNat 0, .negSucc _) => false
  | (.ofNat 0, .ofNat 0, .ofNat 0) => false

theorem and_false' (b : Bool) : (b && false) = false := by
  cases b with
  | true => rfl
  | false => rfl

theorem box_zero (R : Nat) : inBox R (Int.ofNat 0, Int.ofNat 0, Int.ofNat 0) = false := and_false' _

/-- **pos(−k) = not pos(k) on the box.** -/
theorem pos_neg (R : Nat) : ∀ k : K3, inBox R k = true → pos (kneg k) = !pos k
  | (.ofNat (_ + 1), _, _), _ => rfl
  | (.negSucc _, _, _), _ => rfl
  | (.ofNat 0, .ofNat (_ + 1), _), _ => rfl
  | (.ofNat 0, .negSucc _, _), _ => rfl
  | (.ofNat 0, .ofNat 0, .ofNat (_ + 1)), _ => rfl
  | (.ofNat 0, .ofNat 0, .negSucc _), _ => rfl
  | (.ofNat 0, .ofNat 0, .ofNat 0), h => Bool.noConfusion ((box_zero R).symm.trans h)

theorem split_pt (c : Bool) (x : Q) :
    x = A (if c = true then x else ratR.zero) (if c = true then ratR.zero else x) := by
  cases c with
  | true =>
    show x = A x ratR.zero
    lib_ring
  | false =>
    show x = A ratR.zero x
    lib_ring

theorem flip_pt (R : Nat) (F : K3 → Q) (k : K3) :
    (if inBox R k = true then (if pos (kneg k) = true then ratR.zero else F (kneg k)) else ratR.zero)
      = (if inBox R k = true then (if pos k = true then F (kneg k) else ratR.zero) else ratR.zero) := by
  cases hb : inBox R k with
  | false => rfl
  | true =>
    rw [pos_neg R k hb]
    cases pos k with
    | true => rfl
    | false => rfl

theorem join_pt (c : Bool) (x y : Q) :
    A (if c = true then x else ratR.zero) (if c = true then y else ratR.zero)
      = (if c = true then A x y else ratR.zero) := by
  cases c with
  | true => rfl
  | false =>
    show A ratR.zero ratR.zero = ratR.zero
    lib_ring

/-- **Σ over the box = Σ over the half box of F(k) + F(−k).** -/
theorem half_split (R : Nat) (F : K3 → Q) :
    lsumK F (box R) = lsumK (fun k => if pos k = true then A (F k) (F (kneg k)) else ratR.zero) (box R) := by
  have s1 : lsumK F (box R) = A (lsumK (fun k => if pos k = true then F k else ratR.zero) (box R))
      (lsumK (fun k => if pos k = true then ratR.zero else F k) (box R)) := by
    rw [← lsum_add]
    exact lsum_congr _ _ (fun k => split_pt (pos k) (F k)) _
  have s2 : lsumK (fun k => if pos k = true then ratR.zero else F k) (box R)
      = lsumK (fun k => if pos k = true then F (kneg k) else ratR.zero) (box R) :=
    calc lsumK (fun k => if pos k = true then ratR.zero else F k) (box R)
        = lsumK (fun k => if pos (kneg k) = true then ratR.zero else F (kneg k)) (box R) :=
          (box_neg R (fun k => if pos k = true then ratR.zero else F k)).symm
      _ = lsumK (fun k => if inBox R k = true then (if pos (kneg k) = true then ratR.zero else F (kneg k))
            else ratR.zero) (box R) := (ind_box R _).symm
      _ = lsumK (fun k => if inBox R k = true then (if pos k = true then F (kneg k) else ratR.zero)
            else ratR.zero) (box R) := lsum_congr _ _ (fun k => flip_pt R F k) _
      _ = lsumK (fun k => if pos k = true then F (kneg k) else ratR.zero) (box R) := ind_box R _
  rw [s1, s2, ← lsum_add]
  exact lsum_congr _ _ (fun k => join_pt (pos k) (F k) (F (kneg k))) _

end HalfBox

#print axioms HalfBox.pos
#print axioms HalfBox.and_false'
#print axioms HalfBox.box_zero
#print axioms HalfBox.pos_neg
#print axioms HalfBox.split_pt
#print axioms HalfBox.flip_pt
#print axioms HalfBox.join_pt
#print axioms HalfBox.half_split
