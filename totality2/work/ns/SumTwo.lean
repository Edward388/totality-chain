/-
  ns/SumTwo.lean — T37 goal NS-CN1c-9e4j (3i1) (sums of functions supported on two modes): if f vanishes off
  {h1, h2} with h1 different from h2, then for every list l
      sum_{k in l} f(k) = cnt(h1, l) f(h1) + cnt(h2, l) f(h2),
  and so, on the box, sum_{k in box R} f(k) = f(h1) + f(h2) when h1 and h2 are box modes (ns/BoxGood.box_cnt1).
  This is the support step of the global Bessel inequality: the dual coordinate of a basis field of ns/HalfE (a
  field living on h and -h) is a sum of two terms.
    qI1           qI 1 = 1
    sum_two_cnt   the count formula
    sum_two_box   the box form
  Lean 4 core plus ns/BoxGood. Proofs by hand.
-/
import ns.BoxGood

namespace SumTwo
open LibRat LibRing GalerkinQ FlatV BoxGood

local notation "A" => ratR.add
local notation "M" => ratR.mul

theorem qI1 : qI 1 = ratR.one := rfl

theorem qI_succ (c : Nat) : qI (Int.ofNat (c + 1)) = A (qI (Int.ofNat c)) ratR.one :=
  Triad.qI_add (Int.ofNat c) 1

/-- **The count formula for a function supported on two modes.** -/
theorem sum_two_cnt (f : K3 → Q) (h1 h2 : K3) (hne : ¬ h1 = h2)
    (hf : ∀ k, ¬ k = h1 → ¬ k = h2 → f k = ratR.zero) :
    ∀ l : List K3, lsumK f l = A (M (qI (Int.ofNat (cntK h1 l))) (f h1)) (M (qI (Int.ofNat (cntK h2 l))) (f h2))
  | [] => by
    show ratR.zero = A (M (qI 0) (f h1)) (M (qI 0) (f h2))
    have z : qI 0 = ratR.zero := rfl
    rw [z]
    lib_ring
  | a :: l => by
    show A (f a) (lsumK f l) = A (M (qI (Int.ofNat (cntK h1 (a :: l)))) (f h1)) (M (qI (Int.ofNat (cntK h2 (a :: l)))) (f h2))
    rw [sum_two_cnt f h1 h2 hne hf l]
    cases (inferInstance : Decidable (a = h1)) with
    | isTrue e1 =>
      have n2 : ¬ a = h2 := fun e2 => hne (e1.symm.trans e2)
      have c1 : cntK h1 (a :: l) = cntK h1 l + 1 := FlatU.ite_t _ _ e1
      have c2 : cntK h2 (a :: l) = cntK h2 l := FlatU.ite_f _ _ n2
      rw [c1, c2, qI_succ, e1]
      lib_ring
    | isFalse n1 =>
      cases (inferInstance : Decidable (a = h2)) with
      | isTrue e2 =>
        have c1 : cntK h1 (a :: l) = cntK h1 l := FlatU.ite_f _ _ n1
        have c2 : cntK h2 (a :: l) = cntK h2 l + 1 := FlatU.ite_t _ _ e2
        rw [c1, c2, qI_succ, e2]
        lib_ring
      | isFalse n2 =>
        have c1 : cntK h1 (a :: l) = cntK h1 l := FlatU.ite_f _ _ n1
        have c2 : cntK h2 (a :: l) = cntK h2 l := FlatU.ite_f _ _ n2
        rw [c1, c2, hf a n1 n2]
        lib_ring

/-- **On the box: the sum of a function supported on two box modes is the sum of its two values.** -/
theorem sum_two_box (R : Nat) (f : K3 → Q) (h1 h2 : K3) (hne : ¬ h1 = h2)
    (hf : ∀ k, ¬ k = h1 → ¬ k = h2 → f k = ratR.zero) (b1 : inBox R h1 = true) (b2 : inBox R h2 = true) :
    lsumK f (box R) = A (f h1) (f h2) := by
  rw [sum_two_cnt f h1 h2 hne hf (box R), box_cnt1 R h1 b1, box_cnt1 R h2 b2]
  show A (M (qI 1) (f h1)) (M (qI 1) (f h2)) = A (f h1) (f h2)
  rw [qI1]
  lib_ring

end SumTwo

#print axioms SumTwo.qI1
#print axioms SumTwo.qI_succ
#print axioms SumTwo.sum_two_cnt
#print axioms SumTwo.sum_two_box
