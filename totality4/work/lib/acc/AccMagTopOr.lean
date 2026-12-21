/-
  lib/acc/AccMagTopOr.lean — T46 shared library, P vs NP cells 4 and 5' (work/PNP_MAG.md, attacks p1/p3 on conv_poly):
  the top OR layer of the GAP-UNSAT circuit costs nothing. Williams' framework combines 2^k restrictions into one
  circuit OR_i C_i; over GF(2) the Razborov–Smolensky replacement of OR(y) by the parity of a random subset Σ r_i y_i
  has ONE-SIDED error: it is 0 on y = 0 for every r, and for y ≠ 0 exactly half of the r give 1. GAP-UNSAT only needs
  one-sided error, so ℓ = O(1) repetitions suffice at the top (no union bound over gates), and the top layer adds
  S^O(1) = 2^(O(log S)) terms — linear in log S, unlike the inner layers (AccMagDepth3, ℓ = log s).
    cnt y w        the number of r ∈ {0,1}^|y| with parity(Σ r_i y_i) = w (recursion on the first bit of r)
    cnt_sum        cnt y w + cnt y (!w) = 2^|y|
    cnt_zero       y = 0  ⇒  cnt y true = 0                       (no false positive)
    cnt_half       y ≠ 0  ⇒  cnt y true = cnt y false, so 2·cnt y true = 2^|y|   (hit with probability 1/2)
  Lean 4 core only, proofs by hand, no axioms.
-/

namespace LibAccMagTopOr

/-- the number of subsets r with parity(r · y) = w. -/
def cnt : List Bool → Bool → Nat
  | [], true => 0
  | [], false => 1
  | true :: y, w => cnt y w + cnt y (!w)
  | false :: y, w => cnt y w + cnt y w

theorem cnt_sum : ∀ (y : List Bool) (w : Bool), cnt y w + cnt y (!w) = 2 ^ y.length
  | [], true => rfl
  | [], false => rfl
  | true :: y, true => by
    show (cnt y true + cnt y false) + (cnt y false + cnt y true) = 2 ^ y.length * 2
    have s : cnt y true + cnt y false = 2 ^ y.length := cnt_sum y true
    rw [s, Nat.add_comm (cnt y false), s, Nat.mul_two]
  | true :: y, false => by
    show (cnt y false + cnt y true) + (cnt y true + cnt y false) = 2 ^ y.length * 2
    have s : cnt y false + cnt y true = 2 ^ y.length := cnt_sum y false
    rw [s, Nat.add_comm (cnt y true), s, Nat.mul_two]
  | false :: y, w => by
    show (cnt y w + cnt y w) + (cnt y (!w) + cnt y (!w)) = 2 ^ y.length * 2
    have e : cnt y w + cnt y w + (cnt y (!w) + cnt y (!w)) = (cnt y w + cnt y (!w)) + (cnt y w + cnt y (!w)) := by
      generalize cnt y w = a; generalize cnt y (!w) = b
      rw [Nat.add_assoc, ← Nat.add_assoc a b b, Nat.add_comm (a + b) b, ← Nat.add_assoc, ← Nat.add_assoc]
    rw [e, cnt_sum y w, Nat.mul_two]

/-- all entries false. -/
def AllF : List Bool → Prop
  | [] => True
  | b :: y => b = false ∧ AllF y

/-- **No false positive.** -/
theorem cnt_zero : ∀ y : List Bool, AllF y → cnt y true = 0
  | [], _ => rfl
  | true :: _, h => Bool.noConfusion h.1
  | false :: y, h => by show cnt y true + cnt y true = 0; rw [cnt_zero y h.2]

/-- some entry true. -/
def AnyT : List Bool → Prop
  | [] => False
  | b :: y => b = true ∨ AnyT y

/-- **Hit with probability one half.** -/
theorem cnt_half : ∀ y : List Bool, AnyT y → cnt y true = cnt y false
  | [], h => False.elim h
  | true :: y, _ => Nat.add_comm (cnt y true) (cnt y false)
  | false :: y, h => by
    show cnt y true + cnt y true = cnt y false + cnt y false
    have h' : AnyT y := match h with
      | Or.inl e => Bool.noConfusion e
      | Or.inr e => e
    rw [cnt_half y h']

theorem cnt_half2 (y : List Bool) (h : AnyT y) : 2 * cnt y true = 2 ^ y.length := by
  rw [Nat.two_mul]
  exact (congrArg (cnt y true + ·) (cnt_half y h)).trans (cnt_sum y true)

end LibAccMagTopOr

#print axioms LibAccMagTopOr.cnt_sum
#print axioms LibAccMagTopOr.cnt_zero
#print axioms LibAccMagTopOr.cnt_half
#print axioms LibAccMagTopOr.cnt_half2
