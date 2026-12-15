/-
  lib/TlatSymDual.lean — T46 shared library: the duality behind the functional equation of the Sym^m Euler factors
  (lib/TlatSym4, lib/TlatSym5). The roots al^i be^j of Sym^{i+j} pair up to d^{i+j}, and the product of all m+1
  roots of Sym^m is d^{tri m} with tri m = m(m+1)/2.
    pair_mul   (al^i be^j)(al^j be^i) = d^{i+j}        with d = al be
    pr i j     the product (al^i be^j)(al^{i-1} be^{j+1}) ... (be^{i+j}), written without Nat subtraction
    pr_shift   pr i j = be^{j(i+1)} pr i 0
    pr_rec     pr (i+1) 0 = d^{i+1} pr i 0
    pr_val     pr m 0 = d^{tri m}                      (tri 4 = 10 and tri 5 = 15 are e_5 and e_6 there)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.TlatSym5

namespace LibTlatSymDual
open DetChain LibRing LibTlatUpPowMix

section
variable {V : Type} (K : CRing V)

/-- **The pairing of two opposite roots.** -/
theorem pair_mul (al be : V) (i j : Nat) :
    K.mul (K.mul (LibTlatUpPow.pw K al i) (LibTlatUpPow.pw K be j)) (K.mul (LibTlatUpPow.pw K al j) (LibTlatUpPow.pw K be i))
      = LibTlatUpPow.pw K (K.mul al be) (i + j) := by
  rw [pw_mul K al be (i + j), pw_add K al i j, pw_add K be i j]
  lib_ring

/-- The product of all roots of `Sym^{i+j}` from `al^i be^j` down to `be^{i+j}`. -/
def pr (al be : V) : Nat → Nat → V
  | 0, j => LibTlatUpPow.pw K be j
  | i + 1, j => K.mul (K.mul (LibTlatUpPow.pw K al (i + 1)) (LibTlatUpPow.pw K be j)) (pr al be i (j + 1))

/-- **Shifting the second exponent.** -/
theorem pr_shift (al be : V) : ∀ (i j : Nat),
    pr K al be i j = K.mul (LibTlatUpPow.pw K be (j * (i + 1))) (pr K al be i 0)
  | 0, j => by
    show LibTlatUpPow.pw K be j = K.mul (LibTlatUpPow.pw K be (j * 1)) (LibTlatUpPow.pw K be 0)
    rw [show j * 1 = j from by lib_nat]
    show _ = K.mul (LibTlatUpPow.pw K be j) K.one
    lib_ring
  | i + 1, j => by
    show K.mul (K.mul (LibTlatUpPow.pw K al (i + 1)) (LibTlatUpPow.pw K be j)) (pr K al be i (j + 1))
      = K.mul (LibTlatUpPow.pw K be (j * (i + 2))) (K.mul (K.mul (LibTlatUpPow.pw K al (i + 1)) (LibTlatUpPow.pw K be 0)) (pr K al be i 1))
    rw [pr_shift al be i (j + 1), pr_shift al be i 1,
      show (j + 1) * (i + 1) = j * (i + 1) + (i + 1) from by lib_nat,
      show j * (i + 2) = j + j * (i + 1) from by lib_nat,
      show 1 * (i + 1) = i + 1 from by lib_nat,
      pw_add K be (j * (i + 1)) (i + 1), pw_add K be j (j * (i + 1))]
    show _ = K.mul (K.mul (LibTlatUpPow.pw K be j) (LibTlatUpPow.pw K be (j * (i + 1))))
      (K.mul (K.mul (LibTlatUpPow.pw K al (i + 1)) K.one) (K.mul (LibTlatUpPow.pw K be (i + 1)) (pr K al be i 0)))
    lib_ring

/-- **The product of all roots, one step at a time.** -/
theorem pr_rec (al be : V) (i : Nat) :
    pr K al be (i + 1) 0 = K.mul (LibTlatUpPow.pw K (K.mul al be) (i + 1)) (pr K al be i 0) := by
  show K.mul (K.mul (LibTlatUpPow.pw K al (i + 1)) (LibTlatUpPow.pw K be 0)) (pr K al be i 1) = _
  rw [pr_shift K al be i 1, show 1 * (i + 1) = i + 1 from by lib_nat, pw_mul K al be (i + 1)]
  show K.mul (K.mul (LibTlatUpPow.pw K al (i + 1)) K.one) (K.mul (LibTlatUpPow.pw K be (i + 1)) (pr K al be i 0)) = _
  lib_ring

/-- `tri m = m(m+1)/2`, written as a recursion. -/
def tri : Nat → Nat
  | 0 => 0
  | m + 1 => tri m + (m + 1)

/-- **The product of all m+1 roots of Sym^m is d^{tri m}.** -/
theorem pr_val (al be : V) : ∀ m : Nat, pr K al be m 0 = LibTlatUpPow.pw K (K.mul al be) (tri m)
  | 0 => rfl
  | m + 1 => by
    rw [pr_rec K al be m, pr_val al be m]
    show _ = LibTlatUpPow.pw K (K.mul al be) (tri m + (m + 1))
    rw [pw_add K (K.mul al be) (tri m) (m + 1)]
    lib_ring

theorem tri4 : tri 4 = 10 := rfl
theorem tri5 : tri 5 = 15 := rfl
end

end LibTlatSymDual

#print axioms LibTlatSymDual.pair_mul
#print axioms LibTlatSymDual.pr_shift
#print axioms LibTlatSymDual.pr_rec
#print axioms LibTlatSymDual.pr_val
#print axioms LibTlatSymDual.tri4
#print axioms LibTlatSymDual.tri5
