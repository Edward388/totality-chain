/-
  lib/TlatSymEsym.lean — T46 shared library: the root list of Sym^m and its elementary symmetric sums
  (lib/Newton.esym), connecting lib/TlatSymDual to the coefficients of the Euler factors.
    rts i j          the roots al^i be^j, al^{i-1} be^{j+1}, ..., be^{i+j}, without Nat subtraction
    rts_len          (rts i j).length = i + 1
    esym_zero_above  e_k(L) = 0 for k > length L
    esym_top         e_{length L}(L) = product of L            (lib/NewtonLast.pr)
    pr_eq            product of rts i j = lib/TlatSymDual.pr i j
    esym_rts_top     e_{m+1}(rts m 0) = d^{tri m}              (the top coefficient of the Sym^m factor)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.TlatSymDual
import lib.NewtonLast

namespace LibTlatSymEsym
open DetChain LibRing LibNewton

section
variable {V : Type} (K : CRing V)

/-- The roots of `Sym^{i+j}` from `al^i be^j` down to `be^{i+j}`. -/
def rts (al be : V) : Nat → Nat → List V
  | 0, j => [LibTlatUpPow.pw K be j]
  | i + 1, j =>
    K.mul (LibTlatUpPow.pw K al (i + 1)) (LibTlatUpPow.pw K be j) :: rts al be i (j + 1)

theorem rts_len (al be : V) : ∀ (i j : Nat), (rts K al be i j).length = i + 1
  | 0, _ => rfl
  | i + 1, j => by
    show (rts K al be i (j + 1)).length + 1 = i + 1 + 1
    rw [rts_len al be i (j + 1)]

/-- **Elementary symmetric sums vanish above the length.** -/
theorem esym_zero_above : ∀ (L : List V) (k : Nat), esym K L (L.length + 1 + k) = K.zero
  | [], 0 => rfl
  | [], k + 1 => rfl
  | x :: L, k => by
    show esym K (x :: L) (L.length + 1 + 1 + k) = K.zero
    rw [show L.length + 1 + 1 + k = L.length + 1 + k + 1 from by lib_nat]
    show K.add (esym K L (L.length + 1 + (k + 1))) (K.mul x (esym K L (L.length + 1 + k))) = K.zero
    rw [esym_zero_above L (k + 1), esym_zero_above L k]
    lib_ring

/-- **The top elementary symmetric sum is the product.** -/
theorem esym_top : ∀ L : List V, esym K L L.length = LibNewtonLast.pr K L
  | [] => rfl
  | x :: L => by
    show K.add (esym K L (L.length + 1)) (K.mul x (esym K L L.length)) = K.mul x (LibNewtonLast.pr K L)
    rw [show L.length + 1 = L.length + 1 + 0 from rfl, esym_zero_above K L 0, esym_top L]
    lib_ring

/-- **The product of the root list is the product of lib/TlatSymDual.** -/
theorem pr_eq (al be : V) : ∀ (i j : Nat),
    LibNewtonLast.pr K (rts K al be i j) = LibTlatSymDual.pr K al be i j
  | 0, j => by
    show K.mul (LibTlatUpPow.pw K be j) K.one = LibTlatUpPow.pw K be j
    lib_ring
  | i + 1, j => by
    show K.mul (K.mul (LibTlatUpPow.pw K al (i + 1)) (LibTlatUpPow.pw K be j))
        (LibNewtonLast.pr K (rts K al be i (j + 1)))
      = K.mul (K.mul (LibTlatUpPow.pw K al (i + 1)) (LibTlatUpPow.pw K be j))
        (LibTlatSymDual.pr K al be i (j + 1))
    rw [pr_eq al be i (j + 1)]

/-- **The top coefficient of the Sym^m factor.** -/
theorem esym_rts_top (al be : V) (m : Nat) :
    esym K (rts K al be m 0) (m + 1) = LibTlatUpPow.pw K (K.mul al be) (LibTlatSymDual.tri m) := by
  rw [← rts_len K al be m 0, esym_top K (rts K al be m 0), pr_eq K al be m 0,
    LibTlatSymDual.pr_val K al be m]
end

end LibTlatSymEsym

#print axioms LibTlatSymEsym.rts_len
#print axioms LibTlatSymEsym.esym_zero_above
#print axioms LibTlatSymEsym.esym_top
#print axioms LibTlatSymEsym.pr_eq
#print axioms LibTlatSymEsym.esym_rts_top
