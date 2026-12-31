/-
  lib/DoubleSum.lean — T46 shared library, cycle 206: block splitting, order swapping and affine substitution for sums over naturals.

    sR_eq_sumTo      sR n f = FrobChain.sumTo n f
    sR_mul           Σ_{k<mn} f k = Σ_{j<n} Σ_{a<m} f (m j + a)
    sR_swap          Σ_{j<n} Σ_{a<m} F j a = Σ_{a<m} Σ_{j<n} F j a
    affine_sum       u v ≡ 1 (mod k+1) ⇒ Σ_{j≤k} h ((c + u j) mod (k+1)) = Σ_{j≤k} h j
  Lean 4 core only, no axioms.
-/
import lib.BlockSum
import lib.GaussPhi
import lib.ResidueSum

namespace LibDSum
open LibTern2 LibBlock LibMod

theorem sR_eq_sumTo (f : Nat → Nat) : ∀ n, sR n f = FrobChain.sumTo n f
  | 0 => rfl
  | n + 1 => by show sR n f + f n = FrobChain.sumTo n f + f n; rw [sR_eq_sumTo f n]

theorem sR_mul (m : Nat) (f : Nat → Nat) : ∀ n, sR (m * n) f = sR n (fun j => sR m (fun a => f (m * j + a)))
  | 0 => by show sR (m * 0) f = 0; rw [show m * 0 = 0 by lib_nat]; rfl
  | n + 1 => by
    rw [show m * (n + 1) = m * n + m by lib_nat, sR_add, sR_mul m f n]
    rfl

theorem sR_swap (m : Nat) (F : Nat → Nat → Nat) : ∀ n,
    sR n (fun j => sR m (fun a => F j a)) = sR m (fun a => sR n (fun j => F j a))
  | 0 => by
    show 0 = sR m (fun _ => 0)
    induction m with
    | zero => rfl
    | succ m ih => show 0 = sR m (fun _ => 0) + 0; rw [← ih]
  | n + 1 => by
    show sR n (fun j => sR m (fun a => F j a)) + sR m (fun a => F n a) = sR m (fun a => sR n (fun j => F j a) + F n a)
    rw [sR_swap m F n, LibGaussPhi.sR_add_fn]

theorem affine_sum (k c u v : Nat) (huv : md (k + 1) (u * v) = 1) (h : Nat → Nat) :
    sR (k + 1) (fun j => h (md (k + 1) (c + u * j))) = sR (k + 1) h := by
  have hp : 0 < k + 1 := Nat.succ_le_succ (Nat.zero_le k)
  rw [sR_eq_sumTo, sR_eq_sumTo]
  exact LibRangePerm.perm_sumTo (k + 1) (fun j => md (k + 1) (c + u * j)) (fun j => md (k + 1) (v * (j + k * c)))
    (fun x _ => md_lt hp _) (fun x _ => md_lt hp _)
    (fun j hj => LibResSum.affine_inv k c u v huv j hj) (fun j hj => LibResSum.affine_inv' k c u v huv j hj) h

end LibDSum

#print axioms LibDSum.sR_mul
#print axioms LibDSum.sR_swap
#print axioms LibDSum.affine_sum

#print axioms LibDSum.sR_eq_sumTo
