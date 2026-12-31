/-
  lib/ResidueSum.lean — T46 shared library, cycle 82: sum of residues of an arithmetic progression (general proof step for agent2 HODGE_LOG cycle 85).

    md_split            r < q ⇒ (qY + r) mod dq = r + q·(Y mod d)
    affine_perm         if u v ≡ 1 (mod d), then j ↦ (c + u j) mod d is a permutation of {0..d−1} (inverse j ↦ v(j + (d−1)c) mod d)
    sum_affine          Σ_{j<d} (c + u j) mod d = Σ_{j<d} j
    residue_sum         Σ_{k<d} (x + u k q) mod dq = d·(x mod q) + q·Σ_{j<d} j        (u invertible mod d)
    residue_sum2        the form 2·(above sum) = 2d·(x mod q) + q·d·(d − 1) via sumTo_id
  HODGE's Σ_k ⟨t(a + k m/d)⟩_m = d·⟨ta⟩_{m/d} + m(d − 1)/2 is the case m = dq, x = ta, u = t (gcd(t, d) = 1).

  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.RangePerm
import lib.ModN

namespace LibResSum
open LibMod

theorem lt_mul_of {q d r B : Nat} (hr : r < q) (hB : B < d) : r + q * B < d * q := by
  have h1 : r + q * B < q + q * B := Nat.add_lt_add_right hr _
  have h2 : q + q * B = q * (B + 1) := by lib_nat
  have h3 : q * (B + 1) ≤ q * d := Nat.mul_le_mul_left q hB
  rw [show d * q = q * d by lib_nat]
  exact Nat.lt_of_lt_of_le h1 (h2 ▸ h3)

/-- **(qY + r) mod dq = r + q (Y mod d).** -/
theorem md_split {q d r : Nat} (hd : 0 < d) (hr : r < q) (Y : Nat) :
    md (d * q) (q * Y + r) = r + q * md d Y := by
  have hB := md_lt hd Y
  have hY := spec d Y
  generalize md d Y = B at hB hY ⊢
  generalize dv d Y = A at hY
  subst hY
  exact (md_unique (lt_mul_of hr hB) (by lib_nat : q * (d * A + B) + r = d * q * A + (r + q * B))).1

variable (k : Nat)

/-- d = k + 1. -/
theorem affine_inv (c u v : Nat) (huv : md (k + 1) (u * v) = 1) (j : Nat) (hj : j < k + 1) :
    md (k + 1) (c + u * md (k + 1) (v * (j + k * c))) = j := by
  have hp : 0 < k + 1 := Nat.succ_le_succ (Nat.zero_le k)
  rw [← md_add_r hp, md_mul_r hp, md_add_r hp,
    show c + u * (v * (j + k * c)) = c + (u * v) * (j + k * c) by lib_nat,
    ← md_add_r hp, ← md_mul_l hp, huv, md_add_r hp,
    show c + 1 * (j + k * c) = j + (k + 1) * c by lib_nat, md_add_mul hp, md_of_lt hp hj]

theorem affine_inv' (c u v : Nat) (huv : md (k + 1) (u * v) = 1) (j : Nat) (hj : j < k + 1) :
    md (k + 1) (v * (md (k + 1) (c + u * j) + k * c)) = j := by
  have hp : 0 < k + 1 := Nat.succ_le_succ (Nat.zero_le k)
  rw [← md_mul_r hp v (md (k + 1) (c + u * j) + k * c), md_add_l hp, md_mul_r hp,
    show v * (c + u * j + k * c) = (u * v) * j + (k + 1) * (v * c) by lib_nat, md_add_mul hp,
    ← md_mul_l hp, huv, show 1 * j = j by lib_nat, md_of_lt hp hj]

/-- **Sum over an affine permutation.** -/
theorem sum_affine (c u v : Nat) (huv : md (k + 1) (u * v) = 1) :
    FrobChain.sumTo (k + 1) (fun j => md (k + 1) (c + u * j)) = FrobChain.sumTo (k + 1) (fun j => j) := by
  have hp : 0 < k + 1 := Nat.succ_le_succ (Nat.zero_le k)
  exact LibRangePerm.perm_sumTo (k + 1) (fun j => md (k + 1) (c + u * j)) (fun j => md (k + 1) (v * (j + k * c)))
    (fun x _ => md_lt hp _) (fun x _ => md_lt hp _)
    (fun j hj => affine_inv k c u v huv j hj) (fun j hj => affine_inv' k c u v huv j hj) (fun j => j)

theorem sumTo_lin (r q : Nat) (g : Nat → Nat) : ∀ n,
    FrobChain.sumTo n (fun j => r + q * g j) = n * r + q * FrobChain.sumTo n g
  | 0 => by show 0 = 0 * r + q * 0; lib_nat
  | n + 1 => by
    show FrobChain.sumTo n (fun j => r + q * g j) + (r + q * g n) = (n + 1) * r + q * (FrobChain.sumTo n g + g n)
    rw [sumTo_lin r q g n]; lib_nat

theorem sumTo_ext (f g : Nat → Nat) (h : ∀ j, f j = g j) : ∀ n, FrobChain.sumTo n f = FrobChain.sumTo n g
  | 0 => rfl
  | n + 1 => by
    show FrobChain.sumTo n f + f n = FrobChain.sumTo n g + g n
    rw [sumTo_ext f g h n, h n]

/-- The form 2·Σ_{j<n} j = n(n − 1): 2·Σ_{j<n+1} j = (n+1)·n. -/
theorem sumTo_id : ∀ n, 2 * FrobChain.sumTo (n + 1) (fun j => j) = (n + 1) * n
  | 0 => rfl
  | n + 1 => by
    show 2 * (FrobChain.sumTo (n + 1) (fun j => j) + (n + 1)) = (n + 1 + 1) * (n + 1)
    rw [show 2 * (FrobChain.sumTo (n + 1) (fun j => j) + (n + 1)) = 2 * FrobChain.sumTo (n + 1) (fun j => j) + 2 * (n + 1)
      by lib_nat, sumTo_id n]; lib_nat

/-- **Sum of residues of an arithmetic progression.** d = k + 1, q > 0, u v ≡ 1 (mod d):
    Σ_{j<d} (x + u j q) mod dq = d·(x mod q) + q·Σ_{j<d} j. -/
theorem residue_sum (q x u v : Nat) (hq : 0 < q) (huv : md (k + 1) (u * v) = 1) :
    FrobChain.sumTo (k + 1) (fun j => md ((k + 1) * q) (x + u * j * q))
      = (k + 1) * md q x + q * FrobChain.sumTo (k + 1) (fun j => j) := by
  have hp : 0 < k + 1 := Nat.succ_le_succ (Nat.zero_le k)
  have hx := spec q x
  have hr := md_lt hq x
  rw [sumTo_ext _ (fun j => md q x + q * md (k + 1) (dv q x + u * j)) (fun j => by
    rw [← md_split hp hr]
    show md ((k + 1) * q) (x + u * j * q) = md ((k + 1) * q) (q * (dv q x + u * j) + md q x)
    conv => lhs; rw [hx]
    rw [show q * dv q x + md q x + u * j * q = q * (dv q x + u * j) + md q x by lib_nat]),
    sumTo_lin, sum_affine k (dv q x) u v huv]

/-- Test: d = 3, q = 4, x = 5, u = 2 (2·2 ≡ 1 mod 3): (5 + 8j) mod 12 = 5, 1, 9 with sum 15 = 3·1 + 4·3. -/
example : FrobChain.sumTo 3 (fun j => md 12 (5 + 2 * j * 4)) = 15 := by decide

end LibResSum

#print axioms LibResSum.md_split
#print axioms LibResSum.sum_affine
#print axioms LibResSum.sumTo_id
#print axioms LibResSum.residue_sum

#print axioms LibResSum.lt_mul_of
#print axioms LibResSum.affine_inv
#print axioms LibResSum.affine_inv'
#print axioms LibResSum.sumTo_lin
#print axioms LibResSum.sumTo_ext
