/-
  T330 piece 2504. found/Pnp2504 -- W37 tool (b), step 7: the MOD_q target for the square bound (4's rotation 301).
  Walls avoided: as Pnp2466-2467 (B6/W38, W39, W8); the target is MOD_q, not IP, so W47 does not apply.
  modT q n c is the F_3 table of [c + |x| != 0 mod q] on n bits. If the pointwise square of a sum of s characters
  equals it (this is what a MOD_6 o MOD_2 formula for MOD_q gives once its mod-2 part vanishes, by Fermat's rule
  g^2 = [g != 0]), then the Walsh support of the MOD_q table is at most s^2 (mod_sq). The support depends on the
  table alone, so any count of it for fixed n is a size lower bound (mod_lower).
    * mbit, modT, mod_sq, mod_lower, mod5_10 (467 nonzero coefficients for q = 5, n = 10), mod5_10_lower.
  CIC dependence: none.
-/
import found.Pnp2467
namespace Found.Pnp2504
set_option autoImplicit false
open Found.Pnp2466
open Found.Pnp2466.Z3
open Found.Pnp2467 (tmul sq_bound)

/-- [c != 0 mod q] as an F_3 value. -/
def mbit (q c : Nat) : Z3 := cond (Nat.beq (c % q) 0) a0 a1

/-- The table of [c + |x| != 0 mod q]; the first coordinate splits it into x_0 = 0 and x_0 = 1. -/
def modT (q : Nat) : (n : Nat) -> Nat -> Tab n
  | 0, c => mbit q c
  | n + 1, c => (modT q n c, modT q n (c + 1))

/-- **If the square of a sum of s characters is the MOD_q table, its Walsh support is at most s^2.** -/
theorem mod_sq (q n c : Nat) (L : List (Prod Z3 (Nat -> Bool)))
    (h : tmul n (sumChi n L) (sumChi n L) = modT q n c) :
    nz n (W n (modT q n c)) <= L.length * L.length := by
  rw [← h]; exact sq_bound n L

/-- **A lower bound N on the Walsh support of the MOD_q table forces N <= s^2.** -/
theorem mod_lower (q n c N : Nat) (hN : N <= nz n (W n (modT q n c))) (L : List (Prod Z3 (Nat -> Bool)))
    (h : tmul n (sumChi n L) (sumChi n L) = modT q n c) : N <= L.length * L.length :=
  Nat.le_trans hN (mod_sq q n c L h)

/-- Count for q = 5, n = 10, computed by the kernel. -/
theorem mod5_10 : nz 10 (W 10 (modT 5 10 0)) = 467 := rfl

/-- **A MOD_6 o MOD_2 square certificate for MOD_5 on 10 bits needs 22 <= s.** -/
theorem mod5_10_lower (L : List (Prod Z3 (Nat -> Bool)))
    (h : tmul 10 (sumChi 10 L) (sumChi 10 L) = modT 5 10 0) : 467 <= L.length * L.length :=
  mod_lower 5 10 0 467 (Nat.le_of_eq mod5_10.symm) L h

end Found.Pnp2504

#print axioms Found.Pnp2504.mod_sq
#print axioms Found.Pnp2504.mod_lower
#print axioms Found.Pnp2504.mod5_10
#print axioms Found.Pnp2504.mod5_10_lower
