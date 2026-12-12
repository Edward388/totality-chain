/-
  bsd/CubeCount.lean — T39 cycle 68: #E(F_p) = p + 1 for y² = x³ + D at every prime p ≡ 5 (mod 6), every D.

  Lean 4 core plus bsd/CubeRoot (cube_count). Swap the double sum and count, for each y, the unique cube
  root of y² − D:
    sum_swap     Σ_x Σ_y f = Σ_y Σ_x f
    shift_iff    y² ≡ x³ + D  ⇔  x³ ≡ y² + (p − 1)D
    nE_cm3       #{(x, y) : y² = x³ + D} + 1 = p + 1      (a_p = 0; CM by Z[ζ₃], e.g. 27a, 36a, 108a, 243b)
-/
import bsd.CubeRoot
import lib.Semi

namespace CubeCount
open FTAChain FrobChain QRChain ESChain CubeRoot

theorem sum_swap (m : Nat) (f : Nat → Nat → Nat) : ∀ n,
    sumTo n (fun x => sumTo m (fun y => f x y)) = sumTo m (fun y => sumTo n (fun x => f x y))
  | 0 => (sum_zero m _ (fun _ _ => rfl)).symm
  | n + 1 => by
    show sumTo n (fun x => sumTo m (fun y => f x y)) + sumTo m (fun y => f n y)
      = sumTo m (fun y => sumTo n (fun x => f x y) + f n y)
    rw [sum_swap m f n, sum_add]

theorem shift_iff (m' D a b : Nat) :
    rem (m' + 1) b = rem (m' + 1) (a + D) ↔ rem (m' + 1) a = rem (m' + 1) (b + m' * D) := by
  constructor
  · intro e
    have k := rem_add_congr m' _ _ (m' * D) e
    rw [k, show a + D + m' * D = D * (m' + 1) + a by lib_nat]
    exact (rem_add_mul m' a D).symm
  · intro e
    have k := rem_add_congr m' _ _ D e
    rw [k, show b + m' * D + D = D * (m' + 1) + b by lib_nat]
    exact (rem_add_mul m' b D).symm

def affC (p D : Nat) : Nat :=
  sumTo p (fun x => sumTo p (fun y => b2n (Nat.beq (rem p (y * y)) (rem p (x * x * x + D)))))

/-- **a_p = 0 for y² = x³ + D**, p ≡ 5 (mod 6). -/
theorem nE_cm3 (j D : Nat) (hp : Pr ((3 * j + 2) + (3 * j + 2) + 1)) :
    affC ((3 * j + 2) + (3 * j + 2) + 1) D + 1 = ((3 * j + 2) + (3 * j + 2) + 1) + 1 := by
  let h := 3 * j + 2
  show affC (h + h + 1) D + 1 = h + h + 1 + 1
  unfold affC
  rw [sum_swap]
  have e : sumTo (h + h + 1) (fun y => sumTo (h + h + 1) (fun x =>
      b2n (Nat.beq (rem (h + h + 1) (y * y)) (rem (h + h + 1) (x * x * x + D)))))
      = sumTo (h + h + 1) (fun _ => 1) := by
    apply sum_ext; intro y _
    refine Eq.trans ?_ (cube_count j (y * y + (h + h) * D) hp)
    apply sum_ext; intro x _
    rw [b2n_beq, b2n_beq]
    exact ite_iff (shift_iff (h + h) D (x * x * x) (y * y))
  rw [e, sum_const1]

end CubeCount

#print axioms CubeCount.sum_swap
#print axioms CubeCount.shift_iff
#print axioms CubeCount.nE_cm3
