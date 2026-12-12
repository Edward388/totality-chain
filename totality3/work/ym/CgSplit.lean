/-
  ym/CgSplit — T45, G44 (exact heat-product formula, combinatorial core): the SU(2) Clebsch–Gordan count is a
  difference of two U(1)-type indicators,
    cg(j,k,n) + [n+2 ≤ |j−k|, same parity] = [n ≤ j+k, same parity].
  With the odd extension w_{−m} = −w_m this turns c_n(A·B) into a tail sum Σ_{M ≥ n+2, M ≡ n} (w^A ⋆ w^B)(M) of a U(1)
  convolution, where heat kernels factor exactly (Gaussian completion of squares). Lean 4 core only, no axioms.
-/
import ym.Fusion
import ym.MigdalCone

namespace CgSplit

open SU2Haar Fusion

/-- parity indicator: 1 if t is even -/
def ev : Nat → Nat
  | 0 => 1
  | 1 => 0
  | t + 2 => ev t

/-- lp n t = 1 iff n ≤ t and t − n is even -/
def lp : Nat → Nat → Nat
  | 0, t => ev t
  | _ + 1, 0 => 0
  | n + 1, t + 1 => lp n t

/-- |j − k| -/
def dist : Nat → Nat → Nat
  | 0, k => k
  | j + 1, 0 => j + 1
  | j + 1, k + 1 => dist j k

theorem lp_split : ∀ n t, lp n t = dl n t + lp (n + 2) t
  | 0, 0 => rfl
  | 0, 1 => rfl
  | 0, t + 2 => by
    show ev t = 0 + lp 0 t
    rw [Nat.zero_add]; rfl
  | n + 1, 0 => rfl
  | n + 1, t + 1 => lp_split n t

theorem lp_step : ∀ n t, lp n (t + 2) = lp n t + dl n (t + 2)
  | 0, t => by show ev t = ev t + 0; rfl
  | 1, 0 => rfl
  | n + 2, 0 => by
    show lp (n + 1) 1 = 0 + dl (n + 1) 1
    show lp n 0 = 0 + dl n 0
    rw [Nat.zero_add]
    cases n with
    | zero => rfl
    | succ n => rfl
  | n + 1, t + 1 => by
    show lp n (t + 2) = lp n t + dl n (t + 2)
    exact lp_step n t

/-- **cg as a difference of U(1) indicators** -/
theorem cg_split : ∀ j k n, cg j k n + lp (n + 2) (dist j k) = lp n (j + k)
  | 0, k, n => by
    show dl k n + lp (n + 2) k = lp n (0 + k)
    rw [Nat.zero_add, lp_split n k, SU2Haar.dl_symm]
  | j + 1, 0, n => by
    show dl (j + 1) n + lp (n + 2) (j + 1) = lp n (j + 1 + 0)
    rw [Nat.add_zero, lp_split n (j + 1), SU2Haar.dl_symm]
  | j + 1, k + 1, n => by
    show (cg j k n + dl (k + j + 2) n) + lp (n + 2) (dist j k) = lp n (j + 1 + (k + 1))
    have ih := cg_split j k n
    rw [show j + 1 + (k + 1) = j + k + 2 by lib_nat, lp_step, ← ih, show k + j + 2 = j + k + 2 by lib_nat,
      SU2Haar.dl_symm (j + k + 2) n]
    generalize cg j k n = a; generalize dl n (j + k + 2) = b; generalize lp (n + 2) (dist j k) = c
    lib_nat

/-- completing the square for a pair: (j+k)² = |j−k|² + 4jk -/
theorem sq_split : ∀ j k, (j + k) * (j + k) = dist j k * dist j k + 4 * (j * k)
  | 0, k => by show (0 + k) * (0 + k) = k * k + 4 * (0 * k); rw [Nat.zero_add, Nat.zero_mul, Nat.mul_zero, Nat.add_zero]
  | j + 1, 0 => rfl
  | j + 1, k + 1 => by
    show (j + 1 + (k + 1)) * (j + 1 + (k + 1)) = dist j k * dist j k + 4 * ((j + 1) * (k + 1))
    rw [show (j + 1 + (k + 1)) * (j + 1 + (k + 1)) = (j + k) * (j + k) + 4 * (j + k) + 4 by lib_nat, sq_split j k]
    generalize dist j k * dist j k = D
    lib_nat

/-- and 2(j² + k²) = (j+k)² + |j−k|² -/
theorem sq_sum : ∀ j k, 2 * (j * j + k * k) = (j + k) * (j + k) + dist j k * dist j k
  | 0, k => by show 2 * (0 * 0 + k * k) = (0 + k) * (0 + k) + k * k; rw [Nat.zero_add]; lib_nat
  | j + 1, 0 => by show 2 * ((j + 1) * (j + 1) + 0 * 0) = (j + 1 + 0) * (j + 1 + 0) + (j + 1) * (j + 1); rw [Nat.add_zero]; lib_nat
  | j + 1, k + 1 => by
    show 2 * ((j + 1) * (j + 1) + (k + 1) * (k + 1)) = (j + 1 + (k + 1)) * (j + 1 + (k + 1)) + dist j k * dist j k
    have ih := sq_sum j k
    rw [show 2 * ((j + 1) * (j + 1) + (k + 1) * (k + 1)) = 2 * (j * j + k * k) + 4 * (j + k) + 4 by lib_nat, ih,
      show (j + 1 + (k + 1)) * (j + 1 + (k + 1)) = (j + k) * (j + k) + 4 * (j + k) + 4 by lib_nat]
    generalize dist j k * dist j k = D; generalize (j + k) * (j + k) = S; generalize 4 * (j + k) = T
    lib_nat

/-- cg(j,k,0) = δ(j,k) -/
theorem cg_zero : ∀ j k, cg j k 0 = dl j k
  | 0, k => SU2Haar.dl_symm k 0
  | j + 1, 0 => rfl
  | j + 1, k + 1 => by
    show cg j k 0 + dl (k + j + 2) 0 = dl j k
    rw [cg_zero j k]; rfl

/-- cg(j,k,1) = δ(k, j+1) + δ(k+1, j) -/
theorem cg_one : ∀ j k, cg j k 1 = dl k (j + 1) + dl (k + 1) j
  | 0, 0 => rfl
  | 0, k + 1 => by
    show dl (k + 1) 1 = dl (k + 1) 1 + dl (k + 2) 0
    rfl
  | j + 1, 0 => by
    show dl (j + 1) 1 = dl 0 (j + 2) + dl 1 (j + 1)
    show dl (j + 1) 1 = 0 + dl 0 j
    rw [Nat.zero_add]
    cases j with
    | zero => rfl
    | succ j => rfl
  | j + 1, k + 1 => by
    show cg j k 1 + dl (k + j + 2) 1 = dl k (j + 1) + dl (k + 1) j
    rw [cg_one j k]
    show dl k (j + 1) + dl (k + 1) j + dl (k + j + 1) 0 = _
    rw [show k + j + 1 = (k + j) + 1 from rfl]
    rfl

section Ring
open YMChain LinkIntegral SU2Char MigdalCone
variable {R : Type} (K : DetChain.CRing R)

/-- **ring form**: c_n(A·B) + Σ A_j B_k [n+2 ≤ |j−k|] = Σ A_j B_k [n ≤ j+k] (same parity) -/
theorem cgc_split (a b : List R) (n : Nat) :
    K.add (cgc K a b n) (dot K 0 a (fun j => dot K 0 b (fun k => cN K (lp (n + 2) (dist j k)))))
      = dot K 0 a (fun j => dot K 0 b (fun k => cN K (lp n (j + k)))) := by
  show K.add (dot K 0 a (fun j => dot K 0 b (fun k => cN K (cg j k n))))
      (dot K 0 a (fun j => dot K 0 b (fun k => cN K (lp (n + 2) (dist j k))))) = _
  rw [← dot_fadd]
  apply dot_ext
  intro j
  rw [← dot_fadd]
  apply dot_ext
  intro k
  rw [← cN_add, cg_split]
end Ring

end CgSplit

#print axioms CgSplit.lp_split
#print axioms CgSplit.lp_step
#print axioms CgSplit.cg_split
#print axioms CgSplit.cgc_split
#print axioms CgSplit.sq_split
#print axioms CgSplit.sq_sum
#print axioms CgSplit.cg_zero
#print axioms CgSplit.cg_one
