/-
  lib/Matrix.lean — T46 shared library, cycle 109: matrices (any commutative semiring — path counting over ℕ, linear algebra over a ring).

  An n × n matrix is a function Nat → Nat → R (only the first n rows and columns are used). With LibSum.sum:
    mmul n A B, mvec n A v, ident, trans, trace n A, mpow n A k
    mmul_assoc        (AB)C = A(BC)
    mmul_ident_l/r    I A = A, A I = A   (i, j < n)
    mvec_mmul         (AB)v = A(Bv)
    trace_comm        tr(AB) = tr(BA)
    mmul_add_r/l      distributivity
    mpow_add          A^(a+b) = A^a A^b
    trans_mmul        (AB)ᵀ = BᵀAᵀ
  (totality3 "counting via an incidence matrix — needs a matrix type", "transfer matrix — needs Perron vector",
   ρ(gh)_ij = Σ_k ρ(g)_ik ρ(h)_kj of agent1 YM.)

  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.LegSum

namespace LibMat
open LibSemi LibSum LibLegSum

variable {R : Type} (K : CSemi R) (n : Nat)

def Mat (R : Type) := Nat → Nat → R

def mmul (A B : Mat R) : Mat R := fun i j => sum K (fun k => K.mul (A i k) (B k j)) (rng n)
def mvec (A : Mat R) (v : Nat → R) : Nat → R := fun i => sum K (fun k => K.mul (A i k) (v k)) (rng n)
def ident : Mat R := fun i j => indK K (decide (i = j))
def madd (A B : Mat R) : Mat R := fun i j => K.add (A i j) (B i j)
def trans (A : Mat R) : Mat R := fun i j => A j i
def trace (A : Mat R) : R := sum K (fun i => A i i) (rng n)

def mpow (A : Mat R) : Nat → Mat R
  | 0 => ident K
  | k + 1 => mmul K n (mpow A k) A

theorem mmul_assoc (A B C : Mat R) (i j : Nat) :
    mmul K n (mmul K n A B) C i j = mmul K n A (mmul K n B C) i j := by
  unfold mmul
  -- Σ_l (Σ_k A_ik B_kl) C_lj = Σ_k A_ik (Σ_l B_kl C_lj)
  rw [sum_ext K _ (fun l => sum K (fun k => K.mul (A i k) (K.mul (B k l) (C l j))) (rng n)) (fun l => by
    rw [sum_mul K (C l j)]
    apply sum_ext K; intro k
    show K.mul (K.mul (A i k) (B k l)) (C l j) = K.mul (A i k) (K.mul (B k l) (C l j))
    exact K.mul_assoc _ _ _)]
  rw [sum_swap]
  apply sum_ext K; intro k
  rw [mul_sum]

theorem mvec_mmul (A B : Mat R) (v : Nat → R) (i : Nat) :
    mvec K n (mmul K n A B) v i = mvec K n A (mvec K n B v) i := by
  unfold mvec mmul
  rw [sum_ext K _ (fun l => sum K (fun k => K.mul (A i k) (K.mul (B k l) (v l))) (rng n)) (fun l => by
    rw [sum_mul K (v l)]
    apply sum_ext K; intro k
    exact K.mul_assoc _ _ _)]
  rw [sum_swap]
  apply sum_ext K; intro k
  rw [mul_sum]

theorem trace_comm (A B : Mat R) : trace K n (mmul K n A B) = trace K n (mmul K n B A) := by
  unfold trace mmul
  rw [sum_swap]
  apply sum_ext K; intro k
  apply sum_ext K; intro i
  exact K.mul_comm _ _

theorem mmul_ident_l (A : Mat R) {i : Nat} (hi : i < n) (j : Nat) : mmul K n (ident K) A i j = A i j := by
  unfold mmul ident
  rw [sum_ext K _ (fun k => K.mul (indK K (decide (k = i))) (A k j)) (fun k => by
    rw [LibGS.decide_congr (p := i = k) (q := k = i) (fun e => e.symm) (fun e => e.symm)])]
  exact pickK K (rng n) i (onehot_rng K i n hi) (fun k => A k j)

theorem mmul_ident_r (A : Mat R) (i : Nat) {j : Nat} (hj : j < n) : mmul K n A (ident K) i j = A i j := by
  unfold mmul ident
  rw [sum_ext K _ (fun k => K.mul (indK K (decide (k = j))) (A i k)) (fun k => K.mul_comm _ _)]
  exact pickK K (rng n) j (onehot_rng K j n hj) (fun k => A i k)

theorem mmul_add_r (A B C : Mat R) (i j : Nat) :
    mmul K n A (madd K B C) i j = K.add (mmul K n A B i j) (mmul K n A C i j) := by
  unfold mmul madd
  rw [← sum_add]
  apply sum_ext K; intro k
  exact K.distrib _ _ _

theorem trans_mmul (A B : Mat R) (i j : Nat) :
    trans (mmul K n A B) i j = mmul K n (trans B) (trans A) i j := by
  unfold trans mmul
  apply sum_ext K; intro k
  exact K.mul_comm _ _

theorem mpow_add (A : Mat R) (a : Nat) : ∀ b, ∀ i j, i < n → j < n →
    mpow K n A (a + b) i j = mmul K n (mpow K n A a) (mpow K n A b) i j
  | 0, i, j, _, hj => by
    show mpow K n A a i j = mmul K n (mpow K n A a) (ident K) i j
    rw [mmul_ident_r K n _ i hj]
  | b + 1, i, j, hi, hj => by
    show mmul K n (mpow K n A (a + b)) A i j = mmul K n (mpow K n A a) (mmul K n (mpow K n A b) A) i j
    rw [← mmul_assoc]
    unfold mmul
    apply sum_ext_mem K; intro k hk
    rw [mpow_add A a b i k hi (LibBinom.mem_rng hk)]
    rfl

end LibMat

/-- Test (ℕ): the (0,0) entry of the 5th power of the path matrix [[0,1],[1,1]] = Fibonacci 3. -/
example : LibMat.mpow LibSemi.natS 2 (fun i j => if i = 0 ∧ j = 0 then 0 else 1) 5 0 0 = 3 := by decide

#print axioms LibMat.mmul_assoc
#print axioms LibMat.trace_comm
#print axioms LibMat.mmul_ident_l
#print axioms LibMat.mpow_add

#print axioms LibMat.mvec_mmul
#print axioms LibMat.mmul_ident_r
#print axioms LibMat.mmul_add_r
#print axioms LibMat.trans_mmul
