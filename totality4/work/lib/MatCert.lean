/-
  lib/MatCert.lean — T46 shared library, cycle 111: matrix certificates — zero kernel via a left inverse (computational check + proof).

    mvec_ident          (I v)_i = v_i   (i < n)
    inj_of_left_inv     N M = I (i, j < n) and M x = 0 ⇒ x = 0      (any commutative semiring)
    allB n p, allB_spec Bool check over all i < n in range, and its soundness
    leftInvB, leftInvB_sound   Bool check of N M = I (when equality is decidable)
    test: a 3×3 matrix over 𝔽₂ (znR 1) and its left inverse checked by decide
  (agent2 BSD cycle 115: ran 𝔽₂ Gaussian elimination for Selmer computations by rfl, but there is no proof that "computed rank = zero kernel" — checking the left
   inverse that elimination also produces gives the theorem that the kernel is 0.)

  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.Matrix
import lib.ModN
import lib.EulerCrit

namespace LibMatCert
open LibSemi LibSum LibLegSum LibMat

variable {R : Type} (K : CSemi R) (n : Nat)

theorem mvec_ident (v : Nat → R) {i : Nat} (hi : i < n) : mvec K n (ident K) v i = v i := by
  unfold mvec ident
  rw [sum_ext K _ (fun k => K.mul (indK K (decide (k = i))) (v k)) (fun k => by
    rw [LibGS.decide_congr (p := i = k) (q := k = i) (fun e => e.symm) (fun e => e.symm)])]
  exact pickK K (rng n) i (onehot_rng K i n hi) v

/-- **A left inverse implies zero kernel.** -/
theorem inj_of_left_inv (N M : Mat R) (hNM : ∀ i j, i < n → j < n → mmul K n N M i j = ident K i j)
    (x : Nat → R) (hx : ∀ i, i < n → mvec K n M x i = K.zero) : ∀ i, i < n → x i = K.zero := by
  intro i hi
  rw [← mvec_ident K n x hi]
  have e1 : mvec K n (ident K) x i = mvec K n (mmul K n N M) x i := by
    unfold mvec
    apply sum_ext_mem K; intro k hk
    rw [hNM i k hi (LibBinom.mem_rng hk)]
  rw [e1, mvec_mmul]
  unfold mvec
  rw [sum_ext_mem K _ (fun _ => K.zero) (rng n) (fun k hk => by
    show K.mul (N i k) (mvec K n M x k) = K.zero
    rw [hx k (LibBinom.mem_rng hk)]; exact mul_zero' K _)]
  exact sum_zero K _

/-- p i for all i < n. -/
def allB (p : Nat → Bool) : Nat → Bool
  | 0 => true
  | n + 1 => cond (p n) (allB p n) false

theorem allB_spec (p : Nat → Bool) : ∀ n, allB p n = true → ∀ i, i < n → p i = true
  | 0, _, i, hi => absurd hi (Nat.not_lt_zero i)
  | n + 1, h, i, hi => by
    unfold allB at h
    cases hp : p n with
    | false => rw [hp] at h; exact Bool.noConfusion h
    | true =>
      rw [hp] at h
      cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with
      | inl hl => exact allB_spec p n h i hl
      | inr he => rw [he]; exact hp

variable [DecidableEq R]

def leftInvB (N M : Mat R) : Bool :=
  allB (fun i => allB (fun j => decide (mmul K n N M i j = ident K i j)) n) n

theorem leftInvB_sound (N M : Mat R) (h : leftInvB K n N M = true) :
    ∀ i j, i < n → j < n → mmul K n N M i j = ident K i j := fun i j hi hj =>
  of_decide_eq_true (allB_spec _ n (allB_spec _ n h i hi) j hj)

end LibMatCert

section test
open LibMat LibMatCert LibMod
/-- Matrix over 𝔽₂ M = [[1,1,0],[0,1,1],[0,0,1]], left inverse N = [[1,1,1],[0,1,1],[0,0,1]]. -/
def F2 : LibSemi.CSemi (ZN 1) := LibSum.toSemi (znR 1)
def Mt : Mat (ZN 1) := fun i j => mk 1 (if (i = 0 ∧ j ≤ 1) ∨ (i = 1 ∧ 1 ≤ j ∧ j ≤ 2) ∨ (i = 2 ∧ j = 2) then 1 else 0)
def Nt : Mat (ZN 1) := fun i j => mk 1 (if i ≤ j ∧ j ≤ 2 then 1 else 0)
instance : DecidableEq (ZN 1) := LibEulerCrit.decZN 1
example : leftInvB F2 3 Nt Mt = true := by decide
end test

#print axioms LibMatCert.mvec_ident
#print axioms LibMatCert.inj_of_left_inv
#print axioms LibMatCert.leftInvB_sound

#print axioms LibMatCert.allB_spec
