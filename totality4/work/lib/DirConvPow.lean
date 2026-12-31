/-
  lib/DirConvPow.lean — T46 shared library, cycle 772 (G691): Dirichlet convolution at prime powers = convolution of local coefficients.

    pw_add          p^(j+i) = p^j·p^i
    cof_pow         j ≤ k ⇒ p^k / p^j = p^(k−j)
    divs_pow_sum    Σ_{d∣p^k} F(d) = Σ_{j≤k} F(p^j)        (p prime)
    cv_as_sum       (f ∗ g)_k = Σ_{j≤k} f_j g_{k−j}
    dconv_pow       (f ⋆ g)(p^k) = (f(p^·) ∗ g(p^·))_k     — product of Euler factors
  Lean 4 core only, no axioms.
-/
import lib.DirConv
import lib.MobiusPow

namespace LibDirConvPow
open DetChain LibRing LibSum LibDivs LibDivSum LibNewton

variable {R : Type} (K : CRing R)

theorem pw_add (p j : Nat) : ∀ i, p ^ (j + i) = p ^ j * p ^ i
  | 0 => by show p ^ j = p ^ j * 1; lib_nat
  | i + 1 => by
    show p ^ (j + i) * p = p ^ j * (p ^ i * p)
    rw [pw_add p j i]; lib_nat

theorem cof_pow {p : Nat} (hp : 0 < p) {j k : Nat} (h : j ≤ k) : cof (p ^ k) (p ^ j) = p ^ (k - j) := by
  obtain ⟨i, hk⟩ := LibNatSub.le_ex h
  subst hk
  rw [LibNatSub.add_sub_l]
  have hj := LibMobiusPow.pw_pos hp j
  apply Nat.eq_of_mul_eq_mul_left hj
  rw [cof_spec hj ⟨p ^ i, pw_add p j i⟩, pw_add p j i]

theorem divs_pow_sum {p : Nat} (hp : LibPrimePow.Prime p) (F : Nat → R) : ∀ k,
    sum (toSemi K) F (divs (p ^ k)) = sum (toSemi K) (fun j => F (p ^ j)) (rng (k + 1))
  | 0 => by
    have h1 : divs (p ^ 0) = [1] := by show divs 1 = [1]; decide
    rw [h1]; rfl
  | k + 1 => by
    rw [LibMobiusPow.sum_divs_pow K hp k F, divs_pow_sum hp F k, sum_rng_succ (toSemi K) (fun j => F (p ^ j)) (k + 1)]
    exact K.add_comm _ _

theorem cv_as_sum : ∀ (k : Nat) (f g : Nat → R), cv K f g k = sum (toSemi K) (fun j => K.mul (f j) (g (k - j))) (rng (k + 1))
  | 0, f, g => by show K.mul (f 0) (g 0) = K.add (K.mul (f 0) (g 0)) K.zero; generalize K.mul (f 0) (g 0) = a; lib_ring
  | k + 1, f, g => by
    rw [LibDetKernel.sum_split0 K (k + 1)]
    show K.add (K.mul (f 0) (g (k + 1))) (cv K (fun i => f (i + 1)) g k) = _
    rw [cv_as_sum k (fun i => f (i + 1)) g]
    exact congrArg (K.add _) (sum_ext (toSemi K) _ _ (fun i => by
      show K.mul (f (i + 1)) (g (k - i)) = K.mul (f (i + 1)) (g (k + 1 - (i + 1))); rw [Nat.succ_sub_succ]) _)

/-- **(f ⋆ g)(p^k) = Σ_{j≤k} f(p^j) g(p^{k−j}).** -/
theorem dconv_pow {p : Nat} (hp : LibPrimePow.Prime p) (f g : Nat → R) (k : Nat) :
    LibDirConv.dconv K f g (p ^ k) = cv K (fun j => f (p ^ j)) (fun j => g (p ^ j)) k := by
  have hp0 : 0 < p := Nat.lt_trans Nat.zero_lt_one hp.1
  unfold LibDirConv.dconv
  rw [divs_pow_sum K hp _ k, cv_as_sum]
  apply sum_ext_mem (toSemi K); intro j hj
  show K.mul (f (p ^ j)) (g (cof (p ^ k) (p ^ j))) = K.mul (f (p ^ j)) (g (p ^ (k - j)))
  rw [cof_pow hp0 (Nat.le_of_lt_succ (LibBinom.mem_rng hj))]

end LibDirConvPow

#print axioms LibDirConvPow.divs_pow_sum
#print axioms LibDirConvPow.cv_as_sum
#print axioms LibDirConvPow.dconv_pow

#print axioms LibDirConvPow.pw_add
#print axioms LibDirConvPow.cof_pow
