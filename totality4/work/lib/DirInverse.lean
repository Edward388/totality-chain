/-
  lib/DirInverse.lean — T46 shared library, cycle 775 (G696): the local-factor polynomials give the Dirichlet inverse (global version of L(A)·L(A)⁻¹ = 1).

    ed n           [n = 1];  ed_mult (multiplicative), ed_pow (ed(p^k) = δ_{k0})
    inv_euler      A_p for each prime: a_A(p^k) = [X^k]det(I − X·ιA_p)⁻¹, μ_A(p^k) = (−1)^k c_k(A_p), both multiplicative
                   ⇒ a_A ⋆ μ_A = ed  (all n > 0)
  Lean 4 core only, no axioms.
-/
import lib.MultUnique

namespace LibDirInverse
open DetChain LibRing LibNewton LibCvAlg LibTPoly LibTPInv LibTPDirichlet LibPrimePow

variable {R : Type} (K : CRing R)

def ed (n : Nat) : R := cond (Nat.beq n 1) K.one K.zero

theorem ed_big (n : Nat) (h : 2 ≤ n) : ed K n = K.zero := by
  show cond (Nat.beq n 1) _ _ = _
  rw [LibCharDiagz.beq_ne n 1 (fun e => by rw [e] at h; exact absurd h (by decide))]; rfl

theorem ed_mult : LibDirConv.Mult K (ed K) := by
  intro a b ha hb _
  cases Nat.lt_or_ge a 2 with
  | inl ha2 =>
    have h1 : a = 1 := Nat.le_antisymm (Nat.le_of_lt_succ ha2) ha
    subst h1
    show ed K (1 * b) = K.mul (cond (Nat.beq 1 1) K.one K.zero) (ed K b)
    rw [Nat.one_mul]; show _ = K.mul K.one _; generalize ed K b = x; lib_ring
  | inr ha2 =>
    have hab : 2 ≤ a * b := Nat.le_trans ha2 (by
      have := Nat.mul_le_mul_left a hb; rw [Nat.mul_one] at this; exact this)
    rw [ed_big K _ hab, ed_big K a ha2]; generalize ed K b = x; lib_ring

theorem ed_pow {p : Nat} (hp : Prime p) : ∀ k, ed K (p ^ k) = dl K K.one k
  | 0 => rfl
  | k + 1 => by
    have hp0 : 0 < p := Nat.lt_trans Nat.zero_lt_one hp.1
    have h2 : 2 ≤ p ^ (k + 1) := by
      show 2 ≤ p ^ k * p
      have h1 : 1 ≤ p ^ k := LibMobiusPow.pw_pos hp0 k
      have := Nat.mul_le_mul_right p h1
      rw [Nat.one_mul] at this; exact Nat.le_trans hp.1 this
    exact ed_big K _ h2

/-- **a_A ⋆ μ_A = δ (global).** -/
theorem inv_euler (n : Nat) (Ap : Nat → Nat → Nat → R) (f μ : Nat → R)
    (hf : LibDirConv.Mult K f) (hμ : LibDirConv.Mult K μ)
    (hfl : ∀ p j N, Prime p → j ≤ N → f (p ^ j) = coeff K N (tinv K N (Dm K N n (Ap p))) j)
    (hμl : ∀ p j, Prime p → μ (p ^ j) = K.mul (LibDet.sg K j) (LibCharPolyC.c K j n (Ap p))) :
    ∀ x, 0 < x → LibDirConv.dconv K f μ x = ed K x := fun x hx =>
  LibMultUnique.mult_unique K _ (ed K) (LibDirConv.dconv_mult K f μ hf hμ) (ed_mult K)
    (fun p k hp => by
      rw [LibDirConvPow.dconv_pow K hp, ed_pow K hp k,
        LibTraceDet.cv_congr_le K k _ (coeff K k (tinv K k (Dm K k n (Ap p)))) _
          (fun j => K.mul (LibDet.sg K j) (LibCharPolyC.c K j n (Ap p))) (fun i hi => hfl p i k hp hi) (fun j _ => hμl p j hp),
        cv_comm]
      exact hecke_rec K k n k (Nat.le_refl k) (Ap p)) x x (Nat.le_refl x) hx

end LibDirInverse

#print axioms LibDirInverse.ed_mult
#print axioms LibDirInverse.inv_euler

#print axioms LibDirInverse.ed_big
#print axioms LibDirInverse.ed_pow
