/-
  lib/EisGen.lean — T46 shared library (G1503–G1504, agent1 T51): Eisenstein series of two characters.

  χ₁, χ₂ completely multiplicative (χ(1) = 1, χ(xy) = χ(x)χ(y)), e = χ₁ ⋆ χ₂, i.e. e(n) = Σ_{d ∣ n} χ₁(d)χ₂(n/d).
    H x y r        Σ_{i+j=r} x^i y^j  (= cv (pw x) (pw y) r)
    H_succ, H_rec  H(r+1) = x·H(r) + y^(r+1),  H(r+2) = (x+y)H(r+1) − xy·H(r)
    e_pp           e(p^r) = H(χ₁(p), χ₂(p), r)
    e_eig          e is a T_p-eigenvector with factor χ₁(p)χ₂(p) and eigenvalue χ₁(p) + χ₂(p) at every prime p
    eis_unique2    a normalized, T_p-eigen with factor χ₁(p)χ₂(p) and a(p) = χ₁(p) + χ₂(p) at every prime ⇒ a = e on n > 0
  (χ₁ = d^k, χ₂ = 1 gives σ_k; χ₁ = d·[q ∤ d] gives the level-q series; characters give E_k^(χ,ψ).)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.HeckeSigmaRel
import lib.DirCMultInv
import lib.CvAlg
import lib.HeckeUnique

namespace LibEisGen
open DetChain LibRing LibMod LibSum LibNewton LibHeckeOp LibPrimePow

variable {R : Type} (K : CRing R)

def H (x y : R) (r : Nat) : R := cv K (pw K x) (pw K y) r

theorem H_succ (x y : R) (r : Nat) : H K x y (r + 1) = K.add (K.mul x (H K x y r)) (pw K y (r + 1)) := by
  show K.add (K.mul (pw K x 0) (pw K y (r + 1))) (cv K (fun i => pw K x (i + 1)) (pw K y) r) = _
  rw [cv_ext K r (fun i => pw K x (i + 1)) (fun i => K.mul x (pw K x i)) _ _ (fun i => by
      show K.mul (pw K x i) x = K.mul x (pw K x i); generalize pw K x i = v; lib_ring) (fun _ => rfl),
    LibCvAlg.cv_smul_l]
  show K.add (K.mul K.one (pw K y (r + 1))) (K.mul x (H K x y r)) = _
  generalize pw K y (r + 1) = Y; generalize H K x y r = Z; lib_ring

theorem H_rec (x y : R) (r : Nat) :
    H K x y (r + 2) = K.add (K.mul (K.add x y) (H K x y (r + 1))) (K.neg (K.mul (K.mul x y) (H K x y r))) := by
  rw [H_succ K x y (r + 1), H_succ K x y r]
  show _ = K.add (K.mul (K.add x y) (K.add (K.mul x (H K x y r)) (pw K y (r + 1)))) (K.neg (K.mul (K.mul x y) (H K x y r)))
  show K.add (K.mul x (K.add (K.mul x (H K x y r)) (pw K y (r + 1)))) (K.mul (pw K y (r + 1)) y) = _
  generalize H K x y r = Z; generalize pw K y (r + 1) = Y; lib_ring

def e (χ₁ χ₂ : Nat → R) (n : Nat) : R := LibDirConv.dconv K χ₁ χ₂ n

theorem e_pp (χ₁ χ₂ : Nat → R) (h₁ : LibDirTwist.CMult K χ₁) (h₂ : LibDirTwist.CMult K χ₂) {p : Nat} (hp : Prime p) (r : Nat) :
    e K χ₁ χ₂ (p ^ r) = H K (χ₁ p) (χ₂ p) r := by
  show LibDirConv.dconv K χ₁ χ₂ (p ^ r) = _
  rw [LibDirConvPow.dconv_pow K hp]
  exact cv_ext K r _ _ _ _ (fun j => LibDirTwist.cmult_pow K _ h₁ p j) (fun j => LibDirTwist.cmult_pow K _ h₂ p j)

theorem e_one (χ₁ χ₂ : Nat → R) (h₁ : LibDirTwist.CMult K χ₁) (h₂ : LibDirTwist.CMult K χ₂) : e K χ₁ χ₂ 1 = K.one := by
  show K.add (K.mul (χ₁ 1) (χ₂ (LibDivSum.cof 1 1))) K.zero = K.one
  rw [LibHeckeRelPP.cof_one, h₁.1, h₂.1]; lib_ring

theorem e_zero (χ₁ χ₂ : Nat → R) : e K χ₁ χ₂ 0 = K.zero := rfl

theorem e_mul_prime (χ₁ χ₂ : Nat → R) (h₁ : LibDirTwist.CMult K χ₁) (h₂ : LibDirTwist.CMult K χ₂)
    {m n : Nat} (hm : 0 < m) (h : ∀ r, Prime r → r ∣ m → ¬ r ∣ n) :
    e K χ₁ χ₂ (m * n) = K.mul (e K χ₁ χ₂ m) (e K χ₁ χ₂ n) := by
  cases n with
  | zero =>
    have e1 := LibHeckeSigmaRel.one_of_primes hm h
    subst e1
    rw [e_one K χ₁ χ₂ h₁ h₂]
    show e K χ₁ χ₂ 0 = K.mul K.one (e K χ₁ χ₂ 0)
    rw [e_zero]; lib_ring
  | succ n' =>
    exact LibDirConv.dconv_mult K _ _ (LibDirTwist.cmult_mult K _ h₁) (LibDirTwist.cmult_mult K _ h₂) m (n' + 1) hm
      (Nat.zero_lt_succ n') (LibHeckeSigmaRel.cop_of_primes hm (Nat.zero_lt_succ n') h)

theorem e_prime (χ₁ χ₂ : Nat → R) (h₁ : LibDirTwist.CMult K χ₁) (h₂ : LibDirTwist.CMult K χ₂) {p : Nat} (hp : Prime p) :
    e K χ₁ χ₂ p = K.add (χ₁ p) (χ₂ p) := by
  have h := e_pp K χ₁ χ₂ h₁ h₂ hp 1
  rw [LibHeckeTn.pow_one', H_succ] at h
  rw [h]
  show K.add (K.mul (χ₁ p) (K.mul (pw K (χ₁ p) 0) (pw K (χ₂ p) 0))) (K.mul K.one (χ₂ p)) = _
  show K.add (K.mul (χ₁ p) (K.mul K.one K.one)) (K.mul K.one (χ₂ p)) = _
  generalize χ₁ p = A; generalize χ₂ p = B; lib_ring

theorem e_eig (χ₁ χ₂ : Nat → R) (h₁ : LibDirTwist.CMult K χ₁) (h₂ : LibDirTwist.CMult K χ₂) :
    ∀ p, Prime p → ∀ n, hk K p (K.mul (χ₁ p) (χ₂ p)) (e K χ₁ χ₂) n = K.mul (e K χ₁ χ₂ p) (e K χ₁ χ₂ n) :=
  LibHeckeConverse2.eig_all K (fun p => K.mul (χ₁ p) (χ₂ p)) (e K χ₁ χ₂)
    (fun m n hm h => e_mul_prime K χ₁ χ₂ h₁ h₂ hm h)
    (fun p hp r => by
      rw [LibHeckeMult.pp_pow, LibHeckeMult.pp_pow, LibHeckeMult.pp_pow, e_pp K χ₁ χ₂ h₁ h₂ hp (r + 2),
        e_pp K χ₁ χ₂ h₁ h₂ hp (r + 1), e_pp K χ₁ χ₂ h₁ h₂ hp r, e_prime K χ₁ χ₂ h₁ h₂ hp, H_rec])
    (fun p _ => by
      rw [e_zero]
      generalize K.mul (χ₁ p) (χ₂ p) = C
      generalize e K χ₁ χ₂ p = S
      lib_ring)

theorem eis_unique2 (χ₁ χ₂ : Nat → R) (h₁ : LibDirTwist.CMult K χ₁) (h₂ : LibDirTwist.CMult K χ₂) (a : Nat → R)
    (heig : ∀ p, Prime p → ∀ n, hk K p (K.mul (χ₁ p) (χ₂ p)) a n = K.mul (K.add (χ₁ p) (χ₂ p)) (a n))
    (h1 : a 1 = K.one) {n : Nat} (hn : 0 < n) : a n = e K χ₁ χ₂ n :=
  LibHeckeUnique.hecke_unique K (fun p => K.mul (χ₁ p) (χ₂ p)) (fun p => K.add (χ₁ p) (χ₂ p)) a (e K χ₁ χ₂) heig
    (fun p hp k => by rw [← e_prime K χ₁ χ₂ h₁ h₂ hp]; exact e_eig K χ₁ χ₂ h₁ h₂ p hp k) h1 (e_one K χ₁ χ₂ h₁ h₂) hn

end LibEisGen

#print axioms LibEisGen.H_succ
#print axioms LibEisGen.H_rec
#print axioms LibEisGen.e_pp
#print axioms LibEisGen.e_one
#print axioms LibEisGen.e_mul_prime
#print axioms LibEisGen.e_prime
#print axioms LibEisGen.e_eig
#print axioms LibEisGen.eis_unique2

#print axioms LibEisGen.e_zero
