/-
  lib/SplitNorm.lean — T46 shared library (G1663): norms of ℤ[ζ_ℓ] are 0 or ±1 modulo ℓ; a prime p ≠ ℓ that is
  a norm satisfies p ≡ 1 (mod ℓ), and if −p is a norm then p ≡ −1 (mod ℓ) (ℓ = n + 2 prime, n ≥ 1).

    ell_fer       a field of characteristic ℓ in which x^(ℓ−1) = 1 for all x ≠ 0
    cast_prime    castN p = 0 in characteristic ℓ, p prime ≠ ℓ ⇒ False
    split_norm    N(A) = p ⇒ p = 1 + qℓ
    split_norm_neg N(A) = −p ⇒ p + 1 = qℓ
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.NormModEll
import lib.FpData

namespace LibSplitNorm
open DetChain LibRing LibSum LibSemi LibTPoly LibKumFrob LibMonicQuot LibPhiRed LibNormPhi LibHeckeHom

variable (n : Nat)

theorem ell_fer (hn : 1 ≤ n) (hl : LibPrimePow.Prime (n + 2)) :
    ∃ T : Type, ∃ G : LibKumTower.FFData T, G.p1 + 1 = n + 2 ∧ ∀ x, x ≠ G.K.zero → pw G.K x (n + 1) = G.K.one := by
  obtain ⟨j, hj⟩ := LibFrobEll.prime_odd n hn hl
  have e : n + 1 = 2 * j := Nat.succ.inj hj
  have hp1 : LibZp.Prime1 (n + 1) := LibPrimeB.prime1_of_prime hl
  cases j with
  | zero => exact Nat.noConfusion e
  | succ m =>
    have e' : n + 1 = LibEulerCrit.k m := e
    have hp : LibZp.Prime1 (LibEulerCrit.k m) := e' ▸ hp1
    refine ⟨_, LibFpData.fpData m hp, show LibEulerCrit.k m + 1 = n + 2 by rw [← e'], fun x hx => ?_⟩
    show pw (LibMod.znR (LibEulerCrit.k m)) x (n + 1) = _
    rw [e']; exact LibFermat.fermat_unit (LibEulerCrit.k m) hp x hx

theorem cast_prime {T : Type} (G : LibKumTower.FFData T) (hpG : G.p1 + 1 = n + 2) (p : Nat) (hp : LibPrimePow.Prime p)
    (hne : p ≠ n + 2) (h : castN G.K p = G.K.zero) : False := by
  obtain ⟨q, hq⟩ := LibIntDvdCast.castN_zero_dvd G.K G.p1 G.hp G.hch G.one_ne p h
  rw [hpG] at hq
  cases hp.2 (n + 2) ⟨q, by rw [hq, Nat.mul_comm]⟩ with
  | inl e => exact Nat.noConfusion (Nat.succ.inj e)
  | inr e => exact hne e.symm

/-- **N(A) = p prime ≠ ℓ ⇒ p ≡ 1 (mod ℓ).** -/
theorem split_norm (hn : 1 ≤ n) (hl : LibPrimePow.Prime (n + 2)) (A : TP Int n) (p : Nat) (hp : LibPrimePow.Prime p)
    (hne : p ≠ n + 2) (hA : nP n A = Int.ofNat p) : ∃ q : Nat, p = 1 + q * (n + 2) := by
  obtain ⟨T, G, hpG, hfer⟩ := ell_fer n hn hl
  have e := LibNormModEll.eps_norm n hn hl G hpG A
  rw [hA] at e
  have e1 : castN G.K p = pw G.K (LibEpsHom.eps G.K n A) (n + 1) := e
  cases G.dec (LibEpsHom.eps G.K n A) G.K.zero with
  | isTrue h0 =>
    exfalso; refine cast_prime n G hpG p hp hne ?_
    rw [e1, h0]; show G.K.mul (pw G.K G.K.zero n) G.K.zero = G.K.zero; lib_ring
  | isFalse h0 =>
    rw [hfer _ h0] at e1
    cases p with
    | zero => exact absurd hp.1 (Nat.not_lt_zero 1)
    | succ p' =>
      have e2 : castN G.K p' = G.K.zero := by
        have e3 : G.K.add G.K.one (castN G.K p') = G.K.one := e1
        have : castN G.K p' = G.K.add (G.K.add G.K.one (castN G.K p')) (G.K.neg G.K.one) := by
          generalize castN G.K p' = u; lib_ring
        rw [this, e3]; lib_ring
      obtain ⟨q, hq⟩ := LibIntDvdCast.castN_zero_dvd G.K G.p1 G.hp G.hch G.one_ne p' e2
      rw [hpG] at hq
      exact ⟨q, by rw [hq]; lib_nat⟩

/-- **N(A) = −p, p prime ≠ ℓ ⇒ p ≡ −1 (mod ℓ).** -/
theorem split_norm_neg (hn : 1 ≤ n) (hl : LibPrimePow.Prime (n + 2)) (A : TP Int n) (p : Nat) (hp : LibPrimePow.Prime p)
    (hne : p ≠ n + 2) (hA : nP n A = LibInt.intR.neg (Int.ofNat p)) : ∃ q : Nat, p + 1 = q * (n + 2) := by
  obtain ⟨T, G, hpG, hfer⟩ := ell_fer n hn hl
  have e := LibNormModEll.eps_norm n hn hl G hpG A
  rw [hA, LibFrobCyc.hom_neg LibInt.intR G.K _ (castZ_hom G.K)] at e
  have e1 : G.K.neg (castN G.K p) = pw G.K (LibEpsHom.eps G.K n A) (n + 1) := e
  cases G.dec (LibEpsHom.eps G.K n A) G.K.zero with
  | isTrue h0 =>
    exfalso; refine cast_prime n G hpG p hp hne ?_
    have : castN G.K p = G.K.neg (G.K.neg (castN G.K p)) := by generalize castN G.K p = u; lib_ring
    rw [this, e1, h0]; show G.K.neg (G.K.mul (pw G.K G.K.zero n) G.K.zero) = G.K.zero; lib_ring
  | isFalse h0 =>
    rw [hfer _ h0] at e1
    have e2 : castN G.K (p + 1) = G.K.zero := by
      show G.K.add G.K.one (castN G.K p) = G.K.zero
      have : castN G.K p = G.K.neg (G.K.neg (castN G.K p)) := by generalize castN G.K p = u; lib_ring
      rw [this, e1]; lib_ring
    obtain ⟨q, hq⟩ := LibIntDvdCast.castN_zero_dvd G.K G.p1 G.hp G.hch G.one_ne (p + 1) e2
    rw [hpG] at hq
    exact ⟨q, hq⟩

end LibSplitNorm

#print axioms LibSplitNorm.ell_fer
#print axioms LibSplitNorm.cast_prime
#print axioms LibSplitNorm.split_norm
#print axioms LibSplitNorm.split_norm_neg
