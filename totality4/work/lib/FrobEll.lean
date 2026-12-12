/-
  lib/FrobEll.lean — T46 shared library (G1651): (1 − ζ)^ℓ ∈ ℓ·ℤ[ζ_ℓ].

    sum_dvd        every term c·w ⇒ the sum is c·W
    frob_add_dvd   any commutative ring, p = k + 1 prime: (x + y)^p = x^p + y^p + p·W
    nat_parity     every m is 2j or 2j + 1
    prime_odd      ℓ = n + 2 prime, n ≥ 1 ⇒ ℓ = 2j + 1
    pw_neg_odd     (−x)^(2j+1) = −x^(2j+1)
    one_sub_ell    (1 − ζ)^ℓ = ℓ·W in ℤ[ζ_ℓ]
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.Frob
import lib.PrimeBridge
import lib.NormOneMinus
import lib.SigmaPhi

namespace LibFrobEll
open DetChain LibRing LibSum LibSemi LibBinom LibZp

section Gen
variable {R : Type} (K : CRing R)

theorem sum_dvd {A : Type} (c : R) (f : A → R) : ∀ l : List A, (∀ x, x ∈ l → ∃ w, f x = K.mul c w) →
    ∃ W, sum (toSemi K) f l = K.mul c W
  | [], _ => ⟨K.zero, by show K.zero = K.mul c K.zero; lib_ring⟩
  | x :: l, h => by
    obtain ⟨w, hw⟩ := h x (List.Mem.head _)
    obtain ⟨W, hW⟩ := sum_dvd c f l (fun y hy => h y (List.Mem.tail _ hy))
    refine ⟨K.add w W, ?_⟩
    show K.add (f x) (sum (toSemi K) f l) = _
    rw [hw, hW]; lib_ring

/-- **(x + y)^p = x^p + y^p + p·W.** -/
theorem frob_add_dvd (k : Nat) (hp : Prime1 k) (x y : R) :
    ∃ W : R, pw K (K.add x y) (k + 1) = K.add (K.add (pw K x (k + 1)) (pw K y (k + 1))) (K.mul (castN K (k + 1)) W) := by
  obtain ⟨W, hmid⟩ := sum_dvd K (castN K (k + 1)) (fun j => T K x y (k + 1) (1 + j)) (rng k) (fun j hj => by
    obtain ⟨c, hc⟩ := LibFermat.prime_dvd_C k hp j (mem_rng hj)
    refine ⟨K.mul (castN K c) (K.mul (pw K x (1 + j)) (pw K y ((k + 1) - (1 + j)))), ?_⟩
    show K.mul (castN K (C (k + 1) (1 + j))) _ = _
    rw [show 1 + j = j + 1 by lib_nat, hc, LibFrob.castN_mul]
    generalize castN K (k + 1) = a; generalize castN K c = b
    generalize K.mul (pw K x (j + 1)) (pw K y (k + 1 - (j + 1))) = u; lib_ring)
  refine ⟨W, ?_⟩
  rw [binom K x y (k + 1), show k + 1 + 1 = 1 + (k + 1) by lib_nat, sum_rng_add, sum_rng_one,
    sum_rng_succ (toSemi K) _ k]
  rw [hmid]
  have h0 : T K x y (k + 1) 0 = pw K y (k + 1) := by
    show K.mul (castN K (C (k + 1) 0)) (K.mul K.one (pw K y ((k + 1) - 0))) = pw K y (k + 1)
    rw [C_zero_right]
    show K.mul (K.add K.one K.zero) (K.mul K.one (pw K y (k + 1))) = pw K y (k + 1)
    lib_ring
  have hk : T K x y (k + 1) (1 + k) = pw K x (k + 1) := by
    show K.mul (castN K (C (k + 1) (1 + k))) (K.mul (pw K x (1 + k)) (pw K y ((k + 1) - (1 + k)))) = pw K x (k + 1)
    rw [show 1 + k = k + 1 by lib_nat, LibFermat.C_self, show (k + 1) - (k + 1) = 0 from sub_add_self (k + 1) 0]
    show K.mul (K.add K.one K.zero) (K.mul (pw K x (k + 1)) K.one) = pw K x (k + 1)
    lib_ring
  show K.add (T K x y (k + 1) 0) (K.add _ (T K x y (k + 1) (1 + k))) = _
  rw [h0, hk]
  generalize pw K x (k + 1) = a; generalize pw K y (k + 1) = b; generalize K.mul (castN K (k + 1)) _ = w
  lib_ring

theorem pw_neg_odd (x : R) : ∀ j, pw K (K.neg x) (2 * j + 1) = K.neg (pw K x (2 * j + 1))
  | 0 => by show K.mul K.one (K.neg x) = K.neg (K.mul K.one x); lib_ring
  | j + 1 => by
    show K.mul (K.mul (pw K (K.neg x) (2 * j + 1)) (K.neg x)) (K.neg x) = K.neg (K.mul (K.mul (pw K x (2 * j + 1)) x) x)
    rw [pw_neg_odd x j]; generalize pw K x (2 * j + 1) = u; lib_ring

end Gen

theorem nat_parity : ∀ m : Nat, (∃ j, m = 2 * j) ∨ (∃ j, m = 2 * j + 1)
  | 0 => Or.inl ⟨0, rfl⟩
  | m + 1 => match nat_parity m with
    | Or.inl ⟨j, h⟩ => Or.inr ⟨j, by rw [h]⟩
    | Or.inr ⟨j, h⟩ => Or.inl ⟨j + 1, by rw [h]; show 2 * j + 1 + 1 = 2 * j + 2; rfl⟩

theorem prime_odd (n : Nat) (hn : 1 ≤ n) (hl : LibPrimePow.Prime (n + 2)) : ∃ j, n + 2 = 2 * j + 1 := by
  cases nat_parity (n + 2) with
  | inr h => exact h
  | inl h =>
    obtain ⟨j, hj⟩ := h
    cases hl.2 2 ⟨j, hj⟩ with
    | inl e => exact Nat.noConfusion (Nat.succ.inj e)
    | inr e =>
      have h0 : n = 0 := Nat.succ.inj (Nat.succ.inj e.symm)
      rw [h0] at hn; exact absurd hn (Nat.not_succ_le_zero 0)

open LibTPoly LibKumFrob LibMonicQuot LibPhiRed in
/-- **(1 − ζ)^ℓ = ℓ·W in ℤ[ζ_ℓ].** -/
theorem one_sub_ell (n : Nat) (hn : 1 ≤ n) (hl : LibPrimePow.Prime (n + 2)) :
    ∃ W : TP Int n, pw (phiR n) (LibNormOneMinus.oneSubT n) (n + 2) = (phiR n).mul (castN (phiR n) (n + 2)) W := by
  obtain ⟨W, hW⟩ := frob_add_dvd (phiR n) (n + 1) (LibPrimeB.prime1_of_prime hl) (phiR n).one ((phiR n).neg (tt LibInt.intR n))
  refine ⟨W, ?_⟩
  show pw (phiR n) ((phiR n).add (phiR n).one ((phiR n).neg (tt LibInt.intR n))) (n + 1 + 1) = _
  rw [hW, LibFermat.pw_one]
  obtain ⟨j, hj⟩ := prime_odd n hn hl
  rw [show n + 1 + 1 = 2 * j + 1 from hj, pw_neg_odd, ← hj, LibPhiProj.t_pow_phi n hn]
  generalize (phiR n).mul (castN (phiR n) (n + 2)) W = w; lib_ring

end LibFrobEll

#print axioms LibFrobEll.sum_dvd
#print axioms LibFrobEll.frob_add_dvd
#print axioms LibFrobEll.pw_neg_odd
#print axioms LibFrobEll.nat_parity
#print axioms LibFrobEll.prime_odd
#print axioms LibFrobEll.one_sub_ell
