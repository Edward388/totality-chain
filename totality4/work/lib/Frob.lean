/-
  lib/Frob.lean — T46 shared library, cycle 27: Frobenius of a commutative ring of characteristic p.

  If castN K p = 0 in K : DetChain.CRing R (p = k + 1 prime, LibZp.Prime1 k) then
    castN_mul          castN (a·b) = castN a · castN b
    castN_dvd_zero     p ∣ m ⇒ castN m = 0
    frob_add           (x + y)^p = x^p + y^p           (freshman's dream)
    frob_mul           (x y)^p = x^p y^p
    frob_sum           (Σ xᵢ)^p = Σ xᵢ^p              (list sum)
  Applies directly to extension rings of 𝔽_p (e.g. 𝔽_p[x]/(x² − n), next cycle). Built on LibFermat.prime_dvd_C and the binomial theorem.

  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.Fermat
import lib.Euler

namespace LibFrob
open DetChain LibRing LibSum LibBinom LibZp

variable {R : Type} (K : CRing R)

theorem castN_mul (a : Nat) : ∀ b, castN K (a * b) = K.mul (castN K a) (castN K b)
  | 0 => by show K.zero = K.mul (castN K a) K.zero; lib_ring
  | b + 1 => by
    show castN K (a * b + a) = K.mul (castN K a) (K.add K.one (castN K b))
    rw [LibBinom.castN_add, castN_mul a b]; lib_ring

variable (k : Nat) (hp : Prime1 k) (hc : castN K (k + 1) = K.zero)

include hc in
theorem castN_dvd_zero {m : Nat} (h : k + 1 ∣ m) : castN K m = K.zero := by
  obtain ⟨c, hc'⟩ := h
  rw [hc', castN_mul, hc]; lib_ring

include hp hc in
/-- **(x + y)^p = x^p + y^p.** -/
theorem frob_add (x y : R) : pw K (K.add x y) (k + 1) = K.add (pw K x (k + 1)) (pw K y (k + 1)) := by
  rw [binom K x y (k + 1), show k + 1 + 1 = 1 + (k + 1) by lib_nat, sum_rng_add, sum_rng_one,
    sum_rng_succ (toSemi K) _ k]
  have hmid : sum (toSemi K) (fun j => T K x y (k + 1) (1 + j)) (rng k) = K.zero := by
    have : sum (toSemi K) (fun j => T K x y (k + 1) (1 + j)) (rng k) = sum (toSemi K) (fun _ => K.zero) (rng k) := by
      apply sum_ext_mem (toSemi K)
      intro j hj
      show K.mul (castN K (C (k + 1) (1 + j))) _ = K.zero
      rw [show 1 + j = j + 1 by lib_nat, castN_dvd_zero K k hc (LibFermat.prime_dvd_C k hp j (mem_rng hj))]
      lib_ring
    rw [this]; exact sum_zero (toSemi K) _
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
  show K.add (T K x y (k + 1) 0) (K.add K.zero (T K x y (k + 1) (1 + k))) = _
  rw [h0, hk]; lib_ring

/-- (x y)^n = x^n y^n. -/
theorem frob_mul (x y : R) : pw K (K.mul x y) (k + 1) = K.mul (pw K x (k + 1)) (pw K y (k + 1)) :=
  LibEuler.mul_pw_r K x y (k + 1)

include hp hc in
/-- (Σ xᵢ)^p = Σ xᵢ^p. -/
theorem frob_sum {A : Type} (f : A → R) : ∀ l : List A,
    pw K (sum (toSemi K) f l) (k + 1) = sum (toSemi K) (fun a => pw K (f a) (k + 1)) l
  | [] => by
    show pw K K.zero (k + 1) = K.zero
    show K.mul (pw K K.zero k) K.zero = K.zero; lib_ring
  | a :: l => by
    show pw K (K.add (f a) (sum (toSemi K) f l)) (k + 1)
      = K.add (pw K (f a) (k + 1)) (sum (toSemi K) (fun a => pw K (f a) (k + 1)) l)
    rw [frob_add K k hp hc, frob_sum f l]

end LibFrob

#print axioms LibFrob.castN_mul
#print axioms LibFrob.frob_add
#print axioms LibFrob.frob_sum

#print axioms LibFrob.castN_dvd_zero
#print axioms LibFrob.frob_mul
