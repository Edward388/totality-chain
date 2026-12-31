/-
  lib/FibModP.lean — T46 shared library, cycle 693 (G551–G554): congruences mod p for Fibonacci and Lucas numbers.

    fib, luc        F_n = U_n(1, −1), L_n = V_n(1, −1);  fib_rec (F_{n+2} = F_{n+1} + F_n), luc_fib (L_{n+1} = F_n + F_{n+2})
  ℤ/p, p = 2h + 1 prime (h ≥ 1):
    fib_p           F_p = 5^h                     (Lucas–Euler criterion, 2^{2h} = 1)
    luc_p           L_p = 1
    fib_rank_plus   5^h = −1 ⇒ F_{p+1} = 0
    fib_rank_minus  5^h = 1 ⇒ F_{p−1} = 0
    fib10_mod11     example: 11 ∣ F₁₀
  Lean 4 core only, no axioms.
-/
import lib.LucasRank
import lib.CentralBinom2

namespace LibFibModP
open DetChain LibRing LibMod LibLucasSeq LibLucasEuler LibLucasRank

variable {R : Type} (K : CRing R)

abbrev fib : Nat → R := U K K.one (K.neg K.one)
abbrev luc : Nat → R := V K K.one (K.neg K.one)

theorem fib_rec (n : Nat) : fib K (n + 2) = K.add (fib K (n + 1)) (fib K n) := by
  show K.add (K.mul K.one (fib K (n + 1))) (K.neg (K.mul (K.neg K.one) (fib K n))) = _
  generalize fib K (n + 1) = a; generalize fib K n = b; lib_ring

theorem luc_fib (n : Nat) : luc K (n + 1) = K.add (fib K n) (fib K (n + 2)) := by
  show V K K.one (K.neg K.one) (n + 1) = K.add (U K K.one (K.neg K.one) n) (U K K.one (K.neg K.one) (n + 2))
  rw [LibLucasSeq.V_U, rec_U K K.one (K.neg K.one) n]
  generalize U K K.one (K.neg K.one) (n + 1) = a; generalize U K K.one (K.neg K.one) n = b; lib_ring

variable (h : Nat) (hp : LibZp.Prime1 (2 * (h + 1)))

abbrev F := znR (2 * (h + 1))

theorem D_five : D (F h) (F h).one ((F h).neg (F h).one) = castN (F h) 5 := by
  show sub (F h) ((F h).mul (F h).one (F h).one) ((F h).mul ((F h).add ((F h).add (F h).one (F h).one) ((F h).add (F h).one (F h).one)) ((F h).neg (F h).one))
    = (F h).add (F h).one ((F h).add (F h).one ((F h).add (F h).one ((F h).add (F h).one ((F h).add (F h).one (F h).zero))))
  generalize (F h) = M; lib_ring

theorem two_ne : two (F h) ≠ (F h).zero := by
  intro e
  apply LibCentralBinom2.nz_lt (h + 1) 1 (Nat.lt_of_lt_of_le (Nat.lt_succ_self 1) (Nat.mul_le_mul_left 2 (Nat.succ_le_succ (Nat.zero_le h))))
  rw [← e]; show (F h).add (F h).one ((F h).add (F h).one (F h).zero) = (F h).add (F h).one (F h).one; generalize (F h) = M; lib_ring

include hp in
theorem two_pow : pw (F h) (two (F h)) (2 * (h + 1)) = (F h).one :=
  LibFermat.fermat_unit (2 * (h + 1)) hp _ (two_ne h)

include hp in
/-- **F_p = 5^h** (mod p). -/
theorem fib_p : fib (F h) (2 * (h + 1) + 1) = pw (F h) (castN (F h) 5) (h + 1) := by
  have e := U_euler (F h) (F h).one ((F h).neg (F h).one) (h + 1) hp (LibCentralBinom2.two_h_zero (h + 1))
  rw [two_pow h hp, D_five h] at e
  show U (F h) (F h).one ((F h).neg (F h).one) (2 * (h + 1) + 1) = _
  rw [← e]; generalize U (F h) (F h).one ((F h).neg (F h).one) (2 * (h + 1) + 1) = x; generalize (F h) = M; lib_ring

include hp in
/-- **L_p = 1** (mod p). -/
theorem luc_p : luc (F h) (2 * (h + 1) + 1) = (F h).one := by
  have e := LibLucasFrob.V_p (F h) (F h).one ((F h).neg (F h).one) (2 * (h + 1)) hp (LibCentralBinom2.two_h_zero (h + 1))
  show V (F h) (F h).one ((F h).neg (F h).one) (2 * (h + 1) + 1) = _
  rw [e, LibFermat.pw_one]

include hp in
/-- **Rank of apparition (5^h = −1).** -/
theorem fib_rank_plus (hm : pw (F h) (castN (F h) 5) (h + 1) = (F h).neg (F h).one) : fib (F h) (2 * (h + 1) + 1 + 1) = (F h).zero := by
  have h2 : (F h).mul (two (F h)) (pw (F h) (two (F h)) (2 * h + 1)) = (F h).one := by
    rw [← two_pow h hp]; show _ = (F h).mul (pw (F h) (two (F h)) (2 * h + 1)) (two (F h)); generalize (F h) = M; lib_ring
  rw [← D_five h] at hm
  exact U_plus (F h) (F h).one ((F h).neg (F h).one) (h + 1) hp (LibCentralBinom2.two_h_zero (h + 1)) (LibFermat.pw_one _ _) hm _ h2

include hp in
/-- **Rank of apparition (5^h = 1).** -/
theorem fib_rank_minus (hm : pw (F h) (castN (F h) 5) (h + 1) = (F h).one) : fib (F h) (2 * (h + 1)) = (F h).zero := by
  have h2 : (F h).mul (two (F h)) (pw (F h) (two (F h)) (2 * h + 1)) = (F h).one := by
    rw [← two_pow h hp]; show _ = (F h).mul (pw (F h) (two (F h)) (2 * h + 1)) (two (F h)); generalize (F h) = M; lib_ring
  rw [← D_five h] at hm
  refine U_minus (F h) (F h).one ((F h).neg (F h).one) (h + 1) hp (LibCentralBinom2.two_h_zero (h + 1)) (LibFermat.pw_one _ _) hm
    ((F h).neg ((F h).mul (pw (F h) (two (F h)) (2 * h + 1)) (pw (F h) (two (F h)) (2 * h + 1)))) ?_ _ h2
  have : (F h).mul ((F h).mul (four (F h)) ((F h).neg (F h).one)) ((F h).neg ((F h).mul (pw (F h) (two (F h)) (2 * h + 1)) (pw (F h) (two (F h)) (2 * h + 1))))
      = (F h).mul ((F h).mul (two (F h)) (pw (F h) (two (F h)) (2 * h + 1))) ((F h).mul (two (F h)) (pw (F h) (two (F h)) (2 * h + 1))) := by
    show (F h).mul ((F h).mul ((F h).add ((F h).add (F h).one (F h).one) ((F h).add (F h).one (F h).one)) ((F h).neg (F h).one)) _
      = (F h).mul ((F h).mul ((F h).add (F h).one (F h).one) _) ((F h).mul ((F h).add (F h).one (F h).one) _)
    generalize pw (F h) (two (F h)) (2 * h + 1) = t; generalize (F h) = M; lib_ring
  rw [this, h2]; generalize (F h) = M; lib_ring

theorem p11 : LibZp.Prime1 (2 * (4 + 1)) := fun d hd => LibPrimeTest.isPrimeB_sound (show LibPrimeTest.isPrimeB 11 = true by decide) d hd

instance : DecidableEq (ZN (2 * (4 + 1))) := LibEulerCrit.decZN _

/-- Example: 11 ∣ F₁₀ (5⁵ ≡ 1 mod 11). -/
theorem fib10_mod11 : fib (F 4) (2 * (4 + 1)) = (F 4).zero :=
  fib_rank_minus 4 p11 (by decide)

end LibFibModP

#print axioms LibFibModP.fib_rec
#print axioms LibFibModP.luc_fib
#print axioms LibFibModP.fib_p
#print axioms LibFibModP.luc_p
#print axioms LibFibModP.fib_rank_plus
#print axioms LibFibModP.fib_rank_minus
#print axioms LibFibModP.fib10_mod11

#print axioms LibFibModP.D_five
#print axioms LibFibModP.two_ne
#print axioms LibFibModP.two_pow
#print axioms LibFibModP.p11
