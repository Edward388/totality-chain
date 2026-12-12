/-
  lib/SumSqPrime.lean — T46 shared library (G1514b, ladder to Jacobi's two-square formula): primes 3 mod 4 and sums of squares.

    castN_val_zero   castN a = 0 in 𝔽_p ⇔ p ∣ a   (the direction p ∣ a used here)
    neg_one_odd      (−1)^(2j+1) = −1
    p3_dvd           p = 4m + 3 prime, p ∣ a² + b²  ⇒  p ∣ a   (−1 is not a square mod p, by Fermat)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.Fermat
import lib.ZpField
import lib.LucasFrob
import lib.TwoSqCount

namespace LibSumSqPrime
open DetChain LibRing LibMod LibZp LibFermat

theorem dvd_of_castN_zero (k : Nat) {a : Nat} (h : castN (znR k) a = (znR k).zero) : k + 1 ∣ a := by
  have hv := val_of_eq_zero k h
  rw [castN_val] at hv
  exact dvd_of_md_zero hv

theorem neg_one_odd {R : Type} (K : CRing R) : ∀ j, pw K (K.neg K.one) (2 * j + 1) = K.neg K.one
  | 0 => by show K.mul K.one (K.neg K.one) = K.neg K.one; lib_ring
  | j + 1 => by
    show K.mul (K.mul (pw K (K.neg K.one) (2 * j + 1)) (K.neg K.one)) (K.neg K.one) = K.neg K.one
    rw [neg_one_odd K j]; lib_ring

theorem p3_dvd (m : Nat) (hp : Prime1 (4 * m + 2)) {a b : Nat} (h : 4 * m + 2 + 1 ∣ a * a + b * b) :
    4 * m + 2 + 1 ∣ a := by
  have hk0 : 0 < 4 * m + 2 + 1 := Nat.zero_lt_succ _
  cases LibPrimePow.dvd_dec (4 * m + 2 + 1) a hk0 with
  | inl hd => exact hd
  | inr hnd =>
    exfalso
    let F := znR (4 * m + 2)
    have hx : castN F a ≠ F.zero := fun e => hnd (dvd_of_castN_zero _ e)
    obtain ⟨xi, hxi⟩ := zp_inv _ hp _ hx
    have hs : F.add (F.mul (castN F a) (castN F a)) (F.mul (castN F b) (castN F b)) = F.zero := by
      rw [← LibFrob.castN_mul, ← LibFrob.castN_mul, ← LibBinom.castN_add]
      apply eq_zero_of_val
      rw [castN_val]; exact md_zero_of_dvd hk0 h
    -- z = b / a satisfies z² = −1
    have hz2 : F.mul (F.mul (castN F b) xi) (F.mul (castN F b) xi) = F.neg F.one := by
      have e1 : F.mul (F.mul (castN F b) xi) (F.mul (castN F b) xi)
          = F.add (F.mul (F.add (F.mul (castN F a) (castN F a)) (F.mul (castN F b) (castN F b))) (F.mul xi xi))
              (F.neg (F.mul (F.mul (castN F a) xi) (F.mul (castN F a) xi))) := by
        generalize castN F a = A; generalize castN F b = B; generalize xi = X; lib_ring
      rw [e1, hs, hxi]; lib_ring
    have hz : F.mul (castN F b) xi ≠ F.zero := fun e => by
      rw [e] at hz2
      have h01 : F.one = F.zero := by
        have : F.neg F.one = F.mul F.zero F.zero := hz2.symm
        have e2 : F.one = F.neg (F.neg F.one) := by lib_ring
        rw [e2, this]; lib_ring
      have hv := val_of_eq_zero _ h01
      exact absurd hv (by
        show md (4 * m + 2 + 1) 1 ≠ 0
        rw [md_of_lt hk0 (by show 1 < 4 * m + 2 + 1; exact Nat.succ_lt_succ (Nat.zero_lt_succ _))]
        exact fun e => Nat.noConfusion e)
    have hf0 := fermat_unit _ hp _ hz
    have hf : pw F (F.mul (castN F b) xi) (2 * (2 * m + 1)) = F.one :=
      (congrArg (pw F (F.mul (castN F b) xi)) (show 4 * m + 2 = 2 * (2 * m + 1) by lib_nat)).symm.trans hf0
    have hp2 : pw F (F.mul (castN F b) xi) 2 = F.neg F.one := by
      show F.mul (F.mul F.one (F.mul (castN F b) xi)) (F.mul (castN F b) xi) = F.neg F.one
      rw [← hz2]; generalize F.mul (castN F b) xi = Z; lib_ring
    rw [LibLucasFrob.pw_mul', hp2, neg_one_odd] at hf
    -- −1 = 1 forces p ∣ 2
    have h2 : castN F 2 = F.zero := by
      show F.add F.one (F.add F.one F.zero) = F.zero
      have e3 : F.add F.one (F.add F.one F.zero) = F.add (F.neg (F.neg F.one)) F.one := by lib_ring
      rw [e3, hf]; lib_ring
    have hd2 := dvd_of_castN_zero _ h2
    have hle := LibPrimePow.le_of_dvd (Nat.zero_lt_succ 1) hd2
    exact absurd hle (Nat.not_le_of_gt (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ _))))

end LibSumSqPrime

#print axioms LibSumSqPrime.dvd_of_castN_zero
#print axioms LibSumSqPrime.neg_one_odd
#print axioms LibSumSqPrime.p3_dvd
