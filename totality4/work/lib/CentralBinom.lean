/-
  lib/CentralBinom.lean — T46 shared library, cycle 227: (−4)^j · C((p−1)/2, j) ≡ C(2j, j) (mod p).

    absorb_sub     C(n, j+1)(j+1) + C(n, j)(j+1) = (n+1) C(n, j)            (C(n, j+1)(j+1) = (n − j) C(n, j))
    central        C(2j+2, j+1)(j+1) = 2(2j+1) C(2j, j)
    half_central   in a commutative ring K without zero divisors with 2h + 1 = 0 and 1, …, h ≠ 0, for j ≤ h
                   (−4)^j · C(h, j) = C(2j, j)
    half_central_zp  p = 2h + 1 prime (Prime1 (2h)), K = 𝔽_p
  (For rewriting the Hasse polynomial Σ C(h, j)² λ^j ≡ Σ C(2j, j)² (λ/16)^j of the Legendre family y² = x(x−1)(x−λ), the binomial form of Gauss's congruence.)
  Lean 4 core only, no axioms.
-/
import lib.Fermat
import lib.Frob
import lib.PhiFact

namespace LibCentralBinom
open DetChain LibRing LibBinom LibZp LibMod

theorem absorb_sub (n j : Nat) : C n (j + 1) * (j + 1) + C n j * (j + 1) = (n + 1) * C n j := by
  rw [← LibFermat.absorb n j]
  show C n (j + 1) * (j + 1) + C n j * (j + 1) = (C n j + C n (j + 1)) * (j + 1)
  lib_nat

theorem central (j : Nat) : C (2 * (j + 1)) (j + 1) * (j + 1) = 2 * (2 * j + 1) * C (2 * j) j := by
  have h1 := LibFermat.absorb (2 * j) j
  have h2 := absorb_sub (2 * j + 1) j
  -- y = C(2j+1, j+1), x = C(2j+1, j)
  have hx : (2 * j + 1) * C (2 * j) j = C (2 * j + 1) j * (j + 1) := by
    apply LibPhiFact.add_cancel _ _ ((j + 1) * C (2 * j + 1) j)
    rw [← h1]
    have : (2 * j + 1 + 1) * C (2 * j + 1) j = C (2 * j + 1) j * (j + 1) + (j + 1) * C (2 * j + 1) j := by lib_nat
    rw [← this, ← h2]; lib_nat
  rw [show 2 * (j + 1) = 2 * j + 1 + 1 by lib_nat]
  show (C (2 * j + 1) j + C (2 * j + 1) (j + 1)) * (j + 1) = 2 * (2 * j + 1) * C (2 * j) j
  have e : (C (2 * j + 1) j + C (2 * j + 1) (j + 1)) * (j + 1)
      = C (2 * j + 1) j * (j + 1) + C (2 * j + 1) (j + 1) * (j + 1) := by lib_nat
  rw [e, ← hx, h1]; lib_nat

section
variable {R : Type} (K : CRing R)

theorem cast_eq {a b : Nat} (h : a = b) : castN K a = castN K b := by rw [h]

/-- **(−4)^j C(h, j) = C(2j, j)** in a commutative ring without zero divisors where 2h + 1 = 0. -/
theorem half_central (hK : NoZD K) (h : Nat) (hp0 : castN K (2 * h + 1) = K.zero)
    (hnz : ∀ j, j < h → castN K (j + 1) ≠ K.zero) :
    ∀ j, j ≤ h → K.mul (pw K (K.neg (castN K 4)) j) (castN K (C h j)) = castN K (C (2 * j) j)
  | 0, _ => by
    show K.mul K.one (castN K (C h 0)) = castN K 1
    rw [C_zero_right]; lib_ring
  | j + 1, hj => by
    have ih := half_central hK h hp0 hnz j (Nat.le_of_succ_le hj)
    have hjh : j < h := hj
    apply inj1' K hK (castN K (j + 1)) _ _ (hnz j hjh)
    -- transfer the Nat equality to the ring
    have eA := cast_eq K (absorb_sub h j)
    have eC := cast_eq K (central j)
    rw [LibBinom.castN_add K (C h (j + 1) * (j + 1)), LibFrob.castN_mul K (C h (j + 1)), LibFrob.castN_mul K (C h j),
      LibFrob.castN_mul K (h + 1), LibBinom.castN_add K h 1, LibBinom.castN_add K j 1] at eA
    rw [LibFrob.castN_mul K (C (2 * (j + 1)) (j + 1)), LibFrob.castN_mul K (2 * (2 * j + 1)), LibFrob.castN_mul K 2 (2 * j + 1),
      LibBinom.castN_add K (2 * j) 1, LibFrob.castN_mul K 2 j, LibBinom.castN_add K j 1] at eC
    rw [LibBinom.castN_add K (2 * h) 1, LibFrob.castN_mul K 2 h] at hp0
    rw [LibBinom.castN_add K j 1]
    generalize castN K (C h (j + 1)) = c1 at eA ⊢
    generalize castN K (C h j) = c at eA ih
    generalize castN K (C (2 * (j + 1)) (j + 1)) = d1 at eC ⊢
    generalize castN K (C (2 * j) j) = d at eC ih
    generalize castN K h = H at eA hp0
    generalize castN K j = J at eA eC ⊢
    show K.mul (K.add J (castN K 1)) (K.mul (K.mul (pw K (K.neg (castN K 4)) j) (K.neg (castN K 4))) c1)
      = K.mul (K.add J (castN K 1)) d1
    generalize pw K (K.neg (castN K 4)) j = P at ih ⊢
    -- c1 (J+1) = (H+1) c − c (J+1)
    have hc1 : K.mul c1 (K.add J (castN K 1))
        = K.add (K.mul (K.add H (castN K 1)) c) (K.neg (K.mul c (K.add J (castN K 1)))) := by
      rw [← eA]; lib_ring
    have hd1 : K.mul d1 (K.add J (castN K 1)) = K.mul (K.mul (castN K 2) (K.add (K.mul (castN K 2) J) (castN K 1))) d := eC
    have lhs : K.mul (K.add J (castN K 1)) (K.mul (K.mul P (K.neg (castN K 4))) c1)
        = K.mul (K.mul P (K.neg (castN K 4))) (K.mul c1 (K.add J (castN K 1))) := by lib_ring
    have rhs : K.mul (K.add J (castN K 1)) d1 = K.mul d1 (K.add J (castN K 1)) := by lib_ring
    rw [lhs, rhs, hc1, hd1, ← ih]
    have z : K.add (K.mul (castN K 2) H) (castN K 1) = K.zero := hp0
    have key : K.mul (K.mul P (K.neg (castN K 4)))
          (K.add (K.mul (K.add H (castN K 1)) c) (K.neg (K.mul c (K.add J (castN K 1)))))
        = K.add (K.mul (K.mul (castN K 2) (K.add (K.mul (castN K 2) J) (castN K 1))) (K.mul P c))
            (K.mul (K.mul (K.neg (castN K 2)) (K.mul P c)) (K.add (K.mul (castN K 2) H) (castN K 1))) := by
      lib_ring
    rw [key, z]; lib_ring
end

/-- 𝔽_p version: p = 2h + 1 prime, j ≤ h. -/
theorem half_central_zp (h : Nat) (hp : Prime1 (2 * h)) (j : Nat) (hj : j ≤ h) :
    (znR (2 * h)).mul (pw (znR (2 * h)) ((znR (2 * h)).neg (castN (znR (2 * h)) 4)) j)
      (castN (znR (2 * h)) (C h j)) = castN (znR (2 * h)) (C (2 * j) j) := by
  refine half_central (znR (2 * h)) (zp_noZD (2 * h) hp) h ?_ ?_ j hj
  · exact eq_zero_of_val _ ((LibFermat.castN_val _ _).trans
      (LibMod.md_zero_of_dvd (LibMod.pos _) ⟨1, by lib_nat⟩))
  · intro i hi e
    have hv := (LibFermat.castN_val (2 * h) (i + 1)).symm.trans (val_of_eq_zero _ e)
    have hl : i + 1 < 2 * h + 1 := Nat.lt_succ_of_le (Nat.le_trans hi (by
      show h ≤ 2 * h; exact (show h + h = 2 * h by lib_nat) ▸ LibMod.le_add_l h h))
    rw [LibMod.md_of_lt (LibMod.pos _) hl] at hv
    exact Nat.noConfusion hv

end LibCentralBinom

#print axioms LibCentralBinom.absorb_sub
#print axioms LibCentralBinom.central
#print axioms LibCentralBinom.half_central
#print axioms LibCentralBinom.half_central_zp

#print axioms LibCentralBinom.cast_eq
