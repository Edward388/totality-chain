/-
  lib/CentralBinom2.lean — T46 shared library, cycle 228: corollaries of CentralBinom.

  Commutative ring K without zero divisors, 2h + 1 = 0, 1, …, 2h ≠ 0 (𝔽_p, p = 2h + 1):
    central_vanish   h < j ≤ 2h ⇒ C(2j, j) = 0                       (p ∣ C(2j, j), (p−1)/2 < j < p)
    half_sq          j ≤ h ⇒ 16^j · C(h, j)² = C(2j, j)²             (coefficients of the Hasse polynomial of the Legendre family)
    *_zp             𝔽_p version (Prime1 (2h))
  Lean 4 core only, no axioms.
-/
import lib.CentralBinom

namespace LibCentralBinom2
open DetChain LibRing LibBinom LibZp LibMod LibCentralBinom

section
variable {R : Type} (K : CRing R)

theorem pw_mul (a b : R) : ∀ n, pw K (K.mul a b) n = K.mul (pw K a n) (pw K b n)
  | 0 => by show K.one = K.mul K.one K.one; lib_ring
  | n + 1 => by
    show K.mul (pw K (K.mul a b) n) (K.mul a b) = K.mul (K.mul (pw K a n) a) (K.mul (pw K b n) b)
    rw [pw_mul a b n]; lib_ring

/-- **h < j ≤ 2h ⇒ C(2j, j) = 0** (2h + 1 = 0). -/
theorem central_vanish (hK : NoZD K) (h : Nat) (hp0 : castN K (2 * h + 1) = K.zero)
    (hnz : ∀ j, j < 2 * h → castN K (j + 1) ≠ K.zero) :
    ∀ i, h + 1 + i ≤ 2 * h → castN K (C (2 * (h + 1 + i)) (h + 1 + i)) = K.zero
  | 0, hi => by
    have hh : h < 2 * h := Nat.lt_of_lt_of_le (Nat.lt_succ_self h) hi
    apply inj1 K hK (castN K (h + 1)) _ (hnz h hh)
    have eC := cast_eq K (central h)
    rw [LibFrob.castN_mul K (C (2 * (h + 1)) (h + 1)), LibFrob.castN_mul K (2 * (2 * h + 1)),
      LibFrob.castN_mul K 2 (2 * h + 1), hp0] at eC
    rw [show h + 1 + 0 = h + 1 from rfl, K.mul_comm, eC]; lib_ring
  | i + 1, hi => by
    have hprev : h + 1 + i ≤ 2 * h := Nat.le_trans (Nat.le_succ _) hi
    have ih := central_vanish hK h hp0 hnz i hprev
    have hlt : h + 1 + i < 2 * h := hi
    apply inj1 K hK (castN K (h + 1 + i + 1)) _ (hnz _ hlt)
    have eC := cast_eq K (central (h + 1 + i))
    rw [LibFrob.castN_mul K (C (2 * (h + 1 + i + 1)) (h + 1 + i + 1)), LibFrob.castN_mul K (2 * (2 * (h + 1 + i) + 1)), ih] at eC
    rw [show h + 1 + (i + 1) = h + 1 + i + 1 by lib_nat, K.mul_comm, eC]; lib_ring

/-- **16^j · C(h, j)² = C(2j, j)²** (j ≤ h). -/
theorem half_sq (hK : NoZD K) (h : Nat) (hp0 : castN K (2 * h + 1) = K.zero)
    (hnz : ∀ j, j < h → castN K (j + 1) ≠ K.zero) (j : Nat) (hj : j ≤ h) :
    K.mul (pw K (castN K 16) j) (K.mul (castN K (C h j)) (castN K (C h j)))
      = K.mul (castN K (C (2 * j) j)) (castN K (C (2 * j) j)) := by
  rw [← half_central K hK h hp0 hnz j hj]
  have e16 : castN K 16 = K.mul (K.neg (castN K 4)) (K.neg (castN K 4)) := by lib_ring
  rw [e16, pw_mul]
  generalize pw K (K.neg (castN K 4)) j = P
  lib_ring
end

theorem two_h_zero (h : Nat) : castN (znR (2 * h)) (2 * h + 1) = (znR (2 * h)).zero :=
  eq_zero_of_val _ ((LibFermat.castN_val _ _).trans (md_zero_of_dvd (pos _) ⟨1, by lib_nat⟩))

theorem nz_lt (h i : Nat) (hi : i < 2 * h) : castN (znR (2 * h)) (i + 1) ≠ (znR (2 * h)).zero := fun e => by
  have hv := (LibFermat.castN_val (2 * h) (i + 1)).symm.trans (val_of_eq_zero _ e)
  rw [md_of_lt (pos _) (Nat.succ_lt_succ hi)] at hv
  exact Nat.noConfusion hv

theorem central_vanish_zp (h : Nat) (hp : Prime1 (2 * h)) (i : Nat) (hi : h + 1 + i ≤ 2 * h) :
    castN (znR (2 * h)) (C (2 * (h + 1 + i)) (h + 1 + i)) = (znR (2 * h)).zero :=
  central_vanish _ (zp_noZD _ hp) h (two_h_zero h) (nz_lt h) i hi

theorem half_sq_zp (h : Nat) (hp : Prime1 (2 * h)) (j : Nat) (hj : j ≤ h) :
    (znR (2 * h)).mul (pw (znR (2 * h)) (castN (znR (2 * h)) 16) j)
      ((znR (2 * h)).mul (castN (znR (2 * h)) (C h j)) (castN (znR (2 * h)) (C h j)))
      = (znR (2 * h)).mul (castN (znR (2 * h)) (C (2 * j) j)) (castN (znR (2 * h)) (C (2 * j) j)) :=
  half_sq _ (zp_noZD _ hp) h (two_h_zero h)
    (fun i hi => nz_lt h i (Nat.lt_of_lt_of_le hi ((show h + h = 2 * h by lib_nat) ▸ LibMod.le_add_l h h))) j hj

end LibCentralBinom2

#print axioms LibCentralBinom2.pw_mul
#print axioms LibCentralBinom2.central_vanish
#print axioms LibCentralBinom2.half_sq
#print axioms LibCentralBinom2.central_vanish_zp
#print axioms LibCentralBinom2.half_sq_zp

#print axioms LibCentralBinom2.two_h_zero
#print axioms LibCentralBinom2.nz_lt
