/-
  lib/PockCore.lean — T46 shared library, cycle 681 (G521a): order core of the Pocklington test (without defining order).

    npow_add    q^{m+n} = q^m q^n (Nat, without axioms)
    cop_one     w^s = 1, w^m = 1, s ⊥ m, 0 < m ⇒ w = 1   (any commutative ring; natural-number Bézout md m (s t) = 1)
    cop_pow     q prime, q ∤ s ⇒ s ⊥ q^t
    pock_core   q prime, y^{q^{e+1}R} = 1, y^{q^e R} ≠ 1, y^P = 1 (P > 0) ⇒ q^{e+1} ∣ P
  Lean 4 core only, no axioms.
-/
import lib.ProthGen
import lib.CRT
import lib.Valuation
import lib.MobiusPow

namespace LibPockCore
open DetChain LibRing LibMod LibLucasDbl

theorem npow_add (q m : Nat) : ∀ n, q ^ (m + n) = q ^ m * q ^ n
  | 0 => (Nat.mul_one _).symm
  | n + 1 => by
    show q ^ (m + n) * q = q ^ m * (q ^ n * q)
    rw [npow_add q m n]; generalize q ^ m = a; generalize q ^ n = b; lib_nat

variable {R : Type} (K : CRing R)

/-- **Coprime exponents:** w^s = 1, w^m = 1, s ⊥ m ⇒ w = 1. -/
theorem cop_one (w : R) (s m : Nat) (hs : pw K w s = K.one) (hm : pw K w m = K.one)
    (hc : ∀ d, d ∣ s → d ∣ m → d = 1) (hm0 : 0 < m) : w = K.one := by
  cases m with
  | zero => exact absurd hm0 (Nat.lt_irrefl 0)
  | succ m' =>
    cases m' with
    | zero => rw [← hm]; show w = K.mul K.one w; lib_ring
    | succ m'' =>
      obtain ⟨t, ht⟩ := LibCRT.inv_mod hm0 hc
      have h1 : md (m'' + 2) 1 = 1 := md_of_lt hm0 (Nat.succ_lt_succ (Nat.succ_pos m''))
      have e := spec (m'' + 2) (s * t)
      rw [ht, h1] at e
      have a1 : pw K w (s * t) = K.one := by rw [LibLucasFrob.pw_mul', hs, LibFermat.pw_one]
      rw [e, pw_add' K, LibLucasFrob.pw_mul', hm, LibFermat.pw_one] at a1
      rw [← a1]; show w = K.mul K.one (K.mul K.one w); lib_ring

/-- q ∤ s ⇒ s ⊥ q^t. -/
theorem cop_pow (q s t : Nat) (hq : LibPrimePow.Prime q) (hs : ¬ q ∣ s) : ∀ d, d ∣ s → d ∣ q ^ t → d = 1 := by
  intro d hds hdq
  obtain ⟨j, _, hj⟩ := LibMobiusPow.dvd_prime_pow hq t d hdq
  cases j with
  | zero => exact hj
  | succ j =>
    exfalso; apply hs
    obtain ⟨c, hc⟩ := hds
    exact ⟨q ^ j * c, by rw [hc, hj]; show q ^ j * q * c = q * (q ^ j * c); generalize q ^ j = a; lib_nat⟩

/-- **Pocklington core.** -/
theorem pock_core (q e R0 P : Nat) (hq : LibPrimePow.Prime q) (y : R)
    (h1 : pw K y (q ^ (e + 1) * R0) = K.one) (h2 : pw K y (q ^ e * R0) ≠ K.one) (h3 : pw K y P = K.one) (hP : 0 < P) :
    ∃ c, P = q ^ (e + 1) * c := by
  have hq1 : 1 < q := hq.1
  obtain ⟨hvs, hnd⟩ := LibVal.vp_spec hq1 hP
  generalize LibVal.vp q P = j at hvs
  generalize LibVal.vpRest q P = s at hvs hnd
  -- z = y^{R0}
  have hz1 : pw K (pw K y R0) (q ^ (e + 1)) = K.one := by rw [← LibLucasFrob.pw_mul', Nat.mul_comm]; exact h1
  have hzP : pw K (pw K y R0) P = K.one := by rw [← LibLucasFrob.pw_mul', Nat.mul_comm, LibLucasFrob.pw_mul', h3, LibFermat.pw_one]
  cases Nat.lt_or_ge e j with
  | inl hej =>
    obtain ⟨t, ht⟩ := LibNatSub.le_ex hej
    exact ⟨q ^ t * s, by rw [hvs, ht, npow_add]; generalize q ^ (e + 1) = a; generalize q ^ t = b; lib_nat⟩
  | inr hje =>
    exfalso
    obtain ⟨t, ht⟩ := LibNatSub.le_ex hje
    -- w = z^{q^j}
    have hw1 : pw K (pw K (pw K y R0) (q ^ j)) s = K.one := by rw [← LibLucasFrob.pw_mul', ← hvs]; exact hzP
    have hw2 : pw K (pw K (pw K y R0) (q ^ j)) (q ^ (t + 1)) = K.one := by
      rw [← LibLucasFrob.pw_mul', ← npow_add, show j + (t + 1) = e + 1 by rw [ht]; lib_nat]; exact hz1
    have hpos : 0 < q ^ (t + 1) := by
      have : ∀ n, 0 < q ^ n := fun n => by
        induction n with
        | zero => exact Nat.succ_pos 0
        | succ n ih => exact Nat.lt_of_lt_of_le ih (by show q ^ n ≤ q ^ n * q; exact Nat.le_mul_of_pos_right _ (Nat.lt_trans Nat.zero_lt_one hq1))
      exact this _
    have hw := cop_one K _ s (q ^ (t + 1)) hw1 hw2 (cop_pow q s (t + 1) hq hnd) hpos
    apply h2
    rw [Nat.mul_comm, LibLucasFrob.pw_mul', ht, npow_add, LibLucasFrob.pw_mul', hw, LibFermat.pw_one]

end LibPockCore

#print axioms LibPockCore.npow_add
#print axioms LibPockCore.cop_one
#print axioms LibPockCore.cop_pow
#print axioms LibPockCore.pock_core
