/-
  lib/ALocal.lean — T46 shared library (G2482–G2484, for agent1 T48 (local Euler factors of the CM newforms)):
  integer local recursions at every prime:
    pw_real       (a, 0)^j = (a^j, 0)
    aZ_qsq        q inert: aZ(q²) = q or −q
    aZ_qeven      q inert: aZ(q^{2j}) = aZ(q²)^j
    aZ_qrec       q inert: aZ(q^{m+2}) = aZ(q²) aZ(q^m)
    aZ_ram        aZ(d^{m+1}) = 0
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.AWeil
import lib.AZero

namespace LibALocal
open LibInt LibGcd LibNormPiA LibNormCS LibPowCover LibResNorm LibSignTable LibNormalize LibASum LibARec LibAMult LibARat
  LibAVPoly LibAWeil LibInertA LibAQPow LibAZero LibPiDvd LibFactorStrict LibFactorO LibHeckeS

theorem pw_real (K a : Int) : ∀ j, pw K (a, 0) j = (powZ a j, 0)
  | 0 => rfl
  | j + 1 => by
    show mul K (a, 0) (pw K (a, 0) j) = (a * powZ a j, 0)
    rw [pw_real K a j]
    show ((mulA K a 0 (powZ a j) 0, mulB K a 0 (powZ a j) 0) : Int × Int) = _
    unfold mulA mulB
    exact pair_eq (by lib_int) (by lib_int)

/-- **aZ(q²) = ±q for inert q.** -/
theorem aZ_qsq (k e : Nat) (h1d : 1 < e + 1) (hp : primeT (e + 1) = true) (hn : negT (e + 1) = true)
    (hpm : pmT (e + 1) = true) (q : Nat) (h1 : 1 < q) (hI : Inert ((k + 2 : Nat) : Int) q)
    (hqd : ¬ IDv ((e + 1 : Nat) : Int) (q : Int)) : aZ k e (q * q) = (q : Int) ∨ aZ k e (q * q) = -(q : Int) := by
  obtain ⟨s, hs, _, ha⟩ := a_inert_sq k e h1d hp hn hpm q h1 hI hqd
  show (aS k e (q * q)).1 = _ ∨ (aS k e (q * q)).1 = _
  rw [ha]
  cases hs with
  | inl e1 => rw [e1]; exact Or.inl rfl
  | inr e2 => rw [e2]; exact Or.inr rfl

/-- **aZ(q^{2j}) = aZ(q²)^j.** -/
theorem aZ_qeven (k e : Nat) (h1d : 1 < e + 1) (hp : primeT (e + 1) = true) (hn : negT (e + 1) = true)
    (hpm : pmT (e + 1) = true) (hK : 4 * ((k + 2 : Nat) : Int) - 1 = ((e + 1 : Nat) : Int))
    (q : Nat) (h1 : 1 < q) (hI : Inert ((k + 2 : Nat) : Int) q) (hqd : ¬ IDv ((e + 1 : Nat) : Int) (q : Int))
    (j : Nat) : aZ k e (pN (q * q) j) = powZ (aZ k e (q * q)) j := by
  have h := a_qpow_even k e h1d hp hn hpm hK q h1 hI hqd j 1
  rw [Nat.mul_one, aS_one k e h1d hn, mul_comm, one_mul'] at h
  rw [a_rat k e hK (q * q), pw_real] at h
  exact congrArg Prod.fst h

/-- **Inert local recursion.** -/
theorem aZ_qrec (k e : Nat) (h1d : 1 < e + 1) (hp : primeT (e + 1) = true) (hn : negT (e + 1) = true)
    (hpm : pmT (e + 1) = true) (hK : 4 * ((k + 2 : Nat) : Int) - 1 = ((e + 1 : Nat) : Int))
    (q : Nat) (h1 : 1 < q) (hI : Inert ((k + 2 : Nat) : Int) q) (hqd : ¬ IDv ((e + 1 : Nat) : Int) (q : Int))
    (m : Nat) : aZ k e (pN q (m + 2)) = aZ k e (q * q) * aZ k e (pN q m) := by
  have hq1 : ¬ q ∣ 1 := fun ⟨c, hc⟩ => by
    cases c with
    | zero => exact Nat.noConfusion hc
    | succ c =>
      have : q ≤ 1 := by rw [hc]; show q ≤ q * c + q; exact Nat.le_add_left q _
      exact Nat.lt_irrefl 1 (Nat.lt_of_lt_of_le h1 this)
  have e2 : pN q (m + 2) = q * q * pN q m := by show q * (q * pN q m) = _; lib_nat
  cases parity q m with
  | inl hev =>
    obtain ⟨j, hj⟩ := hev
    have e3 : pN q (m + 2) = pN (q * q) (j + 1) := by rw [e2, hj]; rfl
    rw [e3, hj, aZ_qeven k e h1d hp hn hpm hK q h1 hI hqd, aZ_qeven k e h1d hp hn hpm hK q h1 hI hqd]
    rfl
  | inr hod =>
    obtain ⟨j, hj⟩ := hod
    have z : ∀ i, aZ k e (pN (q * q) i * (q * 1)) = 0 := fun i => by
      show (aS k e _).1 = 0
      rw [a_qpow_odd k e h1d hp hn hpm hK q h1 hI hqd i 1 hq1]
    have e3 : pN q (m + 2) = pN (q * q) (j + 1) * (q * 1) := by rw [e2, hj]; show _ = q * q * pN (q * q) j * (q * 1); lib_nat
    have e4 : pN q m = pN (q * q) j * (q * 1) := by rw [hj, Nat.mul_one]
    rw [e3, e4, z, z]
    show (0 : Int) = _ * 0; lib_int

/-- **Ramified powers vanish.** -/
theorem aZ_ram (k e : Nat) (hD : ∀ x, x ∣ e + 1 → x = 1 ∨ x = e + 1)
    (hK : 4 * ((k + 2 : Nat) : Int) - 1 = ((e + 1 : Nat) : Int)) (m : Nat) : aZ k e (pN (e + 1) (m + 1)) = 0 := by
  have hd : IDv ((e + 1 : Nat) : Int) ((pN (e + 1) (m + 1) : Nat) : Int) := ⟨((pN (e + 1) m : Nat) : Int), rfl⟩
  show (aS k e _).1 = 0
  rw [a_ram k e hD hK _ hd]

end LibALocal

#print axioms LibALocal.pw_real
#print axioms LibALocal.aZ_qsq
#print axioms LibALocal.aZ_qeven
#print axioms LibALocal.aZ_qrec
#print axioms LibALocal.aZ_ram
