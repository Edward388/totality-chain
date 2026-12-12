/-
  lang/FrobI — Frobenius elements in Gal(ℚ(i)/ℚ) (P1c): at a place v of ℚ with N v ≡ 1 (mod 4) every prime 𝔓 of
  ℚ(i) above v has Frobenius id, and with N v ≡ 3 (mod 4) it is complex conjugation. (For F = ℚ, N v = p.)
  i^N = i or −i, so y^N ∓ y is a multiple of y² + 1 over ℤ (ev = 0, AutI.zero_of_ev, ZPRed3.zero_dvd), and the
  prime 𝔓 = (p, H) has H | y² + 1 mod p, so y^N ∓ y ≡ 0 mod (p, H) (ZPMod: products are associative and commutative
  coefficientwise, congruences multiply).
    ev_negZ, ev_y_mul, ev_pow4, ev_pow1m, ev_pow3m    ev of −p, of y p, and of y^(4m+1) = i, y^(4m+3) = −i
    zmp_of_ev                                         ev u = 0 ⇒ ZeroModP p H u for every 𝔓 = (p, H) of ℚ(i)
    not_dvd_one                                       a prime does not divide 1
    frob_id, frob_conj                                the Frobenius elements
  Lean 4 core plus lang/AutI2, lang/ZPMod; proofs by hand (concrete values by rfl), no axioms.
-/
import lang.AutI2
import lang.ZPMod

namespace FrobI

open NumField ZPDeg ZPDeg3 ZPRed2 ZPRed3 GaussEv GalFin NFQ AutI AutI2 ZPMod

theorem ev_negZ : ∀ p : ZP, ev (negZ p) = (-(ev p).1, -(ev p).2)
  | [] => by
    show ((0 : Int), (0 : Int)) = (-(0 : Int), -(0 : Int))
    exact pair_eq (by lib_int) (by lib_int)
  | c :: p => by
    show ((-c + -(ev (negZ p)).2, 0 + (ev (negZ p)).1) : G) = (-(c + -(ev p).2), -(0 + (ev p).1))
    rw [ev_negZ p]
    show ((-c + -(-(ev p).2), 0 + -(ev p).1) : G) = (-(c + -(ev p).2), -(0 + (ev p).1))
    exact pair_eq (by lib_int) (by lib_int)

theorem ev_y_mul (p : ZP) : ev (mulZ [0, 1] p) = (-(ev p).2, (ev p).1) := by
  rw [ev_mulZ]
  show (((0 : Int) + -((0 : Int) + 0)) * (ev p).1 - ((0 : Int) + (1 + -(0 : Int))) * (ev p).2,
      ((0 : Int) + -((0 : Int) + 0)) * (ev p).2 + ((0 : Int) + (1 + -(0 : Int))) * (ev p).1) = _
  exact pair_eq (by lib_int) (by lib_int)

theorem ev_pow4 (k : Nat) : ev (powZ [0, 1] (k + 4)) = ev (powZ [0, 1] k) := by
  show ev (mulZ [0, 1] (mulZ [0, 1] (mulZ [0, 1] (mulZ [0, 1] (powZ [0, 1] k))))) = _
  rw [ev_y_mul, ev_y_mul, ev_y_mul, ev_y_mul]
  show ((-(-(ev (powZ [0, 1] k)).1), -(-(ev (powZ [0, 1] k)).2)) : G)
    = ((ev (powZ [0, 1] k)).1, (ev (powZ [0, 1] k)).2)
  exact pair_eq (by lib_int) (by lib_int)

theorem ev_pow1m : ∀ m : Nat, ev (powZ [0, 1] (4 * m + 1)) = (0, 1)
  | 0 => rfl
  | m + 1 => by
    rw [show 4 * (m + 1) + 1 = (4 * m + 1) + 4 by lib_nat, ev_pow4, ev_pow1m m]

theorem ev_pow3m : ∀ m : Nat, ev (powZ [0, 1] (4 * m + 3)) = (0, -1)
  | 0 => rfl
  | m + 1 => by
    rw [show 4 * (m + 1) + 3 = (4 * m + 3) + 4 by lib_nat, ev_pow4, ev_pow3m m]

/-- **ev u = 0 ⇒ u ≡ 0 modulo every prime 𝔓 = (p, H) of ℚ(i)**. -/
theorem zmp_of_ev (P : Place nfI) (u : ZP) (hu : ev u = (0, 0)) : ZeroModP P.p P.g u :=
  match zero_dvd fI u rfl (zero_of_ev u hu), P.dvd with
  | ⟨q, hq⟩, ⟨q', hq'⟩ => ⟨mulZ q' q, fun i =>
      match peqmod_mul (Int.ofNat P.p) q (mulZ P.g q') fI hq' i with
      | ⟨t, ht⟩ => ⟨-t, by
          rw [hq i, mul_comm_cf q fI i, ← mul_assoc_cf q P.g q' i]
          rw [(by lib_int : cf (mulZ fI q) i - cf (mulZ (mulZ P.g q') q) i
            = -(cf (mulZ (mulZ P.g q') q) i - cf (mulZ fI q) i)), ht]
          lib_int⟩⟩

/-- a prime does not divide 1. -/
theorem not_dvd_one (p : Nat) (hp : 2 ≤ p) (k : Nat) (h : 1 = p * k) : False :=
  match le_ex hp with
  | ⟨q, hq⟩ => by
    rw [hq] at h
    cases k with
    | zero => exact Nat.noConfusion h
    | succ k =>
      have h' : Nat.succ 0 = Nat.succ (Nat.succ ((q + 2) * k + q)) := h
      exact Nat.noConfusion (Nat.succ.inj h')

/-- **Frobenius is the identity when N v ≡ 1 (mod 4)**. -/
theorem frob_id (v : Place nfQ) (P : PrimeAbove nfQ nfI embQI v) (m : Nat) (hN : normP v = 4 * m + 1) :
    Frob P idI := by
  refine ⟨fun k h => not_dvd_one v.p v.prime.1 k h, ?_⟩
  rw [hN, ← P.samep]
  apply zmp_of_ev
  rw [ev_addZ, ev_negZ, ev_scZ, ev_pow1m]
  show (((0 : Int) + -((0 : Int) + 0) + -((1 : Int) * 0), (0 : Int) + (1 + -(0 : Int)) + -((1 : Int) * 1)) : G) = (0, 0)
  exact pair_eq (by lib_int) (by lib_int)

/-- **Frobenius is complex conjugation when N v ≡ 3 (mod 4)**. -/
theorem frob_conj (v : Place nfQ) (P : PrimeAbove nfQ nfI embQI v) (m : Nat) (hN : normP v = 4 * m + 3) :
    Frob P conjI := by
  refine ⟨fun k h => not_dvd_one v.p v.prime.1 k h, ?_⟩
  rw [hN, ← P.samep]
  apply zmp_of_ev
  rw [ev_addZ, ev_negZ, ev_scZ, ev_pow3m]
  show (((0 : Int) + -((0 : Int) + 0) + -((1 : Int) * 0), (0 : Int) + (-1 + -(0 : Int)) + -((1 : Int) * -1)) : G) = (0, 0)
  exact pair_eq (by lib_int) (by lib_int)

end FrobI

#print axioms FrobI.ev_negZ
#print axioms FrobI.ev_y_mul
#print axioms FrobI.ev_pow4
#print axioms FrobI.ev_pow1m
#print axioms FrobI.ev_pow3m
#print axioms FrobI.zmp_of_ev
#print axioms FrobI.not_dvd_one
#print axioms FrobI.frob_id
#print axioms FrobI.frob_conj
