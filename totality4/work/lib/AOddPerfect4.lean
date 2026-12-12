/-
  lib/AOddPerfect4.lean — T46 shared library (odd perfect numbers prime to 3 have >= 4 prime factors):
    ge5             p prime, p ≠ 2, p ≠ 3  ⇒  p = P + 5
    cop_pow_mul     p, q, r distinct primes:  p^a is coprime to q^b r^c
    three_primes_not_perfect   p, q, r distinct primes, all ≥ 5:  σ(p^a q^b r^c) ≠ 2 p^a q^b r^c
                    (an odd perfect number with exactly three prime factors is divisible by 3;
                     exact identity: 2(p-1)(q-1)(r-1)XYZ - (pX-1)(qY-1)(rZ-1) = 1 + (sum of nonnegative terms))
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.AOddPerfect3
import lib.CRTList
import lib.PrimeBridge

namespace LibAOddPerfect4
open DetChain LibInt LibAOddPerfect3

theorem ge5 {p : Nat} (hp : LibPrimePow.Prime p) (h2 : p ≠ 2) (h3 : p ≠ 3) : ∃ P, p = P + 5 := by
  obtain ⟨P, hP⟩ := ge3 hp h2
  cases P with
  | zero => exact absurd hP h3
  | succ P =>
    cases P with
    | zero =>
      have h4 : p = 4 := hP
      have hd : (2 : Nat) ∣ p := ⟨2, h4⟩
      cases hp.2 2 hd with
      | inl e => exact absurd e (by decide)
      | inr e => exact absurd e.symm h2
    | succ P => exact ⟨P, by rw [hP]⟩

theorem cop_pow_mul {p q r : Nat} (hp : LibPrimePow.Prime p) (hq : LibPrimePow.Prime q) (hr : LibPrimePow.Prime r)
    (hpq : p ≠ q) (hpr : p ≠ r) (a b c : Nat) : ∀ d, d ∣ p ^ a → d ∣ q ^ b * r ^ c → d = 1 :=
  LibCRTList.cop_mul (LibATwoPrimes.cop_two_pows hp hq hpq a b) (LibATwoPrimes.cop_two_pows hp hr hpr a c)

theorem nat_cast_succ (X : Nat) {X' : Nat} (hX : 1 + X' = X) : (X : Int) = (X' : Int) + 1 := by
  rw [← hX]; show ((1 + X' : Nat) : Int) = _; rw [Nat.add_comm]; rfl

/-- **Three prime powers are not perfect when 2(p-1)(q-1)(r-1) ≥ pqr.**
  Exact identity: 2(p-1)(q-1)(r-1)XYZ - (pX-1)(qY-1)(rZ-1) = 1 + kXYZ + pX(qY-1) + qY(rZ-1) + rZ(pX-1). -/
theorem three_not_perfect_of {P Q R : Nat} (hp : LibPrimePow.Prime (P + 1)) (hq : LibPrimePow.Prime (Q + 1))
    (hr : LibPrimePow.Prime (R + 1)) (hpq : P + 1 ≠ Q + 1) (hpr : P + 1 ≠ R + 1) (hqr : Q + 1 ≠ R + 1)
    (k : Nat) (hk : 2 * (P * Q * R) = (P + 1) * (Q + 1) * (R + 1) + k) (a b c : Nat) :
    LibDivFun.sig intR 1 ((P + 1) ^ a * ((Q + 1) ^ b * (R + 1) ^ c))
      ≠ 2 * (((P + 1) ^ a * ((Q + 1) ^ b * (R + 1) ^ c) : Nat) : Int) := fun h => by
  have hpa := LibMobiusPow.pw_pos (Nat.succ_pos P) a
  have hqb := LibMobiusPow.pw_pos (Nat.succ_pos Q) b
  have hrc := LibMobiusPow.pw_pos (Nat.succ_pos R) c
  rw [LibASigmaHecke.sig_mul_cop 1 hpa (Nat.mul_pos hqb hrc) (cop_pow_mul hp hq hr hpq hpr a b c),
    LibASigmaHecke.sig_mul_cop 1 hqb hrc (LibATwoPrimes.cop_two_pows hq hr hqr b c)] at h
  have hA := sig_closed1 hp a
  have hB := sig_closed1 hq b
  have hC := sig_closed1 hr c
  obtain ⟨X', hX⟩ := Nat.le.dest hpa
  obtain ⟨Y', hY⟩ := Nat.le.dest hqb
  obtain ⟨Z', hZ⟩ := Nat.le.dest hrc
  have hXYZ : (((P + 1) ^ a * ((Q + 1) ^ b * (R + 1) ^ c) : Nat) : Int)
      = (((P + 1) ^ a : Nat) : Int) * ((((Q + 1) ^ b : Nat) : Int) * (((R + 1) ^ c : Nat) : Int)) := rfl
  rw [hXYZ] at h
  generalize LibDivFun.sig intR 1 ((P + 1) ^ a) = A at hA h
  generalize LibDivFun.sig intR 1 ((Q + 1) ^ b) = B at hB h
  generalize LibDivFun.sig intR 1 ((R + 1) ^ c) = C at hC h
  rw [nat_cast_succ _ hX] at hA h; rw [nat_cast_succ _ hY] at hB h; rw [nat_cast_succ _ hZ] at hC h
  have hA' : ((P : Int) + 1 - 1) * A = ((P : Int) + 1) * ((X' : Int) + 1) - 1 := hA
  have hB' : ((Q : Int) + 1 - 1) * B = ((Q : Int) + 1) * ((Y' : Int) + 1) - 1 := hB
  have hC' : ((R : Int) + 1 - 1) * C = ((R : Int) + 1) * ((Z' : Int) + 1) - 1 := hC
  have h' : A * (B * C) = 2 * (((X' : Int) + 1) * (((Y' : Int) + 1) * ((Z' : Int) + 1))) := h
  have hk' : 2 * ((P : Int) * (Q : Int) * (R : Int)) = ((P : Int) + 1) * ((Q : Int) + 1) * ((R : Int) + 1) + (k : Int) :=
    congrArg (fun n : Nat => (n : Int)) hk
  have key : ((1 + ((X' + 1) * (Y' + 1) * (Z' + 1) * k
      + (P + 1) * (X' + 1) * ((Q + 1) * Y' + Q)
      + (Q + 1) * (Y' + 1) * ((R + 1) * Z' + R)
      + (R + 1) * (Z' + 1) * ((P + 1) * X' + P)) : Nat) : Int) = 0 := by
    show 1 + (((X' : Int) + 1) * ((Y' : Int) + 1) * ((Z' : Int) + 1) * (k : Int)
      + ((P : Int) + 1) * ((X' : Int) + 1) * (((Q : Int) + 1) * (Y' : Int) + (Q : Int))
      + ((Q : Int) + 1) * ((Y' : Int) + 1) * (((R : Int) + 1) * (Z' : Int) + (R : Int))
      + ((R : Int) + 1) * ((Z' : Int) + 1) * (((P : Int) + 1) * (X' : Int) + (P : Int))) = 0
    have e : ((P : Int) + 1 - 1) * ((Q : Int) + 1 - 1) * ((R : Int) + 1 - 1) * (A * (B * C))
        = (((P : Int) + 1 - 1) * A) * ((((Q : Int) + 1 - 1) * B) * (((R : Int) + 1 - 1) * C)) := by
      generalize A = A1; generalize B = B1; generalize C = C1
      generalize (P : Int) = U; generalize (Q : Int) = V; generalize (R : Int) = W; lib_int
    rw [h', hA', hB', hC'] at e
    generalize (k : Int) = K at hk' ⊢
    generalize (X' : Int) = X at e ⊢; generalize (Y' : Int) = Y at e ⊢; generalize (Z' : Int) = Z at e ⊢
    generalize (P : Int) = U at e hk' ⊢; generalize (Q : Int) = V at e hk' ⊢; generalize (R : Int) = W at e hk' ⊢
    have hK : K = 2 * (U * V * W) - (U + 1) * (V + 1) * (W + 1) := by rw [hk']; lib_int
    rw [hK]
    have : 1 + ((X + 1) * (Y + 1) * (Z + 1) * (2 * (U * V * W) - (U + 1) * (V + 1) * (W + 1))
        + (U + 1) * (X + 1) * ((V + 1) * Y + V)
        + (V + 1) * (Y + 1) * ((W + 1) * Z + W)
        + (W + 1) * (Z + 1) * ((U + 1) * X + U))
      = (U + 1 - 1) * (V + 1 - 1) * (W + 1 - 1) * (2 * ((X + 1) * ((Y + 1) * (Z + 1))))
        - ((U + 1) * (X + 1) - 1) * (((V + 1) * (Y + 1) - 1) * ((W + 1) * (Z + 1) - 1)) := by lib_int
    rw [this, e]; lib_int
  exact LibASigmaPrime.ne_zero_sum (Nat.le_refl 1) (Int.ofNat.inj key)

/-- **No number with exactly three prime factors, all at least 5, is perfect.** -/
theorem three_primes_not_perfect {P Q R : Nat} (hp : LibPrimePow.Prime (P + 5)) (hq : LibPrimePow.Prime (Q + 5))
    (hr : LibPrimePow.Prime (R + 5)) (hpq : P + 5 ≠ Q + 5) (hpr : P + 5 ≠ R + 5) (hqr : Q + 5 ≠ R + 5) (a b c : Nat) :
    LibDivFun.sig intR 1 ((P + 5) ^ a * ((Q + 5) ^ b * (R + 5) ^ c))
      ≠ 2 * (((P + 5) ^ a * ((Q + 5) ^ b * (R + 5) ^ c) : Nat) : Int) :=
  three_not_perfect_of (P := P + 4) (Q := Q + 4) (R := R + 4) hp hq hr hpq hpr hqr
    (P * Q * R + 3 * (P * Q + P * R + Q * R) + 7 * (P + Q + R) + 3) (by lib_nat) a b c

/-- **3 q^b r^c with 7 ≤ q, 11 ≤ r is not perfect.** -/
theorem three_7_11_not_perfect {Q R : Nat} (hq : LibPrimePow.Prime (Q + 7)) (hr : LibPrimePow.Prime (R + 11))
    (hqr : Q + 7 ≠ R + 11) (a b c : Nat) :
    LibDivFun.sig intR 1 (3 ^ a * ((Q + 7) ^ b * (R + 11) ^ c))
      ≠ 2 * ((3 ^ a * ((Q + 7) ^ b * (R + 11) ^ c) : Nat) : Int) :=
  three_not_perfect_of (P := 2) (Q := Q + 6) (R := R + 10) (LibPrimeB.prime_of_isPrimeB (by decide)) hq hr
    (fun e => Nat.noConfusion (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj e))))
    (fun e => Nat.noConfusion (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj e)))) hqr
    (Q * R + 7 * Q + 3 * R + 9) (by lib_nat) a b c

/-- **3^a 5^b r^c with 17 ≤ r is not perfect.** -/
theorem three_5_17_not_perfect {R : Nat} (hr : LibPrimePow.Prime (R + 17)) (a b c : Nat) :
    LibDivFun.sig intR 1 (3 ^ a * (5 ^ b * (R + 17) ^ c))
      ≠ 2 * ((3 ^ a * (5 ^ b * (R + 17) ^ c) : Nat) : Int) :=
  three_not_perfect_of (P := 2) (Q := 4) (R := R + 16) (LibPrimeB.prime_of_isPrimeB (by decide)) (LibPrimeB.prime_of_isPrimeB (by decide)) hr
    (fun e => Nat.noConfusion (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj e))))
    (fun e => Nat.noConfusion (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj e))))
    (fun e => Nat.noConfusion (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj e))))))
    (R + 1) (by lib_nat) a b c

end LibAOddPerfect4

#print axioms LibAOddPerfect4.ge5
#print axioms LibAOddPerfect4.cop_pow_mul
#print axioms LibAOddPerfect4.nat_cast_succ
#print axioms LibAOddPerfect4.three_not_perfect_of
#print axioms LibAOddPerfect4.three_primes_not_perfect
#print axioms LibAOddPerfect4.three_7_11_not_perfect
#print axioms LibAOddPerfect4.three_5_17_not_perfect
