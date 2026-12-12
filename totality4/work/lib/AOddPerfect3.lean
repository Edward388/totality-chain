/-
  lib/AOddPerfect3.lean — T46 shared library (for agent1/agent2 (odd perfect numbers have ≥ 3 prime factors)):
    ipow_nat        ipow (n : Int) e = n^e
    sig_closed1     p prime:  (p − 1) σ(p^a) = p · p^a − 1
    ge3             p prime, p ≠ 2  ⇒  p = P + 3
    two_primes_not_perfect   p ≠ q primes, both ≠ 2:  σ(p^a q^b) ≠ 2 p^a q^b
                    (an odd perfect number has at least three distinct prime factors)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.AEulerOdd

namespace LibAOddPerfect3
open DetChain LibInt LibARSPos LibADconvGe LibASigmaClosed

theorem ipow_nat (n : Nat) : ∀ e, ipow (n : Int) e = ((n ^ e : Nat) : Int)
  | 0 => rfl
  | e + 1 => by show ipow (n : Int) e * (n : Int) = ((n ^ e * n : Nat) : Int); rw [ipow_nat n e]; rfl

theorem sig_closed1 {p : Nat} (hp : LibPrimePow.Prime p) (a : Nat) :
    ((p : Int) - 1) * LibDivFun.sig intR 1 (p ^ a) = (p : Int) * ((p ^ a : Nat) : Int) - 1 := by
  have h := sigk_closed hp 1 a
  rw [LibASym2Prime.pow_one', ipow_nat] at h
  rw [h]; show ((p ^ a * p : Nat) : Int) - 1 = _
  show ((p ^ a : Nat) : Int) * (p : Int) - 1 = _
  generalize ((p ^ a : Nat) : Int) = X; generalize (p : Int) = P; lib_int

theorem ge3 {p : Nat} (hp : LibPrimePow.Prime p) (h2 : p ≠ 2) : ∃ P, p = P + 3 := by
  obtain ⟨k, hk⟩ := Nat.le.dest hp.1
  cases k with
  | zero => exact absurd hk.symm h2
  | succ k => exact ⟨k, by rw [← hk]; generalize k = K; lib_nat⟩

/-- **No number with exactly two odd prime factors is perfect.** -/
theorem two_primes_not_perfect {p q : Nat} (hp : LibPrimePow.Prime p) (hq : LibPrimePow.Prime q) (hpq : p ≠ q)
    (hp2 : p ≠ 2) (hq2 : q ≠ 2) (a b : Nat) :
    LibDivFun.sig intR 1 (p ^ a * q ^ b) ≠ 2 * ((p ^ a * q ^ b : Nat) : Int) := fun h => by
  have hp0 : 0 < p := Nat.lt_trans Nat.zero_lt_one hp.1
  have hq0 : 0 < q := Nat.lt_trans Nat.zero_lt_one hq.1
  rw [LibASigmaHecke.sig_mul_cop 1 (LibMobiusPow.pw_pos hp0 a) (LibMobiusPow.pw_pos hq0 b)
    (LibATwoPrimes.cop_two_pows hp hq hpq a b)] at h
  have hA := sig_closed1 hp a
  have hB := sig_closed1 hq b
  obtain ⟨X', hX⟩ := Nat.le.dest (LibMobiusPow.pw_pos hp0 a)
  obtain ⟨Y', hY⟩ := Nat.le.dest (LibMobiusPow.pw_pos hq0 b)
  obtain ⟨P, hP⟩ := ge3 hp hp2
  obtain ⟨Q, hQ⟩ := ge3 hq hq2
  have hXY : ((p ^ a * q ^ b : Nat) : Int) = ((p ^ a : Nat) : Int) * ((q ^ b : Nat) : Int) := rfl
  rw [hXY] at h
  generalize LibDivFun.sig intR 1 (p ^ a) = A at hA h
  generalize LibDivFun.sig intR 1 (q ^ b) = B at hB h
  have hX2 : ((p ^ a : Nat) : Int) = (X' : Int) + 1 := by
    rw [← hX]; show ((1 + X' : Nat) : Int) = _; rw [Nat.add_comm]; rfl
  have hY2 : ((q ^ b : Nat) : Int) = (Y' : Int) + 1 := by
    rw [← hY]; show ((1 + Y' : Nat) : Int) = _; rw [Nat.add_comm]; rfl
  rw [hX2] at hA h; rw [hY2] at hB h
  rw [hP] at hA; rw [hQ] at hB
  have hA' : ((P : Int) + 3 - 1) * A = ((P : Int) + 3) * ((X' : Int) + 1) - 1 := hA
  have hB' : ((Q : Int) + 3 - 1) * B = ((Q : Int) + 3) * ((Y' : Int) + 1) - 1 := hB
  have h' : A * B = 2 * (((X' : Int) + 1) * ((Y' : Int) + 1)) := h
  -- one of P, Q is positive
  have hPQ : ∃ K : Nat, (P : Int) * (Q : Int) + (P : Int) + (Q : Int) - 1 = (K : Int) := by
    cases P with
    | succ P' => exact ⟨P' * Q + P' + Q + Q, by
        show ((P' : Int) + 1) * (Q : Int) + ((P' : Int) + 1) + (Q : Int) - 1 = (P' : Int) * (Q : Int) + (P' : Int) + (Q : Int) + (Q : Int)
        generalize (P' : Int) = U; generalize (Q : Int) = V; lib_int⟩
    | zero =>
      cases Q with
      | zero => exact absurd (hP.trans hQ.symm) hpq
      | succ Q' => exact ⟨Q', by
          show (0 : Int) * ((Q' : Int) + 1) + 0 + ((Q' : Int) + 1) - 1 = (Q' : Int)
          generalize (Q' : Int) = V; lib_int⟩
  obtain ⟨K, hK⟩ := hPQ
  have key : ((1 + ((X' + 1) * (Y' + 1) * K + (P + 3) * X' + P + 1 + (Q + 3) * (Y' + 1)) : Nat) : Int) = 0 := by
    show 1 + (((X' : Int) + 1) * ((Y' : Int) + 1) * (K : Int) + ((P : Int) + 3) * (X' : Int) + (P : Int) + 1 +
      ((Q : Int) + 3) * ((Y' : Int) + 1)) = 0
    rw [← hK]
    have e : ((P : Int) + 3 - 1) * ((Q : Int) + 3 - 1) * (A * B) = (((P : Int) + 3 - 1) * A) * (((Q : Int) + 3 - 1) * B) := by
      generalize A = A1; generalize B = B1; generalize (P : Int) = U; generalize (Q : Int) = V; lib_int
    rw [h', hA', hB'] at e
    generalize (X' : Int) = X at e ⊢; generalize (Y' : Int) = Y at e ⊢
    generalize (P : Int) = U at e ⊢; generalize (Q : Int) = V at e ⊢
    have : 1 + ((X + 1) * (Y + 1) * (U * V + U + V - 1) + (U + 3) * X + U + 1 + (V + 3) * (Y + 1)) =
      (U + 3 - 1) * (V + 3 - 1) * (2 * ((X + 1) * (Y + 1))) - ((U + 3) * (X + 1) - 1) * ((V + 3) * (Y + 1) - 1) := by lib_int
    rw [this, e]; lib_int
  exact LibASigmaPrime.ne_zero_sum (Nat.le_refl 1) (Int.ofNat.inj key)

end LibAOddPerfect3

#print axioms LibAOddPerfect3.ipow_nat
#print axioms LibAOddPerfect3.sig_closed1
#print axioms LibAOddPerfect3.ge3
#print axioms LibAOddPerfect3.two_primes_not_perfect
