/-
  lib/AJInert.lean — T46 shared library (G2546–G2547, for agent1 (local factors of ψ^j at inert primes; Ramanujan bound)):
    aJ_q_even     q inert:  aJ_j(q^{2i}) = (aS(q²)^j)^i,  aS(q²) = ±(q, 0)
    aJ_q_odd      q inert:  aJ_j(q^{2i+1}) = 0
    powI_nat      powI p j = p^j
    aJ_bound      split p:  |aJ_j(p)|² ≤ 4 p^j  (Nat form, from the exact identity aJ_j(p)² + d v² = 4 p^j)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.AJWeil
import lib.AJMult2

namespace LibAJInert
open LibInt LibGcd LibNormPiA LibNormCS LibPowCover LibResNorm LibSignTable LibNormalize LibASum LibARec
  LibAHeckeJ LibFactorStrict LibInertA LibAPn LibAJMult2 LibAQn LibAJWeil LibAMult LibAQPow

/-- **ψ^j at even powers of an inert prime.** -/
theorem aJ_q_even (k e j : Nat) (h1d : 1 < e + 1) (hp : primeT (e + 1) = true) (hn : negT (e + 1) = true)
    (hpm : pmT (e + 1) = true) (hK : 4 * ((k + 2 : Nat) : Int) - 1 = ((e + 1 : Nat) : Int))
    (q : Nat) (h1 : 1 < q) (hI : Inert ((k + 2 : Nat) : Int) q) (hqd : ¬ IDv ((e + 1 : Nat) : Int) (q : Int)) (i : Nat) :
    aJ k e j (pN (q * q) i) = pw ((k + 2 : Nat) : Int) (pw ((k + 2 : Nat) : Int) (aS k e (q * q)) j) i ∧
    (aS k e (q * q) = ((q : Int), 0) ∨ aS k e (q * q) = neg ((q : Int), 0)) := by
  refine ⟨?_, (qqn_mem k e h1d hp hn hpm hK q h1 hI hqd 1).1⟩
  have h := aJ_qpow_even k e j h1d hp hn hpm hK q h1 hI hqd i 1
  rw [Nat.mul_one, aJ_one' k e j h1d hn, mul_comm, one_mul', aJ_qq k e j h1d hp hn hpm hK q h1 hI hqd] at h
  exact h

/-- **ψ^j vanishes at odd powers of an inert prime.** -/
theorem aJ_q_odd (k e j : Nat) (h1d : 1 < e + 1) (hp : primeT (e + 1) = true) (hn : negT (e + 1) = true)
    (hpm : pmT (e + 1) = true) (hK : 4 * ((k + 2 : Nat) : Int) - 1 = ((e + 1 : Nat) : Int))
    (q : Nat) (h1 : 1 < q) (hI : Inert ((k + 2 : Nat) : Int) q) (hqd : ¬ IDv ((e + 1 : Nat) : Int) (q : Int)) (i : Nat) :
    aJ k e j (pN (q * q) i * q) = (0, 0) := by
  have hq1 : ¬ q ∣ 1 := fun ⟨c, hc⟩ => by
    cases c with
    | zero => rw [Nat.mul_zero] at hc; exact Nat.noConfusion hc
    | succ c =>
      have : q ≤ 1 := by rw [hc]; exact Nat.le_mul_of_pos_right q (Nat.succ_pos c)
      exact absurd (Nat.lt_of_lt_of_le h1 this) (Nat.lt_irrefl 1)
  have h := aJ_qpow_odd k e j h1d hp hn hpm hK q h1 hI hqd i 1 hq1
  rw [Nat.mul_one] at h
  exact h

theorem powI_nat (p : Nat) : ∀ j, powI (p : Int) j = ((p ^ j : Nat) : Int)
  | 0 => rfl
  | j + 1 => by
    show (p : Int) * powI (p : Int) j = ((p ^ j * p : Nat) : Int)
    rw [powI_nat p j]
    show _ = ((p ^ j : Nat) : Int) * (p : Int)
    lib_int

/-- **Ramanujan bound for ψ^j** (Nat form). -/
theorem aJ_bound (k e j : Nat) (h1 : 1 < e + 1) (hp : primeT (e + 1) = true) (hn : negT (e + 1) = true)
    (hpm : pmT (e + 1) = true) (hK : 4 * ((k + 2 : Nat) : Int) - 1 = ((e + 1 : Nat) : Int)) {p : Nat}
    (hP : ∀ d, d ∣ p → d = 1 ∨ d = p) (hp1 : 1 < p) (hpd : p ≠ e + 1) (x y : Int)
    (hxy : N ((k + 2 : Nat) : Int) x y = (p : Int)) (hπ : Nrm (e + 1) ((k + 2 : Nat) : Int) (x, y)) :
    (aJ k e j p).1.natAbs * (aJ k e j p).1.natAbs ≤ 4 * p ^ j := by
  obtain ⟨v, h⟩ := aJ_weil k e j h1 hp hn hpm hK hP hp1 hpd x y hxy hπ
  generalize (aJ k e j p).1 = A at h ⊢
  have eN : A.natAbs * A.natAbs + (e + 1) * (v.natAbs * v.natAbs) = 4 * p ^ j := by
    apply Int.ofNat.inj
    have e1 : ((A.natAbs * A.natAbs : Nat) : Int) = A * A := Int.natAbs_mul_self
    have e2 : ((v.natAbs * v.natAbs : Nat) : Int) = v * v := Int.natAbs_mul_self
    show ((A.natAbs * A.natAbs : Nat) : Int) + ((e + 1 : Nat) : Int) * ((v.natAbs * v.natAbs : Nat) : Int)
      = (4 : Int) * ((p ^ j : Nat) : Int)
    rw [e1, e2, ← powI_nat, ← h]
  rw [← eN]
  exact Nat.le_add_right _ _

end LibAJInert

#print axioms LibAJInert.aJ_q_even
#print axioms LibAJInert.aJ_q_odd
#print axioms LibAJInert.powI_nat
#print axioms LibAJInert.aJ_bound
