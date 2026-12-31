/-
  lib/AOddOmega4.lean — T46 shared library (an odd perfect number has at least four distinct prime factors):
    omega_ge4    L = [(P_1, a_1), ...], p_i = P_i + 1 odd primes, P_1 < P_2 < ... (chainP),
                 σ(prod p_i^(a_i)) = 2 prod p_i^(a_i)  ⇒  4 ≤ |L|
                 (|L| = 0: σ(1) = 1; |L| = 1: abundancy p/(p-1) < 2 (AOddPerfectList); |L| = 2: AOddPerfect3;
                  |L| = 3: Sylvester (ANoOddPerfect3))
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.AOddEuler
import lib.AOddPerfectNo3
import lib.ANoOddPerfect3

namespace LibAOddOmega4
open DetChain LibInt LibAOddPerfectList LibAOddPerfectNo3 LibAOddEuler

theorem ne2 {P : Nat} (h : ∃ c, P = 2 * c) : P + 1 ≠ 2 := fun e => by
  obtain ⟨c, hc⟩ := h
  rw [hc] at e
  exact two_ne_odd 1 c e.symm

theorem pos1 {P : Nat} (hp : LibPrimePow.Prime (P + 1)) : 1 ≤ P := Nat.le_of_lt_succ hp.1

/-- **An odd perfect number has at least four distinct prime factors.** -/
theorem omega_ge4 : ∀ (L : List (Nat × Nat)), primesP L → chainP L → oddsP L →
    LibDivFun.sig intR 1 (nval L) = 2 * ((nval L : Nat) : Int) → 4 ≤ L.length
  | [], _, _, _, h => by
    have h1 : LibDivFun.sig intR 1 (nval []) = 1 := LibHeckeSigmaRel.sig_one intR
    rw [h1] at h
    exact absurd (Int.ofNat.inj h : 1 = 2 * 1) (by decide)
  | [x], hp, _, _, h => by
    have hb : pp [x] ≤ 2 * qq [x] := by
      show (x.1 + 1) * 1 ≤ 2 * (x.1 * 1)
      rw [Nat.mul_one, Nat.mul_one, show 2 * x.1 = x.1 + x.1 by lib_nat]
      exact Nat.add_le_add_left (pos1 hp.1) _
    exact absurd h (not_perfect_list x [] hp ⟨trivial, trivial⟩ hb)
  | [x, y], hp, hc, ho, h => by
    have e : nval [x, y] = (x.1 + 1) ^ x.2 * (y.1 + 1) ^ y.2 := by
      show (x.1 + 1) ^ x.2 * ((y.1 + 1) ^ y.2 * 1) = _; rw [Nat.mul_one]
    rw [e] at h
    exact absurd h (LibAOddPerfect3.two_primes_not_perfect hp.1 hp.2.1
      (fun e' => Nat.ne_of_lt hc.1 (Nat.succ.inj e')) (ne2 ho.1) (ne2 ho.2.1) x.2 y.2)
  | [x, y, z], hp, hc, ho, h => by
    have e : nval [x, y, z] = (x.1 + 1) ^ x.2 * ((y.1 + 1) ^ y.2 * (z.1 + 1) ^ z.2) := by
      show (x.1 + 1) ^ x.2 * ((y.1 + 1) ^ y.2 * ((z.1 + 1) ^ z.2 * 1)) = _; rw [Nat.mul_one]
    rw [e] at h
    exact absurd h (LibANoOddPerfect3.no_odd_perfect3 hp.1 hp.2.1 hp.2.2.1 (ne2 ho.1)
      (Nat.succ_lt_succ hc.1) (Nat.succ_lt_succ hc.2.1) x.2 y.2 z.2)
  | _ :: _ :: _ :: _ :: L, _, _, _, _ => Nat.le_add_left 4 L.length

end LibAOddOmega4

#print axioms LibAOddOmega4.omega_ge4

#print axioms LibAOddOmega4.ne2
#print axioms LibAOddOmega4.pos1
