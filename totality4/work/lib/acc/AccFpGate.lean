/-
  lib/acc/AccFpGate.lean — T46 shared library, P vs NP cell 5' (round 250, route (ii) for a general prime p, attack (a)
  on W37): the MOD p gate is an exact power. For a prime p = k + 1 (LibZp.Prime1 k, k ≥ 1), the indicator of
  "s ≢ 0 (mod p)" is s^(p−1) modulo p (ind_p, via Fermat LibASigPrimeExp.fermat_md), so the value of a MOD p gate of
  window 5's AF formulas is (number of true children)^(p−1) mod p (ev_modp). This is the p-analogue of
  AccF3Gate.mod3_sq (s² for p = 3) and the first piece of the F_p Smolensky chain.
    b2n, ind_p, ev_modp
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccMod9
import lib.ASigPrimeExp

namespace LibAccFpGate
open Found.Pnp815 LibMod LibAccMod9

def b2n : Bool → Nat
  | true => 1
  | false => 0

/-- **s^(p−1) mod p is the indicator of s ≢ 0 (mod p).** -/
theorem ind_p (k : Nat) (hk : 1 ≤ k) (hq : LibZp.Prime1 k) (s : Nat) : md (k + 1) (s ^ k) = b2n (nzN (md (k + 1) s)) := by
  have hp : 0 < k + 1 := Nat.succ_pos k
  cases hr : md (k + 1) s with
  | succ r =>
    show md (k + 1) (s ^ k) = 1
    exact LibASigPrimeExp.fermat_md hk hq (by rw [hr]; exact fun e => Nat.noConfusion e)
  | zero =>
    show md (k + 1) (s ^ k) = 0
    obtain ⟨k', ek⟩ := Nat.le.dest hk
    have sn := spec (k + 1) s
    rw [hr] at sn
    have hpow : s ^ k = s ^ k' * s := by rw [← ek, Nat.add_comm]; rfl
    rw [hpow]
    have e : s ^ k' * s = (k + 1) * (s ^ k' * dv (k + 1) s) + 0 := by
      generalize s ^ k' = S
      generalize dv (k + 1) s = q at sn ⊢
      rw [sn]; lib_nat
    exact (md_unique hp e).1

/-- **The value of a MOD p gate is (number of true children)^(p−1) mod p.** -/
theorem ev_modp (k : Nat) (hk : 1 ≤ k) (hq : LibZp.Prime1 k) (x : Nat → Bool) (l : AFL) :
    b2n (evA x (.modG (k + 1) l)) = md (k + 1) (cntN x l ^ k) := by
  show b2n (nzN (cntM x (k + 1) l)) = md (k + 1) (cntN x l ^ k)
  rw [cntM_md x (k + 1) (Nat.succ_pos k), ind_p k hk hq]

end LibAccFpGate

#print axioms LibAccFpGate.ind_p
#print axioms LibAccFpGate.ev_modp
