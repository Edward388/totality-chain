/-
  lib/acc/AccAmpMod.lean — T46 shared library, ACC0 groundwork (P vs NP step 3, Beigel–Tarui): Fermat followed by
  amplification. For a prime p = k + 1 and a count c, the integer ampN j (c^k) is the 0/1 value of the MOD p gate on
  c modulo p^(2^j) (lib/acc/AccFermatInd, lib/acc/AccModAmp).
    amp_mod_gate     ∃ t, ampN j (c^k) = bI (modB p c) + t · p^(2^j)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccModAmp
import lib.acc.AccFermatInd

namespace LibAccAmpMod
open LibMod LibInt LibAccModAmp LibAccFermatInd

theorem ofNat_split (p q b : Nat) : (Int.ofNat (p * q + b)) = Int.ofNat b + Int.ofNat q * Int.ofNat p := by
  show Int.ofNat (p * q) + Int.ofNat b = _
  show Int.ofNat p * Int.ofNat q + Int.ofNat b = _
  generalize Int.ofNat p = x; generalize Int.ofNat q = y; generalize Int.ofNat b = z; lib_int

/-- **Fermat then amplification: the MOD p gate as a 0/1 value modulo p^(2^j).** -/
theorem amp_mod_gate {k : Nat} (hk : 1 ≤ k) (hq : LibZp.Prime1 k) (c j : Nat) :
    ∃ t : Int, ampN j (Int.ofNat (c ^ k)) = Int.ofNat (bI (modB (k + 1) c)) + t * sqN (Int.ofNat (k + 1)) j := by
  have hs := spec (k + 1) (c ^ k)
  rw [fermat_ind hk hq c] at hs
  have e := congrArg Int.ofNat hs
  rw [ofNat_split] at e
  cases hb : modB (k + 1) c with
  | false =>
    rw [hb] at e
    have e' : Int.ofNat (c ^ k) = Int.ofNat (dv (k + 1) (c ^ k)) * Int.ofNat (k + 1) := by
      rw [e]; show (0 : Int) + _ = _; generalize Int.ofNat (dv (k + 1) (c ^ k)) * Int.ofNat (k + 1) = a; lib_int
    match ampN_zero (Int.ofNat (k + 1)) j _ _ e' with
    | ⟨t, ht⟩ => exact ⟨t, by rw [ht]; show _ = (0 : Int) + _; generalize t * sqN (Int.ofNat (k + 1)) j = a; lib_int⟩
  | true =>
    rw [hb] at e
    match ampN_one (Int.ofNat (k + 1)) j _ _ e with
    | ⟨t, ht⟩ => exact ⟨t, ht⟩

end LibAccAmpMod

#print axioms LibAccAmpMod.ofNat_split
#print axioms LibAccAmpMod.amp_mod_gate
