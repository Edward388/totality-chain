/-
  lib/acc/AccSeedBit.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3, ACC0[p^e] case): every seed gives a
  bit. A bad seed list may leave the folded polynomial with a reading outside {0, 1}; raising it to the power p − 1
  (Fermat, p = k + 1 prime) makes the reading modulo p a bit for every seed, and keeps the bit of a good seed. So the
  top sum of AccTopSum may run over all seeds: the bad ones only contribute wrong bits, never out-of-range values.
    powZ, powP, evalI_powP       y^k and the polynomial P^k
    cong_pow                     x ≡ y (mod M)  ⇒  x^k ≡ y^k
    bit_pow                      bmod p (y^k) ∈ {0, 1} for every integer y
    powZ_bit, bit_keep           bmod p y = o ∈ {0, 1}  ⇒  bmod p (y^k) = o
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccTopSym
import lib.acc.AccFermatInd

namespace LibAccSeedBit
open LibInt LibMod LibAccEvalI LibAccBMod LibAccGateI LibAccTopMaj LibAccFermatInd

def powZ (y : Int) : Nat → Int
  | 0 => 1
  | k + 1 => powZ y k * y

def powP (P : List (Int × List Nat)) : Nat → List (Int × List Nat)
  | 0 => [(1, [])]
  | k + 1 => mulI (powP P k) P

theorem evalI_powP (P : List (Int × List Nat)) (v : Nat → Int) : ∀ k, evalI (powP P k) v = powZ (evalI P v) k
  | 0 => by show evalI [(1, [])] v = 1; rfl
  | k + 1 => by
    show evalI (mulI (powP P k) P) v = powZ (evalI P v) k * evalI P v
    rw [evalI_mulI, evalI_powP P v k]

theorem cong_pow {M x y : Int} (h : CongM M x y) : ∀ k, CongM M (powZ x k) (powZ y k)
  | 0 => cong_refl M 1
  | k + 1 => cong_mul (cong_pow h k) h

theorem powZ_ofNat (r : Nat) : ∀ k, powZ (Int.ofNat r) k = Int.ofNat (r ^ k)
  | 0 => rfl
  | k + 1 => by
    show powZ (Int.ofNat r) k * Int.ofNat r = Int.ofNat (r ^ k * r)
    rw [powZ_ofNat r k]; rfl

theorem bI01 : ∀ b : Bool, bI b = 0 ∨ bI b = 1
  | false => Or.inl rfl
  | true => Or.inr rfl

/-- **Fermat makes every reading a bit.** -/
theorem bit_pow {k : Nat} (hk : 1 ≤ k) (hq : LibZp.Prime1 k) (y : Int) :
    bmod (k + 1) (powZ y k) = 0 ∨ bmod (k + 1) (powZ y k) = 1 := by
  have hm : 0 < k + 1 := Nat.zero_lt_succ k
  have hc : CongM (Int.ofNat (k + 1)) y (Int.ofNat (emd (k + 1) y)) := ⟨eqt (k + 1) y, emd_spec hm y⟩
  have hp := cong_pow hc k
  rw [powZ_ofNat] at hp
  generalize emd (k + 1) y = r at hp
  have hf := fermat_ind hk hq r
  have hs := LibMod.spec (k + 1) (r ^ k)
  generalize md (k + 1) (r ^ k) = c at hf hs
  generalize dv (k + 1) (r ^ k) = d at hs
  match hp with
  | ⟨t, ht⟩ =>
    have e : powZ y k = Int.ofNat c + Int.ofNat (k + 1) * (Int.ofNat d + t) := by
      rw [ht, hs]
      show Int.ofNat (k + 1) * Int.ofNat d + Int.ofNat c + Int.ofNat (k + 1) * t = _
      lib_int
    rw [e, bmod_add_mul hm]
    have h2 : 2 * c ≤ k + 1 := by
      rw [hf]
      cases bI01 (modB (k + 1) r) with
      | inl h0 => rw [h0]; exact Nat.zero_le _
      | inr h1 => rw [h1]; exact Nat.succ_le_succ hk
    rw [bmod_ofNat hm h2, hf]
    cases bI01 (modB (k + 1) r) with
    | inl h0 => rw [h0]; exact Or.inl rfl
    | inr h1 => rw [h1]; exact Or.inr rfl

theorem powZ_bit (o : Bool) : ∀ k, 1 ≤ k → powZ (bInt o) k = bInt o
  | 0, h => absurd h (Nat.not_succ_le_zero 0)
  | 1, _ => by cases o <;> rfl
  | k + 2, _ => by
    show powZ (bInt o) (k + 1) * bInt o = bInt o
    rw [powZ_bit o (k + 1) (Nat.succ_le_succ (Nat.zero_le k))]
    cases o <;> rfl

/-- **A good seed keeps its bit.** -/
theorem bit_keep {k : Nat} (hk : 1 ≤ k) (y : Int) (o : Bool) (h : bmod (k + 1) y = bInt o) :
    bmod (k + 1) (powZ y k) = bInt o := by
  have hm : 0 < k + 1 := Nat.zero_lt_succ k
  match bmod_spec hm y with
  | ⟨t, ht⟩ =>
    have hc : CongM (Int.ofNat (k + 1)) y (bInt o) := ⟨-t, by rw [← h, ht]; lib_int⟩
    match cong_pow hc k with
    | ⟨u, hu⟩ =>
      rw [hu, bmod_add_mul hm, powZ_bit o k hk]
      cases o with
      | false => exact bmod_ofNat hm (Nat.zero_le _)
      | true => exact bmod_ofNat hm (Nat.succ_le_succ hk)

end LibAccSeedBit

#print axioms LibAccSeedBit.evalI_powP
#print axioms LibAccSeedBit.cong_pow
#print axioms LibAccSeedBit.powZ_ofNat
#print axioms LibAccSeedBit.bI01
#print axioms LibAccSeedBit.bit_pow
#print axioms LibAccSeedBit.powZ_bit
#print axioms LibAccSeedBit.bit_keep
