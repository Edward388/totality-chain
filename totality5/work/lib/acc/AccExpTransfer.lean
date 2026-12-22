/-
  lib/acc/AccExpTransfer.lean — T46 shared library, P vs NP cell 5' (round 11, 11a of work/PNP_MAG.md; wall W3 in Lean):
  moving a fixed-polynomial lower bound for a language L_k (e.g. a Kannan / Williams diagonal language, size > n^k at
  length n) to a fixed target language along a projection of length m ≤ C·n^e (e = k + 1 + c: time n^(k+1) plus the
  reduction overhead) only gives the target exponent k/e < 1.
    exp_transfer   if every ACC0 formula for L_k at length n has more than n^k nodes, σ is a projection and
                   F'(σ-outputs) = L_k, then every formula g for F' has n^k < 2·nodes g
    exp_m          with m ≤ C·n^e also m^k ≤ C^k · (2·nodes g)^e: nodes g ≥ (m/C)^(k/e) / 2, exponent k/e < 1
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccEdSym1

namespace LibAccExpTransfer
open Found.Pnp815 LibAccNechCount LibAccNechProj LibAccAFSubst

/-- **Transfer along a projection.** -/
theorem exp_transfer (n k : Nat) (L : (Nat → Bool) → Bool)
    (hL : ∀ g : AF, (∀ x, evA x g = L x) → n ^ k < ndA g)
    (σ : Nat → AF) (hσ : ∀ i, IsLit (σ i)) (F' : (Nat → Bool) → Bool) (hF : ∀ x, F' (fun i => evA x (σ i)) = L x)
    (g : AF) (hg : ∀ x, evA x g = F' x) : n ^ k < 2 * ndA g :=
  Nat.lt_of_lt_of_le (hL (subA σ g) (fun x => by rw [ev_sub, hg, hF])) (nd_sub σ hσ g)

theorem pow_mulE (a : Nat) : ∀ b c, a ^ (b * c) = (a ^ b) ^ c
  | _, 0 => rfl
  | b, c + 1 => by
    show a ^ (b * c + b) = (a ^ b) ^ c * a ^ b
    rw [LibAccNechED.pow_add', pow_mulE a b c]

theorem mul_powE (a b : Nat) : ∀ k, (a * b) ^ k = a ^ k * b ^ k
  | 0 => rfl
  | k + 1 => by
    show (a * b) ^ k * (a * b) = a ^ k * a * (b ^ k * b)
    rw [mul_powE a b k]
    generalize a ^ k = p; generalize b ^ k = q; lib_nat

/-- **Exponent k/e in the target length.** -/
theorem exp_m (n k e m C S : Nat) (hS : n ^ k < S) (hm : m ≤ C * n ^ e) : m ^ k ≤ C ^ k * S ^ e := by
  have h1 : m ^ k ≤ (C * n ^ e) ^ k := pow_le_base _ _ _ hm
  rw [mul_powE, ← pow_mulE, Nat.mul_comm e k, pow_mulE] at h1
  exact Nat.le_trans h1 (Nat.mul_le_mul_left _ (pow_le_base _ _ _ (Nat.le_of_lt hS)))

end LibAccExpTransfer

#print axioms LibAccExpTransfer.exp_transfer
#print axioms LibAccExpTransfer.pow_mulE
#print axioms LibAccExpTransfer.mul_powE
#print axioms LibAccExpTransfer.exp_m
