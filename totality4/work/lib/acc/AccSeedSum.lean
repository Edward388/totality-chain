/-
  lib/acc/AccSeedSum.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3, ACC0[p^e] case first): seed outputs
  summed under one modulus. In a circuit whose MOD gates all use powers of one prime, the nested reading collapses to
  the outermost bmod (nest_chain); a seed value congruent to 0 or 1 modulo M is amplified by ampN j to the same bit
  modulo M^(2^j) (amp_bit); the sum over all seeds of the amplified values, read by one bmod modulo M^(2^j), is the
  exact number of seeds with output 1 as soon as 2 · #Seeds ≤ M^(2^j) (seed_sum). This replaces the per-seed digits
  of AccMajSym (window 5, REQUESTS 13:05 PST: seeds are combined by a top linear gate before the collapse).
    ChainD, nest_chain          nested bmod over m_1 | m_2 | … equals bmod m_1
    pw2, sqN_ofNat              M^(2^j) over Nat
    bz, amp_bit                 v = b + t M  ⇒  ampN j v = b + t' M^(2^j)
    sumA, cntB, sum_amp         Σ ampN j v_σ = #{σ : b_σ} + T · M^(2^j)
    seed_sum                    bmod (M^(2^j)) (Σ ampN j v_σ) = #{σ : b_σ}  when 2 #Seeds ≤ M^(2^j)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccSmallBias
import lib.acc.AccModAmp
import lib.acc.AccBMod
import lib.acc.AccDepthSeed

namespace LibAccSeedSum
open LibInt LibAccModAmp LibAccBMod LibAccDepthSeed

/-- each modulus divides the next (outermost first), all positive. -/
def ChainD : List Nat → Prop
  | [] => True
  | [M] => 0 < M
  | M :: M' :: Ms => (∃ c, M' = M * c) ∧ 0 < M ∧ ChainD (M' :: Ms)

theorem chain_pos : ∀ {M : Nat} {Ms : List Nat}, ChainD (M :: Ms) → 0 < M
  | _, [], h => h
  | _, _ :: _, h => h.2.1

/-- **Single-prime collapse:** the nested reading over a divisibility chain is the outermost bmod. -/
theorem nest_chain : ∀ (M : Nat) (Ms : List Nat), ChainD (M :: Ms) → ∀ y : Int, nest (M :: Ms) y = bmod M y
  | _, [], _, _ => rfl
  | M, M' :: Ms, ⟨⟨c, hc⟩, hM, h⟩, y => by
    show bmod M (nest (M' :: Ms) y) = bmod M y
    rw [nest_chain M' Ms h y, hc]
    have h' : 0 < M * c := by rw [← hc]; exact chain_pos h
    exact bmod_bmod hM h' y

/-- M^(2^j) over Nat. -/
def pw2 (M : Nat) : Nat → Nat
  | 0 => M
  | j + 1 => pw2 M j * pw2 M j

theorem sqN_ofNat (M : Nat) : ∀ j, sqN (Int.ofNat M) j = Int.ofNat (pw2 M j)
  | 0 => rfl
  | j + 1 => by
    show sqN (Int.ofNat M) j * sqN (Int.ofNat M) j = Int.ofNat (pw2 M j * pw2 M j)
    rw [sqN_ofNat M j]; rfl

theorem pw2_pos {M : Nat} (hM : 0 < M) : ∀ j, 0 < pw2 M j
  | 0 => hM
  | j + 1 => Nat.mul_pos (pw2_pos hM j) (pw2_pos hM j)

/-- a bit as an integer. -/
def bz : Bool → Int
  | true => 1
  | false => 0

/-- **Amplified bit.** -/
theorem amp_bit (M : Int) (j : Nat) (b : Bool) (t : Int) : ∃ t' : Int, ampN j (bz b + t * M) = bz b + t' * sqN M j := by
  cases b with
  | true => exact ampN_one M j _ t rfl
  | false =>
    match ampN_zero M j (bz false + t * M) t (by show 0 + t * M = t * M; lib_int) with
    | ⟨t', h⟩ => exact ⟨t', by rw [h]; show t' * sqN M j = 0 + t' * sqN M j; lib_int⟩

/-- Σ ampN j (b + t M) over a list of seed values. -/
def sumA (M : Int) (j : Nat) : List (Bool × Int) → Int
  | [] => 0
  | (b, t) :: l => ampN j (bz b + t * M) + sumA M j l

/-- number of seeds with bit 1. -/
def cntB : List (Bool × Int) → Nat
  | [] => 0
  | (b, _) :: l => cond b (cntB l + 1) (cntB l)

def lenB : List (Bool × Int) → Nat
  | [] => 0
  | _ :: l => lenB l + 1

theorem cntB_le : ∀ l : List (Bool × Int), cntB l ≤ lenB l
  | [] => Nat.le_refl 0
  | (true, _) :: l => Nat.succ_le_succ (cntB_le l)
  | (false, _) :: l => Nat.le_succ_of_le (cntB_le l)

theorem sum_amp (M : Int) (j : Nat) : ∀ l : List (Bool × Int), ∃ T : Int, sumA M j l = Int.ofNat (cntB l) + T * sqN M j
  | [] => ⟨0, by show (0 : Int) = 0 + 0 * sqN M j; lib_int⟩
  | (b, t) :: l =>
    match amp_bit M j b t, sum_amp M j l with
    | ⟨u, hu⟩, ⟨T, hT⟩ => ⟨u + T, by
        show ampN j (bz b + t * M) + sumA M j l = Int.ofNat (cond b (cntB l + 1) (cntB l)) + (u + T) * sqN M j
        rw [hu, hT]
        cases b with
        | true =>
          show 1 + u * sqN M j + (Int.ofNat (cntB l) + T * sqN M j) = Int.ofNat (cntB l) + 1 + (u + T) * sqN M j
          lib_int
        | false =>
          show 0 + u * sqN M j + (Int.ofNat (cntB l) + T * sqN M j) = Int.ofNat (cntB l) + (u + T) * sqN M j
          lib_int⟩

/-- **Seed sum under one modulus:** the amplified seed values summed and read once modulo M^(2^j) count the seeds
with output 1, as soon as 2 · #Seeds ≤ M^(2^j). -/
theorem seed_sum (M : Nat) (hM : 0 < M) (j : Nat) (l : List (Bool × Int)) (hS : 2 * lenB l ≤ pw2 M j) :
    bmod (pw2 M j) (sumA (Int.ofNat M) j l) = Int.ofNat (cntB l) := by
  match sum_amp (Int.ofNat M) j l with
  | ⟨T, hT⟩ =>
    rw [hT, sqN_ofNat, show Int.ofNat (cntB l) + T * Int.ofNat (pw2 M j) = Int.ofNat (cntB l) + Int.ofNat (pw2 M j) * T by lib_int,
      bmod_add_mul (pw2_pos hM j)]
    exact bmod_ofNat (pw2_pos hM j) (Nat.le_trans (Nat.mul_le_mul_left 2 (cntB_le l)) hS)

end LibAccSeedSum

#print axioms LibAccSeedSum.chain_pos
#print axioms LibAccSeedSum.nest_chain
#print axioms LibAccSeedSum.sqN_ofNat
#print axioms LibAccSeedSum.pw2_pos
#print axioms LibAccSeedSum.amp_bit
#print axioms LibAccSeedSum.cntB_le
#print axioms LibAccSeedSum.sum_amp
#print axioms LibAccSeedSum.seed_sum
