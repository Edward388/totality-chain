import lib.acc.AccOrApprox
/-
  lib/acc/AccSubEnum.lean — T46 shared library, P vs NP cell 5' (round 447, Smolensky lemma part 11: numbering subsets).
  sub n m is the subset of [n] with number m (low bit first: bit n-1 of the subset is the last binary digit of m,
  read with LibMod.md/dv). A sum over all subsets of [n] is the sum over m < 2^n (allsum_gsum). Helpers: gsum_add,
  gsum_pairs (pairing 2q and 2q + 1), md2 / dv2 of 2q and 2q + 1.
    gsum_add, gsum_pairs, dm2_even, dm2_odd, allsum_gsum
  Lean 4 core only, proofs by hand, no axioms.
-/
namespace LibAccSubEnum
open LibMod
open LibAccDeg3 (upd)
open LibAccDep2Sep (gsum gsum_congr)
open LibAccOrApprox (allsum)

def sub : Nat → Nat → (Nat → Bool)
  | 0 => fun _ _ => false
  | n + 1 => fun m => upd (sub n (dv 2 m)) n (Nat.beq (md 2 m) 1)

theorem gsum_add (f g : Nat → Nat) : ∀ N, gsum (fun q => f q + g q) N = gsum f N + gsum g N
  | 0 => rfl
  | N + 1 => by
    show gsum (fun q => f q + g q) N + (f N + g N) = gsum f N + f N + (gsum g N + g N)
    rw [gsum_add f g N]
    generalize gsum f N = a
    generalize gsum g N = b
    generalize f N = c
    generalize g N = d
    lib_nat

theorem gsum_pairs (g : Nat → Nat) : ∀ N, gsum g (2 * N) = gsum (fun q => g (2 * q) + g (2 * q + 1)) N
  | 0 => rfl
  | N + 1 => by
    show gsum g (2 * N) + g (2 * N) + g (2 * N + 1) = gsum (fun q => g (2 * q) + g (2 * q + 1)) N + (g (2 * N) + g (2 * N + 1))
    rw [gsum_pairs g N, Nat.add_assoc]

theorem dm2_even (q : Nat) : md 2 (2 * q) = 0 ∧ dv 2 (2 * q) = q :=
  md_unique (by decide : 0 < 2) (Nat.add_zero _).symm

theorem dm2_odd (q : Nat) : md 2 (2 * q + 1) = 1 ∧ dv 2 (2 * q + 1) = q :=
  md_unique (by decide : 1 < 2) rfl

/-- **A sum over all subsets of [n] is a sum over the subset numbers m < 2^n.** -/
theorem allsum_gsum : ∀ (n : Nat) (F : (Nat → Bool) → Nat), allsum n F = gsum (fun m => F (sub n m)) (2 ^ n)
  | 0, F => (Nat.zero_add _).symm
  | n + 1, F => by
    show allsum n (fun s => F (upd s n false)) + allsum n (fun s => F (upd s n true)) = gsum (fun m => F (sub (n + 1) m)) (2 ^ n * 2)
    rw [allsum_gsum n, allsum_gsum n, Nat.mul_comm, gsum_pairs, ← gsum_add]
    apply gsum_congr
    intro q _
    show F (upd (sub n q) n false) + F (upd (sub n q) n true)
      = F (upd (sub n (dv 2 (2 * q))) n (Nat.beq (md 2 (2 * q)) 1)) + F (upd (sub n (dv 2 (2 * q + 1))) n (Nat.beq (md 2 (2 * q + 1)) 1))
    rw [(dm2_even q).1, (dm2_even q).2, (dm2_odd q).1, (dm2_odd q).2]
    rfl

end LibAccSubEnum

#print axioms LibAccSubEnum.gsum_add
#print axioms LibAccSubEnum.gsum_pairs
#print axioms LibAccSubEnum.dm2_even
#print axioms LibAccSubEnum.dm2_odd
#print axioms LibAccSubEnum.allsum_gsum
