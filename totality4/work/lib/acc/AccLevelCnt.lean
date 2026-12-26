/-
  lib/acc/AccLevelCnt.lean — T46 shared library, P vs NP cell 5' (round 1410, wall W67 route V2, piece 2 of fk_exp).
  **Counting sets by level.** nT k c is the number of subsets T of a k-set with c |T| = true (first element out, then
  in: nT (k+1) c = nT k c + nT k (c ∘ succ)). win_cnt: if no two consecutive nonempty levels both fail
  (c t || c (t+1) for t >= 1), then nT (k+1) c + 1 >= 2^k. With AccWalsh4.walsh_b2_win this says that at least
  2^(k-1) - 1 of the subsets of a k-set carry a nonzero F_3 Walsh coefficient of the second count bit.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccWalsh4
namespace LibAccLevelCnt
set_option autoImplicit false

def ind (b : Bool) : Nat := cond b 1 0

/-- Number of subsets T of a k-set with c |T| = true. -/
def nT : Nat → (Nat → Bool) → Nat
  | 0, c => ind (c 0)
  | k + 1, c => nT k c + nT k (fun t => c (t + 1))

theorem nT_mono : ∀ (k : Nat) (f g : Nat → Bool), (∀ t, f t = true → g t = true) → nT k f ≤ nT k g
  | 0, f, g, h => by
    show ind (f 0) ≤ ind (g 0)
    cases hf : f 0 with
    | false => exact Nat.zero_le _
    | true => rw [h 0 hf]; exact Nat.le_refl 1
  | k + 1, f, g, h =>
    Nat.add_le_add (nT_mono k f g h) (nT_mono k (fun t => f (t + 1)) (fun t => g (t + 1)) (fun t ht => h (t + 1) ht))

theorem nT_or : ∀ (k : Nat) (f g : Nat → Bool), nT k (fun t => f t || g t) ≤ nT k f + nT k g
  | 0, f, g => by
    show ind (f 0 || g 0) ≤ ind (f 0) + ind (g 0)
    cases f 0 <;> cases g 0 <;> decide
  | k + 1, f, g => by
    show nT k (fun t => f t || g t) + nT k (fun t => f (t + 1) || g (t + 1)) ≤
      nT k f + nT k (fun t => f (t + 1)) + (nT k g + nT k (fun t => g (t + 1)))
    have h1 := nT_or k f g
    have h2 := nT_or k (fun t => f (t + 1)) (fun t => g (t + 1))
    refine Nat.le_trans (Nat.add_le_add h1 h2) (Nat.le_of_eq ?_)
    generalize nT k f = A
    generalize nT k g = B
    generalize nT k (fun t => f (t + 1)) = C
    generalize nT k (fun t => g (t + 1)) = D
    lib_nat

theorem nT_true : ∀ k, nT k (fun _ => true) = 2 ^ k
  | 0 => rfl
  | k + 1 => by
    show nT k (fun _ => true) + nT k (fun _ => true) = 2 ^ k * 2
    rw [nT_true k]
    generalize 2 ^ k = P
    lib_nat

/-- nonempty sets: nT k (t ≠ 0) + 1 = 2^k. -/
theorem nT_pos : ∀ k, nT k (fun t => !Nat.beq t 0) + 1 = 2 ^ k
  | 0 => rfl
  | k + 1 => by
    show nT k (fun t => !Nat.beq t 0) + nT k (fun t => !Nat.beq (t + 1) 0) + 1 = 2 ^ k * 2
    have e : nT k (fun t => !Nat.beq (t + 1) 0) = 2 ^ k := nT_true k
    rw [e, Nat.add_right_comm, nT_pos k]
    generalize 2 ^ k = P
    lib_nat

/-- **win_cnt**: if c t || c (t+1) for every t >= 1, then nT (k+1) c + 1 >= 2^k. -/
theorem win_cnt (c : Nat → Bool) (hw : ∀ t, (c (t + 1) || c (t + 2)) = true) (k : Nat) :
    2 ^ k ≤ nT (k + 1) c + 1 := by
  rw [← nT_pos k]
  apply Nat.add_le_add_right
  show nT k (fun t => !Nat.beq t 0) ≤ nT k c + nT k (fun t => c (t + 1))
  refine Nat.le_trans (nT_mono k _ (fun t => c t || c (t + 1)) ?_) (nT_or k c (fun t => c (t + 1)))
  intro t ht
  match t with
  | 0 => exact absurd ht (by decide)
  | s + 1 => exact hw s

end LibAccLevelCnt

#print axioms LibAccLevelCnt.ind
#print axioms LibAccLevelCnt.nT
#print axioms LibAccLevelCnt.nT_mono
#print axioms LibAccLevelCnt.nT_or
#print axioms LibAccLevelCnt.nT_true
#print axioms LibAccLevelCnt.nT_pos
#print axioms LibAccLevelCnt.win_cnt
