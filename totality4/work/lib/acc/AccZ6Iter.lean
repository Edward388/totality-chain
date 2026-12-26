/-
  lib/acc/AccZ6Iter.lean — T46 shared library, P vs NP cell 5' (round 1281, linear jzs ladder L2b).
  nrm0: the starting coefficient vector (indicator of 0 in Z_6^k) has norm 1.
  nrm_iter: 4^j |a_j|^2 <= 15^j for a_j = prod_{i<j} (1 + i X^{v_i}), by iterating nrm_step.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccZ6Dp
namespace LibAccZ6Iter
open LibAccZ6Sum (sumV s6 cons tl Agree Resp sumV_congr)
open LibAccZ6Sos (NN nn_add nn_cmul)
open LibAccZ6Dp (isZ a0 A nrm nrm_step)

/-- Zero test reading digits from the bottom (matches the cons recursion of sumV). -/
def isZ' : Nat → (Nat → Nat) → Bool
  | 0, _ => true
  | k + 1, u => Nat.beq (u 0) 0 && isZ' k (tl u)

theorem band_comm (a b : Bool) : (a && b) = (b && a) := by cases a <;> cases b <;> rfl

theorem isZ'_snoc : ∀ (k : Nat) (u : Nat → Nat), isZ' (k + 1) u = (isZ' k u && Nat.beq (u k) 0)
  | 0, u => band_comm _ _
  | k + 1, u => by
    show (Nat.beq (u 0) 0 && isZ' (k + 1) (tl u)) = ((Nat.beq (u 0) 0 && isZ' k (tl u)) && Nat.beq (u (k + 1)) 0)
    rw [isZ'_snoc k (tl u)]
    cases Nat.beq (u 0) 0 <;> rfl

theorem isZ_eq : ∀ (k : Nat) (u : Nat → Nat), isZ k u = isZ' k u
  | 0, _ => rfl
  | k + 1, u => by
    show (Nat.beq (u k) 0 && isZ k u) = isZ' (k + 1) u
    rw [isZ_eq k u, isZ'_snoc, band_comm]

theorem sumV_zero : ∀ k : Nat, sumV k (fun _ => 0) = 0
  | 0 => rfl
  | k + 1 => by
    show s6 (fun _ => sumV k (fun _ => 0)) = 0
    rw [sumV_zero k]; rfl

theorem sum_ind : ∀ k : Nat, sumV k (fun u => cond (isZ' k u) (1 : Int) 0) = 1
  | 0 => rfl
  | k + 1 => by
    show s6 (fun d => sumV k (fun u => cond (Nat.beq d 0 && isZ' k u) (1 : Int) 0)) = 1
    show sumV k (fun u => cond (Nat.beq 0 0 && isZ' k u) (1 : Int) 0) + sumV k (fun u => cond (Nat.beq 1 0 && isZ' k u) (1 : Int) 0)
      + sumV k (fun u => cond (Nat.beq 2 0 && isZ' k u) (1 : Int) 0) + sumV k (fun u => cond (Nat.beq 3 0 && isZ' k u) (1 : Int) 0)
      + sumV k (fun u => cond (Nat.beq 4 0 && isZ' k u) (1 : Int) 0) + sumV k (fun u => cond (Nat.beq 5 0 && isZ' k u) (1 : Int) 0) = 1
    show sumV k (fun u => cond (isZ' k u) (1 : Int) 0) + sumV k (fun _ => 0) + sumV k (fun _ => 0) + sumV k (fun _ => 0)
      + sumV k (fun _ => 0) + sumV k (fun _ => 0) = 1
    rw [sum_ind k, sumV_zero k]; rfl

theorem sq01 (b : Bool) : cond b (1 : Int) 0 * cond b 1 0 + 0 * 0 = cond b 1 0 := by cases b <;> rfl

/-- **nrm0.** |a_0|^2 = 1. -/
theorem nrm0 (k : Nat) (v : Nat → Nat → Nat) : nrm k v 0 = 1 := by
  show sumV k (fun u => a0 k u * a0 k u + 0 * 0) = 1
  rw [sumV_congr k _ (fun u => cond (isZ' k u) (1 : Int) 0) (fun u => by
    show cond (isZ k u) (1 : Int) 0 * cond (isZ k u) 1 0 + 0 * 0 = _
    rw [sq01, isZ_eq])]
  exact sum_ind k

theorem step_id (P Q N M : Int) : 15 * (P - Q * N) + Q * (15 * N - 4 * M) = 15 * P - (Q * 4) * M := by lib_int

/-- **nrm_iter.** 4^j |a_j|^2 <= 15^j. -/
theorem nrm_iter (k : Nat) (v : Nat → Nat → Nat) : ∀ j : Nat,
    NN (Int.ofNat (15 ^ j) - Int.ofNat (4 ^ j) * nrm k v j)
  | 0 => by rw [nrm0]; exact ⟨0, rfl⟩
  | j + 1 => by
    have h := nn_add (nn_cmul 15 (nrm_iter k v j)) (nn_cmul (4 ^ j) (nrm_step k v j))
    rw [show Int.ofNat 15 * (Int.ofNat (15 ^ j) - Int.ofNat (4 ^ j) * nrm k v j) +
        Int.ofNat (4 ^ j) * (15 * nrm k v j - 4 * nrm k v (j + 1)) =
        15 * Int.ofNat (15 ^ j) - (Int.ofNat (4 ^ j) * 4) * nrm k v (j + 1) from step_id _ _ _ _] at h
    have e1 : Int.ofNat (15 ^ (j + 1)) = 15 * Int.ofNat (15 ^ j) := by
      show Int.ofNat (15 ^ j * 15) = Int.ofNat (15 * 15 ^ j); rw [Nat.mul_comm]
    have e2 : Int.ofNat (4 ^ (j + 1)) = Int.ofNat (4 ^ j) * 4 := rfl
    rw [e1, e2]; exact h

end LibAccZ6Iter

#print axioms LibAccZ6Iter.band_comm
#print axioms LibAccZ6Iter.isZ'_snoc
#print axioms LibAccZ6Iter.isZ_eq
#print axioms LibAccZ6Iter.sumV_zero
#print axioms LibAccZ6Iter.sum_ind
#print axioms LibAccZ6Iter.sq01
#print axioms LibAccZ6Iter.nrm0
#print axioms LibAccZ6Iter.step_id
#print axioms LibAccZ6Iter.nrm_iter
