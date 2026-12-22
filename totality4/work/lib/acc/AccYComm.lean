import lib.acc.AccYFold
/-
  lib/acc/AccYComm.lean — T46 shared library, P vs NP cell 5' (round 444, Smolensky lemma part 8: sum exchange and
  shifts). Sums over subsets can be exchanged (allsum_comm); for F reading only the first n positions, the sum is
  invariant under the shift S ↦ S xor T (xor_shift); and |U| ≤ |S| + |S xor U| (sz_tri).
    allsum_comm, xor_upd, xor_shift, sz_tri
  Lean 4 core only, proofs by hand, no axioms.
-/
namespace LibAccYComm
open LibMod
open LibAccDeg3 (upd)
open LibAccOrApprox (allsum allsum_congr allsum_add)
open LibAccYExp (Low low_upd)
open LibAccYFold (sz)

theorem allsum_comm (m : Nat) : ∀ (n : Nat) (G : (Nat → Bool) → (Nat → Bool) → Nat),
    allsum n (fun s => allsum m (fun t => G s t)) = allsum m (fun t => allsum n (fun s => G s t))
  | 0, _ => rfl
  | n + 1, G => by
    show allsum n (fun s => allsum m (fun t => G (upd s n false) t)) + allsum n (fun s => allsum m (fun t => G (upd s n true) t))
      = allsum m (fun t => allsum n (fun s => G (upd s n false) t) + allsum n (fun s => G (upd s n true) t))
    rw [allsum_comm m n (fun s t => G (upd s n false) t), allsum_comm m n (fun s t => G (upd s n true) t), allsum_add]

theorem xor_upd (s t : Nat → Bool) (n : Nat) (b : Bool) (i : Nat) :
    xor (upd s n b i) (t i) = upd (fun j => xor (s j) (t j)) n (xor b (t n)) i := by
  show xor (cond (Nat.beq i n) b (s i)) (t i) = cond (Nat.beq i n) (xor b (t n)) (xor (s i) (t i))
  cases e : Nat.beq i n with
  | false => rfl
  | true => rw [Nat.eq_of_beq_eq_true e]; rfl

/-- **Shift invariance: for F reading only the first n positions, S ↦ S xor T does not change the sum.** -/
theorem xor_shift : ∀ (n : Nat) (F : (Nat → Bool) → Nat) (t : Nat → Bool), Low n F →
    allsum n (fun s => F (fun i => xor (s i) (t i))) = allsum n F
  | 0, F, t, hF => hF _ _ (fun _ h => absurd h (Nat.not_lt_zero _))
  | n + 1, F, t, hF => by
    show allsum n (fun s => F (fun i => xor (upd s n false i) (t i))) + allsum n (fun s => F (fun i => xor (upd s n true i) (t i)))
      = allsum n (fun s => F (upd s n false)) + allsum n (fun s => F (upd s n true))
    have k : ∀ b, allsum n (fun s => F (fun i => xor (upd s n b i) (t i)))
        = allsum n (fun s => F (upd s n (xor b (t n)))) := fun b => by
      rw [allsum_congr n _ (fun s => F (upd (fun j => xor (s j) (t j)) n (xor b (t n)))) (fun s =>
        hF _ _ (fun i _ => xor_upd s t n b i))]
      exact xor_shift n (fun s => F (upd s n (xor b (t n)))) t (low_upd n F hF _)
    rw [k false, k true]
    cases t n with
    | false => rfl
    | true => exact Nat.add_comm _ _

/-- **Size triangle inequality.** -/
theorem sz_tri (s u : Nat → Bool) : ∀ n, sz u n ≤ sz s n + sz (fun i => xor (s i) (u i)) n
  | 0 => Nat.le_refl 0
  | n + 1 => by
    show sz u n + cond (u n) 1 0 ≤ sz s n + cond (s n) 1 0 + (sz (fun i => xor (s i) (u i)) n + cond (xor (s n) (u n)) 1 0)
    have ih := sz_tri s u n
    have e : sz s n + cond (s n) 1 0 + (sz (fun i => xor (s i) (u i)) n + cond (xor (s n) (u n)) 1 0)
        = (sz s n + sz (fun i => xor (s i) (u i)) n) + (cond (s n) 1 0 + cond (xor (s n) (u n)) 1 0) := by
      generalize sz s n = a
      generalize sz (fun i => xor (s i) (u i)) n = b
      generalize cond (s n) 1 0 = c
      generalize cond (xor (s n) (u n)) 1 0 = d
      lib_nat
    rw [e]
    apply Nat.add_le_add ih
    cases s n <;> cases u n <;> decide

end LibAccYComm

#print axioms LibAccYComm.allsum_comm
#print axioms LibAccYComm.xor_upd
#print axioms LibAccYComm.xor_shift
#print axioms LibAccYComm.sz_tri
