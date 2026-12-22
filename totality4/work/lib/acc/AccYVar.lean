import lib.acc.AccYMulS
import lib.acc.AccDegGate
/-
  lib/acc/AccYVar.lean — T46 shared library, P vs NP cell 5' (round 446, Smolensky lemma part 10: input bits).
  An input bit x_i (i < n) is 2 + y_i mod 3, so it has ±1 support degree 1 (ysl_var). The singleton sum gives y_i
  (sing_sum); sz_pos: a set containing i < n has size ≥ 1.
    sz_pos, sing_sum, ysl_var
  Lean 4 core only, proofs by hand, no axioms.
-/
namespace LibAccYVar
open LibMod
open LibAccDeg3 (upd)
open LibAccOrApprox (allsum allsum_congr allsum_add upd_at)
open LibAccOrAmp (allsum_mulc)
open LibAccYExp (yv ymon ymon_succ)
open LibAccYFold (sz ble_false)
open LibAccYSupp (allsum_zero const_sum sz_upd)
open LibAccYMulS (YSL sz_congr)

theorem sz_pos (s : Nat → Bool) (i : Nat) (hs : s i = true) : ∀ n, i < n → 1 ≤ sz s n
  | 0, h => absurd h (Nat.not_lt_zero _)
  | n + 1, h => by
    show 1 ≤ sz s n + cond (s n) 1 0
    match Nat.lt_or_ge i n with
    | .inl l => exact Nat.le_trans (sz_pos s i hs n l) (Nat.le_add_right _ _)
    | .inr g =>
      have : i = n := Nat.le_antisymm (Nat.le_of_lt_succ h) g
      rw [← this, hs]
      exact Nat.le_add_left 1 _

theorem sing_sum (x : Nat → Bool) (i : Nat) : ∀ n, i < n →
    allsum n (fun s => cond (s i && Nat.beq (sz s n) 1) 1 0 * ymon s x n) = yv (x i)
  | 0, h => absurd h (Nat.not_lt_zero _)
  | n + 1, h => by
    have eF : ∀ b s, cond (upd s n b i && Nat.beq (sz (upd s n b) (n + 1)) 1) 1 0 * ymon (upd s n b) x (n + 1)
        = cond (upd s n b i && Nat.beq (sz s n + cond b 1 0) 1) 1 0 * (ymon s x n * cond b (yv (x n)) 1) := fun b s => by
      show cond (upd s n b i && Nat.beq (sz (upd s n b) n + cond (upd s n b n) 1 0) 1) 1 0 * ymon (upd s n b) x (n + 1) = _
      rw [ymon_succ, sz_upd s n b n (Nat.le_refl n), upd_at]
    show allsum n (fun s => cond (upd s n false i && Nat.beq (sz (upd s n false) (n + 1)) 1) 1 0 * ymon (upd s n false) x (n + 1))
      + allsum n (fun s => cond (upd s n true i && Nat.beq (sz (upd s n true) (n + 1)) 1) 1 0 * ymon (upd s n true) x (n + 1))
      = yv (x i)
    rw [allsum_congr n _ _ (eF false), allsum_congr n _ _ (eF true)]
    match Nat.lt_or_ge i n with
    | .inl l =>
      have hb : ∀ b s, upd s n b i = s i := fun b s => by
        show cond (Nat.beq i n) b (s i) = s i
        rw [LibAccMod2Affine.beq_ne (Nat.ne_of_lt l)]
        rfl
      have z : ∀ s, cond (upd s n true i && Nat.beq (sz s n + cond true 1 0) 1) 1 0 * (ymon s x n * cond true (yv (x n)) 1) = 0 :=
        fun s => by
        rw [hb]
        cases e : s i with
        | false => exact Nat.zero_mul _
        | true =>
          match Nat.le.dest (sz_pos s i e n l) with
          | ⟨k, hk⟩ =>
            have : sz s n = k + 1 := hk.symm.trans (Nat.add_comm 1 k)
            rw [this]
            exact Nat.zero_mul _
      rw [allsum_congr n _ (fun s => cond (s i && Nat.beq (sz s n) 1) 1 0 * ymon s x n) (fun s => by
          rw [hb]
          show cond (s i && Nat.beq (sz s n + 0) 1) 1 0 * (ymon s x n * 1) = _
          rw [Nat.add_zero, Nat.mul_one]),
        sing_sum x i n l, allsum_congr n _ _ z, allsum_zero, Nat.add_zero]
    | .inr g =>
      have hin : i = n := Nat.le_antisymm (Nat.le_of_lt_succ h) g
      have hb : ∀ b s, upd s n b i = b := fun b s => by
        show cond (Nat.beq i n) b (s i) = b
        rw [hin, LibMod.beq_self]
        rfl
      rw [allsum_congr n _ (fun _ => 0) (fun s => by rw [hb]; exact Nat.zero_mul _), allsum_zero, Nat.zero_add,
        allsum_congr n _ (fun s => cond (Nat.beq (sz s n) 0) 1 0 * ymon s x n * yv (x n)) (fun s => by
          rw [hb]
          show cond (Nat.beq (sz s n) 0) 1 0 * (ymon s x n * yv (x n)) = _
          generalize cond (Nat.beq (sz s n) 0) 1 0 = a
          generalize ymon s x n = b
          generalize yv (x n) = c
          lib_nat),
        allsum_mulc, const_sum x 1 n, Nat.one_mul, hin]

/-- **An input bit has ±1 support degree 1.** -/
theorem ysl_var (n i : Nat) (hi : i < n) : YSL n 1 (LibAccDegGate.var i) :=
  ⟨fun s => cond (Nat.beq (sz s n) 0) 2 0 + cond (s i && Nat.beq (sz s n) 1) 1 0, fun s t e => by
    show cond (Nat.beq (sz s n) 0) 2 0 + cond (s i && Nat.beq (sz s n) 1) 1 0
      = cond (Nat.beq (sz t n) 0) 2 0 + cond (t i && Nat.beq (sz t n) 1) 1 0
    rw [sz_congr s t n e, e i hi], fun s hs => by
    have h2 := ble_false _ _ hs
    show md 3 (cond (Nat.beq (sz s n) 0) 2 0 + cond (s i && Nat.beq (sz s n) 1) 1 0) = 0
    rw [LibAccMod2Affine.beq_ne (Nat.ne_of_gt (Nat.lt_of_succ_lt h2)), LibAccMod2Affine.beq_ne (Nat.ne_of_gt h2)]
    cases s i <;> rfl, fun x => by
    show md 3 (cond (x i) 1 0) = md 3 (allsum n (fun s => (cond (Nat.beq (sz s n) 0) 2 0 + cond (s i && Nat.beq (sz s n) 1) 1 0) * ymon s x n))
    rw [allsum_congr n _ (fun s => cond (Nat.beq (sz s n) 0) 2 0 * ymon s x n + cond (s i && Nat.beq (sz s n) 1) 1 0 * ymon s x n)
        (fun s => by
          generalize cond (Nat.beq (sz s n) 0) 2 0 = a
          generalize cond (s i && Nat.beq (sz s n) 1) 1 0 = b
          generalize ymon s x n = y
          lib_nat),
      allsum_add, const_sum x 2 n, sing_sum x i n hi]
    cases x i <;> rfl⟩

end LibAccYVar

#print axioms LibAccYVar.sz_pos
#print axioms LibAccYVar.sing_sum
#print axioms LibAccYVar.ysl_var
