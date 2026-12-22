import lib.acc.AccKillT
/-
  lib/acc/AccKillFan.lean — T46 shared library, P vs NP cell 5' (round 342, wall W53: hybrid fan-in). Restriction to
  blocks preserves fan-in: for a form a on n bits and any block map (D, β) with block indices < G, the restricted form
  fibN D β a n on the G block variables has support size at most that of a (fan_fib). Support size spt a n =
  #{j < n : a j ≠ 0}; changing a function at one index raises spt by at most 1 (spt_upd). With AccKillT this turns
  "t gates of unbounded fan-in + gates of fan-in ≤ d" into "gates of fan-in ≤ d" on the super-block cube (fan_emb).
    spt, spt_congr, spt_upd, fib_succ, fan_fib, fan_emb
  Lean 4 core only, proofs by hand, no axioms.
-/
namespace LibAccKillFan
open LibMod
open LibAccMod2Affine (sw)
open LibAccBlocks (embB fibN swB)
open LibAccCompress (sw_congr2)

/-- support size: #{j < n : a j ≠ 0}. -/
def spt (a : Nat → Nat) (n : Nat) : Nat := sw (fun _ => 1) (fun j => !Nat.beq (a j) 0) n

theorem spt_congr (f f' : Nat → Nat) (G : Nat) (h : ∀ k, k < G → f' k = f k) : spt f' G = spt f G :=
  sw_congr2 _ _ _ G (fun k hk => by show (!Nat.beq (f' k) 0) = (!Nat.beq (f k) 0); rw [h k hk])

theorem bit_le (b : Bool) : cond b 1 0 ≤ 1 := by cases b <;> decide

theorem spt_upd (f f' : Nat → Nat) (k0 : Nat) : ∀ G, (∀ k, k < G → k ≠ k0 → f' k = f k) → spt f' G ≤ spt f G + 1
  | 0, _ => Nat.zero_le 1
  | G + 1, h => by
    show spt f' G + cond (!Nat.beq (f' G) 0) 1 0 ≤ spt f G + cond (!Nat.beq (f G) 0) 1 0 + 1
    match Nat.decEq G k0 with
    | isTrue e =>
      have c : spt f' G = spt f G :=
        spt_congr f f' G (fun k hk => h k (Nat.lt_succ_of_lt hk) (fun q => Nat.ne_of_lt hk (q.trans e.symm)))
      rw [c, Nat.add_assoc]
      exact Nat.add_le_add_left (Nat.le_trans (bit_le _) (Nat.le_add_left 1 _)) _
    | isFalse ne =>
      have ih := spt_upd f f' k0 G (fun k hk hne => h k (Nat.lt_succ_of_lt hk) hne)
      rw [h G (Nat.lt_succ_self G) ne]
      rw [show spt f G + cond (!Nat.beq (f G) 0) 1 0 + 1 = (spt f G + 1) + cond (!Nat.beq (f G) 0) 1 0 by
        generalize spt f G = A; generalize cond (!Nat.beq (f G) 0) 1 0 = B; lib_nat]
      exact Nat.add_le_add_right ih _

theorem fib_succ (D : Nat → Bool) (β : Nat → Nat) (a : Nat → Nat) (n k : Nat) :
    fibN D β a (n + 1) k = fibN D β a n k + cond (D n && Nat.beq (β n) k) (a n) 0 := rfl

/-- **Restriction to blocks does not increase fan-in.** -/
theorem fan_fib (D : Nat → Bool) (β : Nat → Nat) (a : Nat → Nat) (G : Nat) :
    ∀ n, spt (fibN D β a n) G ≤ spt a n
  | 0 => by
    show spt (fun _ => 0) G ≤ 0
    have e : spt (fun _ => 0) G = 0 := by
      show sw (fun _ => 1) (fun _ => !Nat.beq 0 0) G = 0
      exact LibAccFormTab.sw_false (fun _ => 1) G
    rw [e]; exact Nat.le_refl 0
  | n + 1 => by
    show spt (fibN D β a (n + 1)) G ≤ spt a n + cond (!Nat.beq (a n) 0) 1 0
    cases q : Nat.beq (a n) 0
    · show _ ≤ spt a n + 1
      exact Nat.le_trans (spt_upd (fibN D β a n) (fibN D β a (n + 1)) (β n) G (fun k _ hne => by
        rw [fib_succ, LibAccMod2Affine.beq_ne (fun e => hne e.symm)]
        cases D n <;> rfl)) (Nat.add_le_add_right (fan_fib D β a G n) 1)
    · have z : a n = 0 := Nat.eq_of_beq_eq_true q
      show _ ≤ spt a n + 0
      rw [Nat.add_zero, spt_congr (fibN D β a n) (fibN D β a (n + 1)) G (fun k _ => by
        rw [fib_succ, z]; cases (D n && Nat.beq (β n) k) <;> rfl)]
      exact fan_fib D β a G n

/-- **On the block cube a form is the restricted form, of no larger fan-in.** -/
theorem fan_emb (D : Nat → Bool) (β : Nat → Nat) (a : Nat → Nat) (n G : Nat)
    (hb : ∀ j, j < n → D j = true → β j < G) (u : Nat → Bool) :
    sw a (embB D β u) n = sw (fibN D β a n) u G ∧ spt (fibN D β a n) G ≤ spt a n :=
  ⟨swB D β a u G n hb, fan_fib D β a G n⟩

end LibAccKillFan

#print axioms LibAccKillFan.spt_congr
#print axioms LibAccKillFan.bit_le
#print axioms LibAccKillFan.spt_upd
#print axioms LibAccKillFan.fib_succ
#print axioms LibAccKillFan.fan_fib
#print axioms LibAccKillFan.fan_emb
