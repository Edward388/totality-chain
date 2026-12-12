/-
  T330 piece 275. found/Pnp275 -- the step count of the doubling program (route W, step W4a).

  The inner loop of Pnp274.dbl takes exactly 4 |a| + 1 steps, the move 3 (2 m) + 1 steps, so one
  outer round from a = 1^m, s = [] takes 10 m + 2 steps. Summing the rounds (a doubles each round):
  from c = l, a = 1^m, s = [] the whole program runs at most 10 (2^|l| m) + 4 |l| + 1 steps.
    * in_steps, nbo_val, out_steps, dbl_steps.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp274

namespace Found.Pnp275

open Found.Pnp9 (pow2)
open Found.Pnp20 (upd upd_other)
open Found.Pnp22 (steps iter)
open Found.Pnp23 (tr)
open Found.Owf147 (tr_len)
open Found.Pnp274 (fin fo nbo in_iter fo_a fo_s)

section
variable (c a s : Nat)

theorem in_steps : forall (l : List Bool) (x : Nat -> List Bool),
    steps a (fun _ => 2) (fin s) l x = 4 * l.length + 1
  | [], _ => rfl
  | _ :: l, x => by
    show ((1 + 2) + 1) + steps a (fun _ => 2) (fin s) l (fin s (upd x a l)) = 4 * (l.length + 1) + 1
    rw [in_steps l]
    lib_nat

theorem e_nbo (m : Nat) : (4 * m + 1) + (3 * (m + m) + 1) = 10 * m + 2 := by lib_nat

theorem nbo_val (has : Nat.beq a s = false) (hsa : Nat.beq s a = false) (x : Nat -> List Bool) (m : Nat)
    (ha : x a = tr m) (hs : x s = []) : nbo a s x = 10 * m + 2 := by
  have ⟨_, S, _⟩ := in_iter a s has hsa (x a) x rfl
  show steps a (fun _ => 2) (fin s) (x a) x + (3 * (iter a (fin s) (x a) x s).length + 1) = _
  rw [in_steps, S, hs, ha, tr_len, Found.Owf125.app_nil', tr_len]
  exact e_nbo m

theorem e_out (S m P n : Nat) : ((1 + (10 * m + 2)) + 1) + S + 10 * m = (S + 10 * (m + m)) + 4 /\
    10 * ((P + P) * m) + 4 * (n + 1) + 1 = (10 * (P * (m + m)) + 4 * n + 1) + 4 := by
  constructor <;> lib_nat

theorem out_steps (has : Nat.beq a s = false) (hsa : Nat.beq s a = false) (hac : Nat.beq a c = false)
    (hsc : Nat.beq s c = false) : forall (l : List Bool) (x : Nat -> List Bool) (m : Nat),
    x a = tr m -> x s = [] ->
    steps c (nbo a s) (fo a s) l x + 10 * m <= 10 * (pow2 l.length * m) + 4 * l.length + 1
  | [], _, m, _, _ => by
    show 1 + 10 * m <= 10 * (1 * m) + 0 + 1
    rw [Nat.one_mul, Nat.add_zero, Nat.add_comm]
    exact Nat.le_refl _
  | _ :: l, x, m, ha, hs => by
    have ha' : upd x c l a = tr m := (upd_other x c a l hac).trans ha
    have hs' : upd x c l s = [] := (upd_other x c s l hsc).trans hs
    have ih := out_steps has hsa hac hsc l (fo a s (upd x c l)) (m + m)
      (fo_a a s has hsa _ m ha' hs') (fo_s a s _)
    show ((1 + nbo a s (upd x c l)) + 1) + steps c (nbo a s) (fo a s) l (fo a s (upd x c l)) + 10 * m <=
      10 * ((pow2 l.length + pow2 l.length) * m) + 4 * (l.length + 1) + 1
    rw [nbo_val a s has hsa _ m ha' hs']
    have ⟨e1, e2⟩ := e_out (steps c (nbo a s) (fo a s) l (fo a s (upd x c l))) m (pow2 l.length) l.length
    rw [e1, e2]
    exact Nat.add_le_add_right ih 4

/-- The doubling program runs at most 10 (2^|l| m) + 4 |l| + 1 steps. -/
theorem dbl_steps (has : Nat.beq a s = false) (hsa : Nat.beq s a = false) (hac : Nat.beq a c = false)
    (hsc : Nat.beq s c = false) (l : List Bool) (x : Nat -> List Bool) (m : Nat) (ha : x a = tr m)
    (hs : x s = []) : steps c (nbo a s) (fo a s) l x <= 10 * (pow2 l.length * m) + 4 * l.length + 1 :=
  Nat.le_trans (Nat.le_add_right _ _) (out_steps c a s has hsa hac hsc l x m ha hs)

end

end Found.Pnp275

#print axioms Found.Pnp275.in_steps
#print axioms Found.Pnp275.e_nbo
#print axioms Found.Pnp275.nbo_val
#print axioms Found.Pnp275.e_out
#print axioms Found.Pnp275.out_steps
#print axioms Found.Pnp275.dbl_steps
