/-
  T330 piece 2876. found/Pnp2876 -- cell 3, step C2b-3e-1: words with end markers, and moving one word.
  On the register machine the table is a register of tokens: a bit b of a word is the pair (true, b), the end of a
  word is (false, false) and the end of a block is (false, true) (encW, endB). wmv r s pops one word from r and pushes
  its bits onto s, so s receives the word reversed; it takes 4 w + 2 steps for a word of w bits and exits at 7
  (wmv_run). At an end-of-block mark it exits at 8 after 2 steps (wmv_blk). Every other register is unchanged.
    * encW, endB, wmvP, wmv_run, wmv_blk.
  CIC dependence: none.
-/
import found.Pnp2869
namespace Found.Pnp2876
set_option autoImplicit false
open Found.Pnp20 (Ins upd revApp upd_same upd_other)
open Found.Pnp21 (Runs runs_seq)
open Found.Pnp2869 (run1_pop1 run1_pop0 run1_push run1_jmp ne_sym)

/-- A word, least significant bit first, with its end mark. -/
def encW : List Bool -> List Bool
  | [] => [false, false]
  | b :: l => true :: b :: encW l

def endB : List Bool := [false, true]

def wmvP (r s : Nat) : List Ins :=
  [.pop r 9 1 2, .pop r 9 7 8, .pop r 9 3 5, .push s false, .jmp 0, .push s true, .jmp 0]

/-- **Moving one word: 4 w + 2 steps, exit 7.** -/
theorem wmv_run (r s : Nat) (hrs : Nat.beq r s = false) : forall (l rest m : List Bool) (x : Nat -> List Bool),
    x r = encW l ++ rest -> x s = m ->
    Exists fun y : Nat -> List Bool => Runs (wmvP r s) (4 * l.length + 2) 0 x 7 y /\ y r = rest /\
      y s = revApp l m /\ (forall i, Nat.beq i r = false -> Nat.beq i s = false -> y i = x i)
  | [], rest, m, x, hr, hs => by
    have s1 := run1_pop0 (wmvP r s) 0 r 9 1 2 rfl x (false :: rest) hr
    have h1 : upd x r (false :: rest) r = false :: rest := upd_same x r _
    have s2 := run1_pop0 (wmvP r s) 1 r 9 7 8 rfl _ rest h1
    refine ⟨upd (upd x r (false :: rest)) r rest, runs_seq _ 1 1 0 1 7 x _ _ s1 s2, upd_same _ r rest, ?_, ?_⟩
    · rw [upd_other _ r s _ (ne_sym r s hrs), upd_other x r s _ (ne_sym r s hrs), hs]; rfl
    · intro i hi _; rw [upd_other _ r i _ hi]; exact upd_other x r i _ hi
  | b :: l, rest, m, x, hr, hs => by
    have s1 := run1_pop1 (wmvP r s) 0 r 9 1 2 rfl x (b :: (encW l ++ rest)) hr
    have h1 : upd x r (b :: (encW l ++ rest)) r = b :: (encW l ++ rest) := upd_same x r _
    let x2 := upd (upd x r (b :: (encW l ++ rest))) r (encW l ++ rest)
    have pre : Runs (wmvP r s) 4 0 x 0 (upd x2 s (b :: x2 s)) := by
      cases b with
      | false =>
        have s2 := run1_pop0 (wmvP r s) 2 r 9 3 5 rfl _ (encW l ++ rest) h1
        have s3 := run1_push (wmvP r s) 3 s false rfl x2
        have s4 := run1_jmp (wmvP r s) 4 0 rfl (upd x2 s (false :: x2 s))
        exact runs_seq _ 3 1 0 4 0 x _ _ (runs_seq _ 2 1 0 3 4 x _ _ (runs_seq _ 1 1 0 2 3 x _ _ s1 s2) s3) s4
      | true =>
        have s2 := run1_pop1 (wmvP r s) 2 r 9 3 5 rfl _ (encW l ++ rest) h1
        have s3 := run1_push (wmvP r s) 5 s true rfl x2
        have s4 := run1_jmp (wmvP r s) 6 0 rfl (upd x2 s (true :: x2 s))
        exact runs_seq _ 3 1 0 6 0 x _ _ (runs_seq _ 2 1 0 5 6 x _ _ (runs_seq _ 1 1 0 2 5 x _ _ s1 s2) s3) s4
    have x2s : x2 s = m := by
      show upd (upd x r _) r _ s = m
      rw [upd_other _ r s _ (ne_sym r s hrs), upd_other x r s _ (ne_sym r s hrs), hs]
    have x3r : upd x2 s (b :: x2 s) r = encW l ++ rest := by
      rw [upd_other _ s r _ hrs]; exact upd_same _ r _
    have x3s : upd x2 s (b :: x2 s) s = b :: m := by rw [upd_same, x2s]
    have ⟨y, hy, hyr, hys, hyo⟩ := wmv_run r s hrs l rest (b :: m) _ x3r x3s
    have all := runs_seq _ 4 (4 * l.length + 2) 0 0 7 x _ y pre hy
    have en : 4 + (4 * l.length + 2) = 4 * (b :: l).length + 2 := by
      show 4 + (4 * l.length + 2) = 4 * (l.length + 1) + 2
      rw [Nat.left_distrib, Nat.mul_one, ← Nat.add_assoc, Nat.add_comm 4 (4 * l.length)]
    rw [en] at all
    refine ⟨y, all, hyr, hys, fun i hi his => ?_⟩
    rw [hyo i hi his]
    show upd (upd (upd x r _) r _) s _ i = x i
    rw [upd_other _ s i _ his, upd_other _ r i _ hi]; exact upd_other x r i _ hi

/-- At an end-of-block mark: 2 steps, exit 8. -/
theorem wmv_blk (r s : Nat) (rest : List Bool) (x : Nat -> List Bool) (hr : x r = endB ++ rest) :
    Runs (wmvP r s) 2 0 x 8 (upd (upd x r (true :: rest)) r rest) := by
  have s1 := run1_pop0 (wmvP r s) 0 r 9 1 2 rfl x (true :: rest) hr
  have h1 : upd x r (true :: rest) r = true :: rest := upd_same x r _
  have s2 := run1_pop1 (wmvP r s) 1 r 9 7 8 rfl _ rest h1
  exact runs_seq _ 1 1 0 1 8 x _ _ s1 s2

end Found.Pnp2876

#print axioms Found.Pnp2876.wmv_run
#print axioms Found.Pnp2876.wmv_blk
