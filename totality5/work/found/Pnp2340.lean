/-
  T330 piece 2340. found/Pnp2340 -- the MVU fragment: moving one unary number between registers (cell 3, step
  (S0'): first fragment of the replay verifier, which walks program codes field by field).

  MVU C D moves the code 1^n 0 of a number from the top of C onto D (reversed, as pops and pushes do).
  Layout (offsets from o): 0: pop C (empty -> 4, 0 -> 3, 1 -> 1)  1: push D true  2: jmp 0  3: push D false  (end 4).
  mvu_run: with C = unC n ++ c and D = d, the run reaches o + 4 in 3 n + 2 steps with C = c,
  D = revApp (unC n) d and every other register kept.
    * mvuP, mvu_run.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp78
import found.Pnp238

namespace Found.Pnp2340

set_option autoImplicit false

open Found.Pnp20 (Ins upd upd_same upd_other revApp)
open Found.Pnp21 (Frag Runs runs_seq)
open Found.Pnp70 (run1_push run1_jmp run1_pop_cons nsym)
open Found.Pnp238 (unC)

def mvuP (C D : Nat) : List Ins := [.pop C 4 3 1, .push D true, .jmp 0, .push D false]

theorem three_step (n : Nat) : 3 + (3 * n + 2) = 3 * (n + 1) + 2 := by
  rw [Nat.left_distrib, Nat.mul_one, Nat.add_comm 3 (3 * n + 2), Nat.add_right_comm]

theorem mvu_run (prog : List Ins) (o C D : Nat) (hf : Frag prog o (mvuP C D)) (hCD : Nat.beq C D = false) :
    forall (n : Nat) (c d : List Bool) (x : Nat -> List Bool), x C = unC n ++ c -> x D = d ->
      Exists fun y => Runs prog (3 * n + 2) o x (o + 4) y /\ y C = c /\ y D = revApp (unC n) d /\
        (forall i, Nat.beq i C = false -> Nat.beq i D = false -> y i = x i)
  | 0, c, d, x, hc, hd => by
    have s0 := run1_pop_cons prog o C (o + 4) (o + 3) (o + 1) (hf 0 _ rfl) x false c hc
    have hd1 : upd x C c D = d := by rw [upd_other x C D c (nsym C D hCD)]; exact hd
    have s1 := run1_push prog (o + 3) D false (hf 3 _ rfl) (upd x C c)
    rw [hd1] at s1
    have s := runs_seq prog 1 1 o (o + 3) (o + 3 + 1) x _ _ s0 s1
    refine Exists.intro (upd (upd x C c) D (false :: d)) (And.intro s (And.intro ?_ (And.intro (upd_same _ D _) ?_)))
    · rw [upd_other _ D C _ hCD, upd_same]
    · intro i h1 h2
      rw [upd_other _ D i _ h2, upd_other x C i c h1]
  | n + 1, c, d, x, hc, hd => by
    have s0 := run1_pop_cons prog o C (o + 4) (o + 3) (o + 1) (hf 0 _ rfl) x true (unC n ++ c) hc
    have hd1 : upd x C (unC n ++ c) D = d := by rw [upd_other x C D _ (nsym C D hCD)]; exact hd
    have s1 := run1_push prog (o + 1) D true (hf 1 _ rfl) (upd x C (unC n ++ c))
    rw [hd1] at s1
    have s2 := run1_jmp prog (o + 2) o (hf 2 _ rfl) (upd (upd x C (unC n ++ c)) D (true :: d))
    have s := runs_seq prog 2 1 o (o + 2) o x _ _ (runs_seq prog 1 1 o (o + 1) (o + 2) x _ _ s0 s1) s2
    have hc2 : upd (upd x C (unC n ++ c)) D (true :: d) C = unC n ++ c := by
      rw [upd_other _ D C _ hCD, upd_same]
    have hd2 : upd (upd x C (unC n ++ c)) D (true :: d) D = true :: d := upd_same _ D _
    cases mvu_run prog o C D hf hCD n c (true :: d) _ hc2 hd2 with
    | intro y hy =>
      have s' := runs_seq prog 3 (3 * n + 2) o o (o + 4) x _ y s hy.1
      rw [three_step] at s'
      refine Exists.intro y (And.intro s' (And.intro hy.2.1 (And.intro hy.2.2.1 ?_)))
      intro i h1 h2
      rw [hy.2.2.2 i h1 h2, upd_other _ D i _ h2, upd_other x C i _ h1]

end Found.Pnp2340
#print axioms Found.Pnp2340.mvuP
#print axioms Found.Pnp2340.three_step
#print axioms Found.Pnp2340.mvu_run
