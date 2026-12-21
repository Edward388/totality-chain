/-
  T330 piece 2348. found/Pnp2348 -- the EQU fragment: comparing the register field of an instruction with the index
  of the register being replayed (cell 3, step (S0'): replay verifier).

  Register 22 holds the register field read by READI (reversed unary: false then 1^a) and register 33 a copy of the
  index 1^b. EQU (4 instructions, exits xq for equal and xn for different): pop the leading false, then pop one 1
  from each register in turn. equ_run: the run reaches xq when a = b and xn otherwise (bsel (Nat.beq a b)), within
  2 a + 3 steps, leaving at most a bits in 22 and at most b bits in 33 (cleared afterwards) and every other register
  kept.
    * equP, eq_loop, equ_run.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2347
import lib.Semi

namespace Found.Pnp2348

set_option autoImplicit false

open Found.Pnp20 (Ins upd upd_same upd_other)
open Found.Pnp21 (Frag Runs runs_seq)
open Found.Pnp70 (run1_pop_cons run1_pop_nil bsel)
open Found.Pnp23 (tr tr_len)

def equP (xq xn : Nat) : List Ins := [.pop 22 xn 1 xn, .pop 22 3 xn 2, .pop 33 xn xn 1, .pop 33 xq xn xn]

theorem eq_loop (prog : List Ins) (o xq xn : Nat) (hf : Frag prog o (equP xq xn)) :
    forall (a b : Nat) (x : Nat -> List Bool), x 22 = tr a -> x 33 = tr b ->
      Exists fun N => Exists fun y => N <= 2 * a + 2 /\ Runs prog N (o + 1) x (bsel (Nat.beq a b) (o + xq) (o + xn)) y /\
        (y 22).length <= a /\ (y 33).length <= b /\
        (forall i, Nat.beq i 22 = false -> Nat.beq i 33 = false -> y i = x i)
  | 0, 0, x, h22, h33 => by
    have s0 := run1_pop_nil prog (o + 1) 22 (o + 3) (o + xn) (o + 2) (hf 1 _ rfl) x h22
    have s1 := run1_pop_nil prog (o + 3) 33 (o + xq) (o + xn) (o + xn) (hf 3 _ rfl) x h33
    refine Exists.intro 2 (Exists.intro x (And.intro (Nat.le_refl 2) (And.intro (runs_seq _ 1 1 _ _ _ _ _ _ s0 s1)
      (And.intro ?_ (And.intro ?_ (fun _ _ _ => rfl))))))
    · rw [h22]; exact Nat.le_refl 0
    · rw [h33]; exact Nat.le_refl 0
  | 0, b + 1, x, h22, h33 => by
    have s0 := run1_pop_nil prog (o + 1) 22 (o + 3) (o + xn) (o + 2) (hf 1 _ rfl) x h22
    have s1 := run1_pop_cons prog (o + 3) 33 (o + xq) (o + xn) (o + xn) (hf 3 _ rfl) x true (tr b) h33
    refine Exists.intro 2 (Exists.intro _ (And.intro (Nat.le_refl 2) (And.intro (runs_seq _ 1 1 _ _ _ _ _ _ s0 s1)
      (And.intro ?_ (And.intro ?_ ?_)))))
    · show (upd x 33 (tr b) 22).length <= 0
      rw [upd_other x 33 22 _ rfl, h22]
      exact Nat.le_refl 0
    · rw [upd_same, tr_len]
      exact Nat.le_succ b
    · intro i _ h2
      exact upd_other x 33 i _ h2
  | a + 1, 0, x, h22, h33 => by
    have s0 := run1_pop_cons prog (o + 1) 22 (o + 3) (o + xn) (o + 2) (hf 1 _ rfl) x true (tr a) h22
    have h33' : upd x 22 (tr a) 33 = [] := by rw [upd_other x 22 33 _ rfl, h33]; rfl
    have s1 := run1_pop_nil prog (o + 2) 33 (o + xn) (o + xn) (o + 1) (hf 2 _ rfl) _ h33'
    refine Exists.intro 2 (Exists.intro _ (And.intro ?_ (And.intro (runs_seq _ 1 1 _ _ _ _ _ _ s0 s1)
      (And.intro ?_ (And.intro ?_ ?_)))))
    · have e : 2 * (a + 1) + 2 = 2 + (2 * a + 2) := by lib_nat
      rw [e]
      exact Nat.le_add_right 2 _
    · rw [upd_same, tr_len]
      exact Nat.le_succ a
    · rw [h33']; exact Nat.le_refl 0
    · intro i h1 _
      exact upd_other x 22 i _ h1
  | a + 1, b + 1, x, h22, h33 => by
    have s0 := run1_pop_cons prog (o + 1) 22 (o + 3) (o + xn) (o + 2) (hf 1 _ rfl) x true (tr a) h22
    have h33' : upd x 22 (tr a) 33 = true :: tr b := by rw [upd_other x 22 33 _ rfl, h33]; rfl
    have s1 := run1_pop_cons prog (o + 2) 33 (o + xn) (o + xn) (o + 1) (hf 2 _ rfl) _ true (tr b) h33'
    have h22' : upd (upd x 22 (tr a)) 33 (tr b) 22 = tr a := by rw [upd_other _ 33 22 _ rfl, upd_same]
    cases eq_loop prog o xq xn hf a b _ h22' (upd_same _ 33 _) with
    | intro N hN =>
      cases hN with
      | intro y hy =>
        refine Exists.intro (2 + N) (Exists.intro y (And.intro ?_ (And.intro
          (runs_seq _ 2 N _ _ _ _ _ _ (runs_seq _ 1 1 _ _ _ _ _ _ s0 s1) hy.2.1)
          (And.intro (Nat.le_trans hy.2.2.1 (Nat.le_succ a)) (And.intro (Nat.le_trans hy.2.2.2.1 (Nat.le_succ b)) ?_)))))
        · have e : 2 * (a + 1) + 2 = 2 + (2 * a + 2) := by lib_nat
          rw [e]
          exact Nat.add_le_add_left hy.1 2
        · intro i h1 h2
          rw [hy.2.2.2.2 i h1 h2, upd_other _ 33 i _ h2, upd_other x 22 i _ h1]

theorem equ_run (prog : List Ins) (o xq xn : Nat) (hf : Frag prog o (equP xq xn)) (a b : Nat) (x : Nat -> List Bool)
    (h22 : x 22 = false :: tr a) (h33 : x 33 = tr b) :
    Exists fun N => Exists fun y => N <= 2 * a + 3 /\ Runs prog N o x (bsel (Nat.beq a b) (o + xq) (o + xn)) y /\
      (y 22).length <= a /\ (y 33).length <= b /\
      (forall i, Nat.beq i 22 = false -> Nat.beq i 33 = false -> y i = x i) := by
  have s0 := run1_pop_cons prog o 22 (o + xn) (o + 1) (o + xn) (hf 0 _ rfl) x false (tr a) h22
  have h33' : upd x 22 (tr a) 33 = tr b := by rw [upd_other x 22 33 _ rfl, h33]
  cases eq_loop prog o xq xn hf a b _ (upd_same x 22 _) h33' with
  | intro N hN =>
    cases hN with
    | intro y hy =>
      refine Exists.intro (1 + N) (Exists.intro y (And.intro ?_ (And.intro (runs_seq _ 1 N _ _ _ _ _ _ s0 hy.2.1)
        (And.intro hy.2.2.1 (And.intro hy.2.2.2.1 ?_)))))
      · have e : 2 * a + 3 = 1 + (2 * a + 2) := by lib_nat
        rw [e]
        exact Nat.add_le_add_left hy.1 1
      · intro i h1 h2
        rw [hy.2.2.2.2 i h1 h2, upd_other x 22 i _ h1]

end Found.Pnp2348
#print axioms Found.Pnp2348.equP
#print axioms Found.Pnp2348.eq_loop
#print axioms Found.Pnp2348.equ_run
