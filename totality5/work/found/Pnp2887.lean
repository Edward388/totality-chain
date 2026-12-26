/-
  T330 piece 2887. found/Pnp2887 -- cell 3, step C2b-3e-12: peeking at a table, and word lists in reverse.
  A table is a register of blocks, each ended by the end-of-block mark, and ended by an empty block. peekP r looks at
  the top of r: an empty block (the end of the table) is consumed and the run exits at 4 (peek_end); a word (whose
  first token is true) is left in place and the run exits at 3 (peek_word). Moving a block word by word reverses
  the word order (Pnp2886), so the pass needs: rcat of a reversed list is catR (rcat_rev), rcat of a concatenation
  (rcat_app), and sums of reversed blocks are the reversed sums (sumL_rev).
    * peekP, peek_end, peek_word, revAppL, rcat_revApp, rcat_rev, rcat_app, sumL_rev.
  CIC dependence: none.
-/
import found.Pnp2885
namespace Found.Pnp2887
set_option autoImplicit false
open Found.Pnp20 (Ins upd upd_same upd_other)
open Found.Pnp2879 (RunsI runsI_seq run1I_pop0 run1I_pop1 run1I_push runsI_ext)
open Found.Pnp2876 (encW endB)
open Found.Pnp2885 (catR rcat sumW sumL SameL)

def peekP (r : Nat) : List Ins := [.pop r 4 1 2, .pop r 4 4 4, .push r true]

theorem peek_end (r : Nat) (rest : List Bool) (x : Nat -> List Bool) (h : x r = endB ++ rest) :
    RunsI (peekP r) 2 0 x 4 (upd (upd x r (true :: rest)) r rest) := by
  have s1 := run1I_pop0 (peekP r) 0 r 4 1 2 rfl x (true :: rest) h
  have h1 : upd x r (true :: rest) r = true :: rest := upd_same x r _
  have s2 := run1I_pop1 (peekP r) 1 r 4 4 4 rfl _ rest h1
  exact runsI_seq _ 1 1 0 1 4 x _ _ s1 s2

theorem peek_word (r : Nat) (rest : List Bool) (x : Nat -> List Bool) (h : x r = true :: rest) :
    RunsI (peekP r) 2 0 x 3 x := by
  have s1 := run1I_pop1 (peekP r) 0 r 4 1 2 rfl x rest h
  have s2 := run1I_push (peekP r) 2 r true rfl (upd x r rest)
  refine runsI_ext _ _ _ _ _ _ _ (runsI_seq _ 1 1 0 2 3 x _ _ s1 s2) (fun i => ?_)
  cases e : Nat.beq i r with
  | false => rw [upd_other _ r i _ e]; exact upd_other x r i rest e
  | true =>
    have ei : i = r := Nat.eq_of_beq_eq_true e
    rw [ei, upd_same, upd_same, h]

def revAppL : List (List Bool) -> List (List Bool) -> List (List Bool)
  | [], m => m
  | a :: l, m => revAppL l (a :: m)

theorem rcat_revApp : forall (L M : List (List Bool)) (acc : List Bool),
    rcat (revAppL L M) acc = rcat M (catR L acc)
  | [], _, _ => rfl
  | a :: L, M, acc => rcat_revApp L (a :: M) acc

/-- **rcat of a reversed list is catR.** -/
theorem rcat_rev (L : List (List Bool)) (acc : List Bool) : rcat (revAppL L []) acc = catR L acc :=
  rcat_revApp L [] acc

theorem rcat_app : forall (A S : List (List Bool)) (acc : List Bool), rcat (A ++ S) acc = rcat S (rcat A acc)
  | [], _, _ => rfl
  | a :: A, S, acc => rcat_app A S (encW a ++ acc)

theorem sumL_revApp : forall (A B M N : List (List Bool)), SameL A B ->
    sumL (revAppL A M) (revAppL B N) = revAppL (sumL A B) (sumL M N)
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, _, h => nomatch h
  | _ :: _, [], _, _, h => nomatch h
  | a :: A, b :: B, M, N, h => sumL_revApp A B (a :: M) (b :: N) h.2

/-- **Sums of reversed blocks are the reversed sums.** -/
theorem sumL_rev (A B : List (List Bool)) (h : SameL A B) :
    sumL (revAppL A []) (revAppL B []) = revAppL (sumL A B) [] :=
  sumL_revApp A B [] [] h

end Found.Pnp2887

#print axioms Found.Pnp2887.peek_end
#print axioms Found.Pnp2887.peek_word
#print axioms Found.Pnp2887.rcat_revApp
#print axioms Found.Pnp2887.rcat_rev
#print axioms Found.Pnp2887.rcat_app
#print axioms Found.Pnp2887.sumL_revApp
#print axioms Found.Pnp2887.sumL_rev
