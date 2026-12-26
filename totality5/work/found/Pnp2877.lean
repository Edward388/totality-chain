/-
  T330 piece 2877. found/Pnp2877 -- cell 3, step C2b-3e-2: copying one word into two registers.
  wcpP r s t pops one word (Pnp2876.encW) from r and pushes each bit onto both s and t, so both receive the word
  reversed; it takes 5 w + 2 steps for a word of w bits and exits at 9, past the last instruction (wcp_run). Every other register is unchanged.
  The zeta pass needs this for the left block A, which is written out and also added into the right block.
    * wcpP, wcp_run.
  CIC dependence: none.
-/
import found.Pnp2876
namespace Found.Pnp2877
set_option autoImplicit false
open Found.Pnp20 (Ins upd revApp upd_same upd_other)
open Found.Pnp21 (Runs runs_seq)
open Found.Pnp2869 (run1_pop1 run1_pop0 run1_push run1_jmp ne_sym)
open Found.Pnp2876 (encW)

def wcpP (r s t : Nat) : List Ins :=
  [.pop r 11 1 2, .pop r 11 9 10, .pop r 11 3 6, .push s false, .push t false, .jmp 0, .push s true, .push t true, .jmp 0]

theorem wcp_run (r s t : Nat) (hrs : Nat.beq r s = false) (hrt : Nat.beq r t = false) (hst : Nat.beq s t = false) :
    forall (l rest m n : List Bool) (x : Nat -> List Bool),
    x r = encW l ++ rest -> x s = m -> x t = n ->
    Exists fun y : Nat -> List Bool => Runs (wcpP r s t) (5 * l.length + 2) 0 x 9 y /\ y r = rest /\
      y s = revApp l m /\ y t = revApp l n /\
      (forall i, Nat.beq i r = false -> Nat.beq i s = false -> Nat.beq i t = false -> y i = x i)
  | [], rest, m, n, x, hr, hs, ht => by
    have s1 := run1_pop0 (wcpP r s t) 0 r 11 1 2 rfl x (false :: rest) hr
    have h1 : upd x r (false :: rest) r = false :: rest := upd_same x r _
    have s2 := run1_pop0 (wcpP r s t) 1 r 11 9 10 rfl _ rest h1
    refine ⟨upd (upd x r (false :: rest)) r rest, runs_seq _ 1 1 0 1 9 x _ _ s1 s2, upd_same _ r rest, ?_, ?_, ?_⟩
    · rw [upd_other _ r s _ (ne_sym r s hrs), upd_other x r s _ (ne_sym r s hrs), hs]; rfl
    · rw [upd_other _ r t _ (ne_sym r t hrt), upd_other x r t _ (ne_sym r t hrt), ht]; rfl
    · intro i hi _ _; rw [upd_other _ r i _ hi]; exact upd_other x r i _ hi
  | b :: l, rest, m, n, x, hr, hs, ht => by
    have s1 := run1_pop1 (wcpP r s t) 0 r 11 1 2 rfl x (b :: (encW l ++ rest)) hr
    have h1 : upd x r (b :: (encW l ++ rest)) r = b :: (encW l ++ rest) := upd_same x r _
    let x2 := upd (upd x r (b :: (encW l ++ rest))) r (encW l ++ rest)
    let x3 := upd x2 s (b :: x2 s)
    have pre : Runs (wcpP r s t) 5 0 x 0 (upd x3 t (b :: x3 t)) := by
      cases b with
      | false =>
        have s2 := run1_pop0 (wcpP r s t) 2 r 11 3 6 rfl _ (encW l ++ rest) h1
        have s3 := run1_push (wcpP r s t) 3 s false rfl x2
        have s4 := run1_push (wcpP r s t) 4 t false rfl (upd x2 s (false :: x2 s))
        have s5 := run1_jmp (wcpP r s t) 5 0 rfl (upd (upd x2 s (false :: x2 s)) t (false :: upd x2 s (false :: x2 s) t))
        exact runs_seq _ 4 1 0 5 0 x _ _ (runs_seq _ 3 1 0 4 5 x _ _ (runs_seq _ 2 1 0 3 4 x _ _
          (runs_seq _ 1 1 0 2 3 x _ _ s1 s2) s3) s4) s5
      | true =>
        have s2 := run1_pop1 (wcpP r s t) 2 r 11 3 6 rfl _ (encW l ++ rest) h1
        have s3 := run1_push (wcpP r s t) 6 s true rfl x2
        have s4 := run1_push (wcpP r s t) 7 t true rfl (upd x2 s (true :: x2 s))
        have s5 := run1_jmp (wcpP r s t) 8 0 rfl (upd (upd x2 s (true :: x2 s)) t (true :: upd x2 s (true :: x2 s) t))
        exact runs_seq _ 4 1 0 8 0 x _ _ (runs_seq _ 3 1 0 7 8 x _ _ (runs_seq _ 2 1 0 6 7 x _ _
          (runs_seq _ 1 1 0 2 6 x _ _ s1 s2) s3) s4) s5
    have x2s : x2 s = m := by
      show upd (upd x r _) r _ s = m
      rw [upd_other _ r s _ (ne_sym r s hrs), upd_other x r s _ (ne_sym r s hrs), hs]
    have x2t : x2 t = n := by
      show upd (upd x r _) r _ t = n
      rw [upd_other _ r t _ (ne_sym r t hrt), upd_other x r t _ (ne_sym r t hrt), ht]
    have x3t : x3 t = n := by
      show upd x2 s _ t = n
      rw [upd_other _ s t _ (ne_sym s t hst), x2t]
    have x4r : upd x3 t (b :: x3 t) r = encW l ++ rest := by
      rw [upd_other _ t r _ hrt]
      show upd x2 s _ r = _
      rw [upd_other _ s r _ hrs]; exact upd_same _ r _
    have x4s : upd x3 t (b :: x3 t) s = b :: m := by
      rw [upd_other _ t s _ hst]
      show upd x2 s _ s = _
      rw [upd_same, x2s]
    have x4t : upd x3 t (b :: x3 t) t = b :: n := by rw [upd_same, x3t]
    have ⟨y, hy, hyr, hys, hyt, hyo⟩ := wcp_run r s t hrs hrt hst l rest (b :: m) (b :: n) _ x4r x4s x4t
    have all := runs_seq _ 5 (5 * l.length + 2) 0 0 9 x _ y pre hy
    have en : 5 + (5 * l.length + 2) = 5 * (b :: l).length + 2 := by
      show 5 + (5 * l.length + 2) = 5 * (l.length + 1) + 2
      rw [Nat.left_distrib, Nat.mul_one, ← Nat.add_assoc, Nat.add_comm 5 (5 * l.length)]
    rw [en] at all
    refine ⟨y, all, hyr, hys, hyt, fun i hi his hit => ?_⟩
    rw [hyo i hi his hit]
    show upd (upd x2 s _) t _ i = x i
    rw [upd_other _ t i _ hit]
    show upd (upd (upd x r _) r _) s _ i = x i
    rw [upd_other _ s i _ his, upd_other _ r i _ hi]; exact upd_other x r i _ hi

end Found.Pnp2877

#print axioms Found.Pnp2877.wcp_run
