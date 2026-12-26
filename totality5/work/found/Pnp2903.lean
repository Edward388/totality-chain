/-
  T330 piece 2903. found/Pnp2903 -- cell 3, step C2c-6a: the binary counter inside a larger program.
  The increment incP of Pnp2869 again, with runs that stay inside the program (RunsI, Pnp2879), so it can be placed
  in the conversion program of the next pieces (phaseA, phaseR, inc_run). Its value: val (incB l) = val l + 1
  (val_inc, val of Pnp2873, least significant bit first); it keeps the width while the value fits
  (len_inc: val l + 1 < 2^|l|). incN n l increments n times; from w zeros it holds n in w bits when n < 2^w
  (incN_val, incN_len).
    * phaseA, phaseR, rep_aR, inc_run, val_inc, lt_half, len_inc, incN, incN_val, val_rep, incN_len.
  CIC dependence: none.
-/
import found.Pnp2869
import found.Pnp2879
import found.Pnp2873
namespace Found.Pnp2903
set_option autoImplicit false
open Found.Pnp20 (Ins upd upd_same upd_other)
open Found.Pnp2879 (RunsI runsI_seq run1I_pop1 run1I_pop0 run1I_popE run1I_push run1I_jmp runsI_ext)
open Found.Pnp2869 (incB aK aR rep incP ne_sym)
open Found.Pnp2873 (val)

/-- Phase A: pop the leading ones onto t as zeros, then set the first zero (or the end) to one; ends at 4. -/
theorem phaseA (r t : Nat) (hrt : Nat.beq r t = false) : forall (l : List Bool) (j : Nat) (x : Nat -> List Bool),
    x r = l -> x t = rep j false ->
    Exists fun y : Nat -> List Bool => RunsI (incP r t) (3 * aK l + 2) 0 x 4 y /\ y r = aR l /\
      y t = rep (aK l + j) false /\ (forall i, Nat.beq i r = false -> Nat.beq i t = false -> y i = x i)
  | [], j, x, hr, ht => by
    have s1 := run1I_popE (incP r t) 0 r 3 3 1 rfl x hr
    have s2 := run1I_push (incP r t) 3 r true rfl x
    refine ⟨upd x r (true :: x r), runsI_seq _ 1 1 0 3 4 x x _ s1 s2, ?_, ?_, ?_⟩
    · rw [upd_same, hr]; rfl
    · rw [upd_other x r t _ (ne_sym r t hrt), ht]; exact congrArg (fun k => rep k false) (Nat.zero_add j).symm
    · intro i hi _; exact upd_other x r i _ hi
  | false :: l, j, x, hr, ht => by
    have s1 := run1I_pop0 (incP r t) 0 r 3 3 1 rfl x l hr
    have s2 := run1I_push (incP r t) 3 r true rfl (upd x r l)
    refine ⟨upd (upd x r l) r (true :: upd x r l r), runsI_seq _ 1 1 0 3 4 x _ _ s1 s2, ?_, ?_, ?_⟩
    · rw [upd_same, upd_same]; rfl
    · rw [upd_other _ r t _ (ne_sym r t hrt), upd_other x r t _ (ne_sym r t hrt), ht]
      exact congrArg (fun k => rep k false) (Nat.zero_add j).symm
    · intro i hi _; rw [upd_other _ r i _ hi]; exact upd_other x r i _ hi
  | true :: l, j, x, hr, ht => by
    have s1 := run1I_pop1 (incP r t) 0 r 3 3 1 rfl x l hr
    have s2 := run1I_push (incP r t) 1 t false rfl (upd x r l)
    have s3 := run1I_jmp (incP r t) 2 0 rfl (upd (upd x r l) t (false :: upd x r l t))
    let x3 := upd (upd x r l) t (false :: upd x r l t)
    have h3r : x3 r = l := by
      show upd (upd x r l) t (false :: upd x r l t) r = l
      rw [upd_other _ t r _ hrt]; exact upd_same x r l
    have h3t : x3 t = rep (j + 1) false := by
      show upd (upd x r l) t (false :: upd x r l t) t = _
      rw [upd_same, upd_other x r t _ (ne_sym r t hrt), ht]; rfl
    have ⟨y, hy, hyr, hyt, hyo⟩ := phaseA r t hrt l (j + 1) x3 h3r h3t
    have s12 := runsI_seq _ 1 1 0 1 2 x _ _ s1 s2
    have s123 := runsI_seq _ 2 1 0 2 0 x _ _ s12 s3
    have all := runsI_seq _ 3 (3 * aK l + 2) 0 0 4 x _ y s123 hy
    have en : 3 + (3 * aK l + 2) = 3 * aK (true :: l) + 2 := by
      show 3 + (3 * aK l + 2) = 3 * (aK l + 1) + 2
      rw [Nat.left_distrib, Nat.mul_one, ← Nat.add_assoc, Nat.add_comm 3 (3 * aK l)]
    rw [en] at all
    refine ⟨y, all, hyr, ?_, ?_⟩
    · rw [hyt]
      exact congrArg (fun k => rep k false) (Nat.succ_add (aK l) j).symm
    · intro i hi hti
      rw [hyo i hi hti]
      show upd (upd x r l) t (false :: upd x r l t) i = x i
      rw [upd_other _ t i _ hti]; exact upd_other x r i _ hi

/-- Phase R: push the zeros of t back onto r; ends at 7. -/
theorem phaseR (r t : Nat) (hrt : Nat.beq r t = false) : forall (k : Nat) (x : Nat -> List Bool) (v : List Bool),
    x t = rep k false -> x r = v ->
    Exists fun y : Nat -> List Bool => RunsI (incP r t) (3 * k + 1) 4 x 7 y /\ y r = rep k false ++ v /\
      y t = [] /\ (forall i, Nat.beq i r = false -> Nat.beq i t = false -> y i = x i)
  | 0, x, v, ht, hr => ⟨x, run1I_popE (incP r t) 4 t 7 5 5 rfl x ht, hr, ht, fun _ _ _ => rfl⟩
  | k + 1, x, v, ht, hr => by
    have s1 := run1I_pop0 (incP r t) 4 t 7 5 5 rfl x (rep k false) ht
    have s2 := run1I_push (incP r t) 5 r false rfl (upd x t (rep k false))
    have s3 := run1I_jmp (incP r t) 6 4 rfl (upd (upd x t (rep k false)) r (false :: upd x t (rep k false) r))
    let x3 := upd (upd x t (rep k false)) r (false :: upd x t (rep k false) r)
    have h3t : x3 t = rep k false := by
      show upd (upd x t (rep k false)) r _ t = _
      rw [upd_other _ r t _ (ne_sym r t hrt)]; exact upd_same x t _
    have h3r : x3 r = false :: v := by
      show upd (upd x t (rep k false)) r _ r = _
      rw [upd_same, upd_other x t r _ hrt, hr]
    have ⟨y, hy, hyr, hyt, hyo⟩ := phaseR r t hrt k x3 (false :: v) h3t h3r
    have s12 := runsI_seq _ 1 1 4 5 6 x _ _ s1 s2
    have s123 := runsI_seq _ 2 1 4 6 4 x _ _ s12 s3
    have all := runsI_seq _ 3 (3 * k + 1) 4 4 7 x _ y s123 hy
    have en : 3 + (3 * k + 1) = 3 * (k + 1) + 1 := by
      rw [Nat.left_distrib, Nat.mul_one, ← Nat.add_assoc, Nat.add_comm 3 (3 * k)]
    rw [en] at all
    refine ⟨y, all, ?_, hyt, ?_⟩
    · rw [hyr]
      show rep k false ++ false :: v = false :: (rep k false ++ v)
      exact rep_snoc k v
    · intro i hi hti
      rw [hyo i hi hti]
      show upd (upd x t (rep k false)) r _ i = x i
      rw [upd_other _ r i _ hi]; exact upd_other x t i _ hti
where
  rep_snoc : forall (k : Nat) (v : List Bool), rep k false ++ false :: v = false :: (rep k false ++ v)
    | 0, _ => rfl
    | k + 1, v => congrArg (List.cons false) (rep_snoc k v)

theorem rep_aR : forall l : List Bool, rep (aK l) false ++ aR l = incB l
  | [] => rfl
  | false :: _ => rfl
  | true :: l => congrArg (List.cons false) (rep_aR l)

/-- **The increment: 6 k + 3 steps for k leading ones.** -/
theorem inc_run (r t : Nat) (hrt : Nat.beq r t = false) (l : List Bool) (x : Nat -> List Bool)
    (hr : x r = l) (ht : x t = []) :
    Exists fun y : Nat -> List Bool => RunsI (incP r t) ((3 * aK l + 2) + (3 * aK l + 1)) 0 x 7 y /\ y r = incB l /\
      y t = [] /\ (forall i, Nat.beq i r = false -> Nat.beq i t = false -> y i = x i) := by
  have ⟨y1, h1, h1r, h1t, h1o⟩ := phaseA r t hrt l 0 x hr ht
  have h1t' : y1 t = rep (aK l) false := h1t
  have ⟨y2, h2, h2r, h2t, h2o⟩ := phaseR r t hrt (aK l) y1 (aR l) h1t' h1r
  refine ⟨y2, runsI_seq _ _ _ 0 4 7 x y1 y2 h1 h2, ?_, h2t, fun i hi hti => (h2o i hi hti).trans (h1o i hi hti)⟩
  rw [h2r]; exact rep_aR l


theorem val_inc : forall (l : List Bool), val (incB l) = val l + 1
  | [] => rfl
  | false :: l => by
    show 1 + 2 * val l = (0 + 2 * val l) + 1
    rw [Nat.zero_add, Nat.add_comm]
  | true :: l => by
    show 0 + 2 * val (incB l) = (1 + 2 * val l) + 1
    rw [val_inc l, Nat.zero_add, Nat.left_distrib, Nat.mul_one, Nat.add_comm 1 (2 * val l), Nat.add_assoc]

theorem lt_half (a b : Nat) (h : 2 * a < 2 * b) : a < b :=
  match Nat.lt_or_ge a b with
  | Or.inl h1 => h1
  | Or.inr h2 => absurd (Nat.lt_of_lt_of_le h (Nat.mul_le_mul_left 2 h2)) (Nat.lt_irrefl _)

/-- **The increment keeps the width while the value fits.** -/
theorem len_inc : forall (l : List Bool), val l + 1 < 2 ^ l.length -> (incB l).length = l.length
  | [], h => absurd h (Nat.lt_irrefl 1)
  | false :: _, _ => rfl
  | true :: l, h => by
    show (incB l).length + 1 = l.length + 1
    have h' : 2 * (val l + 1) < 2 * 2 ^ l.length := by
      have e1 : 2 * (val l + 1) = (1 + 2 * val l) + 1 := by
        rw [Nat.left_distrib, Nat.mul_one, Nat.add_comm 1 (2 * val l), Nat.add_assoc]
      have e2 : 2 * 2 ^ l.length = 2 ^ (l.length + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
      rw [e1, e2]
      exact h
    rw [len_inc l (lt_half _ _ h')]

def incN : Nat -> List Bool -> List Bool
  | 0, l => l
  | n + 1, l => incB (incN n l)

theorem val_rep : forall (m : Nat), val (rep m false) = 0
  | 0 => rfl
  | m + 1 => by
    show 0 + 2 * val (rep m false) = 0
    rw [val_rep m]

theorem incN_val (m : Nat) : forall (n : Nat), val (incN n (rep m false)) = n
  | 0 => val_rep m
  | n + 1 => by
    show val (incB (incN n (rep m false))) = n + 1
    rw [val_inc, incN_val m n]

theorem len_rep : forall (m : Nat), (rep m false).length = m
  | 0 => rfl
  | m + 1 => congrArg (fun t => t + 1) (len_rep m)

/-- **n increments from m zeros hold n in m bits.** -/
theorem incN_len (m : Nat) : forall (n : Nat), n < 2 ^ m -> (incN n (rep m false)).length = m
  | 0, _ => len_rep m
  | n + 1, h => by
    have ih := incN_len m n (Nat.lt_trans (Nat.lt_succ_self n) h)
    show (incB (incN n (rep m false))).length = m
    rw [len_inc _ (by rw [incN_val, ih]; exact h), ih]

end Found.Pnp2903

#print axioms Found.Pnp2903.phaseA
#print axioms Found.Pnp2903.phaseR
#print axioms Found.Pnp2903.rep_aR
#print axioms Found.Pnp2903.inc_run
#print axioms Found.Pnp2903.val_inc
#print axioms Found.Pnp2903.lt_half
#print axioms Found.Pnp2903.len_inc
#print axioms Found.Pnp2903.val_rep
#print axioms Found.Pnp2903.incN_val
#print axioms Found.Pnp2903.len_rep
#print axioms Found.Pnp2903.incN_len
