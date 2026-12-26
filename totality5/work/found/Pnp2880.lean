/-
  T330 piece 2880. found/Pnp2880 -- cell 3, step C2b-3e-5: the word programs as runs that stay inside.
  The runs of Pnp2876-2878 restated in RunsI form (Pnp2879), so that runsI_frag places them in a larger program:
  wmv_run, wmv_blk (move a word), wcp_run (copy a word into two registers), wloop and wenc_run (write a word back).
  Same statements and step counts as before, with Runs replaced by RunsI.
    * wmv_run, wmv_blk, wcp_run, wloop, wenc_run.
  CIC dependence: none.
-/
import found.Pnp2877
import found.Pnp2878
import found.Pnp2879
namespace Found.Pnp2880
set_option autoImplicit false
open Found.Pnp20 (Ins upd revApp upd_same upd_other)
open Found.Pnp2869 (ne_sym)
open Found.Pnp2879 (RunsI runsI_seq run1I_pop1 run1I_pop0 run1I_popE run1I_push run1I_jmp)
open Found.Pnp2876 (encW endB wmvP)
open Found.Pnp2877 (wcpP)
open Found.Pnp2878 (wencP)



/-- **Moving one word: 4 w + 2 steps, exit 7.** -/
theorem wmv_run (r s : Nat) (hrs : Nat.beq r s = false) : forall (l rest m : List Bool) (x : Nat -> List Bool),
    x r = encW l ++ rest -> x s = m ->
    Exists fun y : Nat -> List Bool => RunsI (wmvP r s) (4 * l.length + 2) 0 x 7 y /\ y r = rest /\
      y s = revApp l m /\ (forall i, Nat.beq i r = false -> Nat.beq i s = false -> y i = x i)
  | [], rest, m, x, hr, hs => by
    have s1 := run1I_pop0 (wmvP r s) 0 r 9 1 2 rfl x (false :: rest) hr
    have h1 : upd x r (false :: rest) r = false :: rest := upd_same x r _
    have s2 := run1I_pop0 (wmvP r s) 1 r 9 7 8 rfl _ rest h1
    refine ⟨upd (upd x r (false :: rest)) r rest, runsI_seq _ 1 1 0 1 7 x _ _ s1 s2, upd_same _ r rest, ?_, ?_⟩
    · rw [upd_other _ r s _ (ne_sym r s hrs), upd_other x r s _ (ne_sym r s hrs), hs]; rfl
    · intro i hi _; rw [upd_other _ r i _ hi]; exact upd_other x r i _ hi
  | b :: l, rest, m, x, hr, hs => by
    have s1 := run1I_pop1 (wmvP r s) 0 r 9 1 2 rfl x (b :: (encW l ++ rest)) hr
    have h1 : upd x r (b :: (encW l ++ rest)) r = b :: (encW l ++ rest) := upd_same x r _
    let x2 := upd (upd x r (b :: (encW l ++ rest))) r (encW l ++ rest)
    have pre : RunsI (wmvP r s) 4 0 x 0 (upd x2 s (b :: x2 s)) := by
      cases b with
      | false =>
        have s2 := run1I_pop0 (wmvP r s) 2 r 9 3 5 rfl _ (encW l ++ rest) h1
        have s3 := run1I_push (wmvP r s) 3 s false rfl x2
        have s4 := run1I_jmp (wmvP r s) 4 0 rfl (upd x2 s (false :: x2 s))
        exact runsI_seq _ 3 1 0 4 0 x _ _ (runsI_seq _ 2 1 0 3 4 x _ _ (runsI_seq _ 1 1 0 2 3 x _ _ s1 s2) s3) s4
      | true =>
        have s2 := run1I_pop1 (wmvP r s) 2 r 9 3 5 rfl _ (encW l ++ rest) h1
        have s3 := run1I_push (wmvP r s) 5 s true rfl x2
        have s4 := run1I_jmp (wmvP r s) 6 0 rfl (upd x2 s (true :: x2 s))
        exact runsI_seq _ 3 1 0 6 0 x _ _ (runsI_seq _ 2 1 0 5 6 x _ _ (runsI_seq _ 1 1 0 2 5 x _ _ s1 s2) s3) s4
    have x2s : x2 s = m := by
      show upd (upd x r _) r _ s = m
      rw [upd_other _ r s _ (ne_sym r s hrs), upd_other x r s _ (ne_sym r s hrs), hs]
    have x3r : upd x2 s (b :: x2 s) r = encW l ++ rest := by
      rw [upd_other _ s r _ hrs]; exact upd_same _ r _
    have x3s : upd x2 s (b :: x2 s) s = b :: m := by rw [upd_same, x2s]
    have ⟨y, hy, hyr, hys, hyo⟩ := wmv_run r s hrs l rest (b :: m) _ x3r x3s
    have all := runsI_seq _ 4 (4 * l.length + 2) 0 0 7 x _ y pre hy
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
    RunsI (wmvP r s) 2 0 x 8 (upd (upd x r (true :: rest)) r rest) := by
  have s1 := run1I_pop0 (wmvP r s) 0 r 9 1 2 rfl x (true :: rest) hr
  have h1 : upd x r (true :: rest) r = true :: rest := upd_same x r _
  have s2 := run1I_pop1 (wmvP r s) 1 r 9 7 8 rfl _ rest h1
  exact runsI_seq _ 1 1 0 1 8 x _ _ s1 s2



theorem wcp_run (r s t : Nat) (hrs : Nat.beq r s = false) (hrt : Nat.beq r t = false) (hst : Nat.beq s t = false) :
    forall (l rest m n : List Bool) (x : Nat -> List Bool),
    x r = encW l ++ rest -> x s = m -> x t = n ->
    Exists fun y : Nat -> List Bool => RunsI (wcpP r s t) (5 * l.length + 2) 0 x 9 y /\ y r = rest /\
      y s = revApp l m /\ y t = revApp l n /\
      (forall i, Nat.beq i r = false -> Nat.beq i s = false -> Nat.beq i t = false -> y i = x i)
  | [], rest, m, n, x, hr, hs, ht => by
    have s1 := run1I_pop0 (wcpP r s t) 0 r 11 1 2 rfl x (false :: rest) hr
    have h1 : upd x r (false :: rest) r = false :: rest := upd_same x r _
    have s2 := run1I_pop0 (wcpP r s t) 1 r 11 9 10 rfl _ rest h1
    refine ⟨upd (upd x r (false :: rest)) r rest, runsI_seq _ 1 1 0 1 9 x _ _ s1 s2, upd_same _ r rest, ?_, ?_, ?_⟩
    · rw [upd_other _ r s _ (ne_sym r s hrs), upd_other x r s _ (ne_sym r s hrs), hs]; rfl
    · rw [upd_other _ r t _ (ne_sym r t hrt), upd_other x r t _ (ne_sym r t hrt), ht]; rfl
    · intro i hi _ _; rw [upd_other _ r i _ hi]; exact upd_other x r i _ hi
  | b :: l, rest, m, n, x, hr, hs, ht => by
    have s1 := run1I_pop1 (wcpP r s t) 0 r 11 1 2 rfl x (b :: (encW l ++ rest)) hr
    have h1 : upd x r (b :: (encW l ++ rest)) r = b :: (encW l ++ rest) := upd_same x r _
    let x2 := upd (upd x r (b :: (encW l ++ rest))) r (encW l ++ rest)
    let x3 := upd x2 s (b :: x2 s)
    have pre : RunsI (wcpP r s t) 5 0 x 0 (upd x3 t (b :: x3 t)) := by
      cases b with
      | false =>
        have s2 := run1I_pop0 (wcpP r s t) 2 r 11 3 6 rfl _ (encW l ++ rest) h1
        have s3 := run1I_push (wcpP r s t) 3 s false rfl x2
        have s4 := run1I_push (wcpP r s t) 4 t false rfl (upd x2 s (false :: x2 s))
        have s5 := run1I_jmp (wcpP r s t) 5 0 rfl (upd (upd x2 s (false :: x2 s)) t (false :: upd x2 s (false :: x2 s) t))
        exact runsI_seq _ 4 1 0 5 0 x _ _ (runsI_seq _ 3 1 0 4 5 x _ _ (runsI_seq _ 2 1 0 3 4 x _ _
          (runsI_seq _ 1 1 0 2 3 x _ _ s1 s2) s3) s4) s5
      | true =>
        have s2 := run1I_pop1 (wcpP r s t) 2 r 11 3 6 rfl _ (encW l ++ rest) h1
        have s3 := run1I_push (wcpP r s t) 6 s true rfl x2
        have s4 := run1I_push (wcpP r s t) 7 t true rfl (upd x2 s (true :: x2 s))
        have s5 := run1I_jmp (wcpP r s t) 8 0 rfl (upd (upd x2 s (true :: x2 s)) t (true :: upd x2 s (true :: x2 s) t))
        exact runsI_seq _ 4 1 0 8 0 x _ _ (runsI_seq _ 3 1 0 7 8 x _ _ (runsI_seq _ 2 1 0 6 7 x _ _
          (runsI_seq _ 1 1 0 2 6 x _ _ s1 s2) s3) s4) s5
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
    have all := runsI_seq _ 5 (5 * l.length + 2) 0 0 9 x _ y pre hy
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



theorem wloop (s u : Nat) (hsu : Nat.beq s u = false) : forall (q p v : List Bool) (x : Nat -> List Bool),
    x s = q -> x u = encW p ++ v ->
    Exists fun y : Nat -> List Bool => RunsI (wencP s u) (4 * q.length + 1) 2 x 9 y /\ y s = [] /\
      y u = encW (revApp q p) ++ v /\ (forall i, Nat.beq i s = false -> Nat.beq i u = false -> y i = x i)
  | [], p, v, x, hs, hu => ⟨x, run1I_popE (wencP s u) 2 s 9 3 6 rfl x hs, hs, hu, fun _ _ _ => rfl⟩
  | c :: q, p, v, x, hs, hu => by
    have s1 : RunsI (wencP s u) 1 2 x (cond c 6 3) (upd x s q) := by
      cases c with
      | false => exact run1I_pop0 (wencP s u) 2 s 9 3 6 rfl x q hs
      | true => exact run1I_pop1 (wencP s u) 2 s 9 3 6 rfl x q hs
    let x1 := upd x s q
    let x2 := upd x1 u (c :: x1 u)
    let x3 := upd x2 u (true :: x2 u)
    have pre : RunsI (wencP s u) 4 2 x 2 x3 := by
      cases c with
      | false =>
        have s2 := run1I_push (wencP s u) 3 u false rfl x1
        have s3 := run1I_push (wencP s u) 4 u true rfl x2
        have s4 := run1I_jmp (wencP s u) 5 2 rfl x3
        exact runsI_seq _ 3 1 2 5 2 x _ _ (runsI_seq _ 2 1 2 4 5 x _ _ (runsI_seq _ 1 1 2 3 4 x _ _ s1 s2) s3) s4
      | true =>
        have s2 := run1I_push (wencP s u) 6 u true rfl x1
        have s3 := run1I_push (wencP s u) 7 u true rfl x2
        have s4 := run1I_jmp (wencP s u) 8 2 rfl x3
        exact runsI_seq _ 3 1 2 8 2 x _ _ (runsI_seq _ 2 1 2 7 8 x _ _ (runsI_seq _ 1 1 2 6 7 x _ _ s1 s2) s3) s4
    have x1u : x1 u = encW p ++ v := by
      show upd x s q u = _
      rw [upd_other x s u q (ne_sym s u hsu), hu]
    have x3s : x3 s = q := by
      show upd x2 u _ s = q
      rw [upd_other _ u s _ hsu]
      show upd x1 u _ s = q
      rw [upd_other _ u s _ hsu]; exact upd_same x s q
    have x3u : x3 u = encW (c :: p) ++ v := by
      show upd x2 u (true :: x2 u) u = _
      rw [upd_same]
      show true :: upd x1 u (c :: x1 u) u = _
      rw [upd_same, x1u]; rfl
    have ⟨y, hy, hys, hyu, hyo⟩ := wloop s u hsu q (c :: p) v x3 x3s x3u
    have all := runsI_seq _ 4 (4 * q.length + 1) 2 2 9 x x3 y pre hy
    have en : 4 + (4 * q.length + 1) = 4 * (c :: q).length + 1 := by
      show 4 + (4 * q.length + 1) = 4 * (q.length + 1) + 1
      rw [Nat.left_distrib, Nat.mul_one, ← Nat.add_assoc, Nat.add_comm 4 (4 * q.length)]
    rw [en] at all
    refine ⟨y, all, hys, hyu, fun i his hiu => ?_⟩
    rw [hyo i his hiu]
    show upd (upd (upd x s q) u _) u _ i = x i
    rw [upd_other _ u i _ hiu, upd_other _ u i _ hiu]; exact upd_other x s i q his

/-- **Writing a word back: u becomes encW (revApp q []) ++ u in 4 |q| + 3 steps.** -/
theorem wenc_run (s u : Nat) (hsu : Nat.beq s u = false) (q v : List Bool) (x : Nat -> List Bool)
    (hs : x s = q) (hu : x u = v) :
    Exists fun y : Nat -> List Bool => RunsI (wencP s u) (2 + (4 * q.length + 1)) 0 x 9 y /\ y s = [] /\
      y u = encW (revApp q []) ++ v /\ (forall i, Nat.beq i s = false -> Nat.beq i u = false -> y i = x i) := by
  have s1 := run1I_push (wencP s u) 0 u false rfl x
  let x1 := upd x u (false :: x u)
  have s2 := run1I_push (wencP s u) 1 u false rfl x1
  let x2 := upd x1 u (false :: x1 u)
  have x2s : x2 s = q := by
    show upd x1 u _ s = q
    rw [upd_other _ u s _ hsu]
    show upd x u _ s = q
    rw [upd_other _ u s _ hsu]; exact hs
  have x2u : x2 u = encW [] ++ v := by
    show upd x1 u (false :: x1 u) u = _
    rw [upd_same]
    show false :: upd x u (false :: x u) u = _
    rw [upd_same, hu]; rfl
  have ⟨y, hy, hys, hyu, hyo⟩ := wloop s u hsu q [] v x2 x2s x2u
  refine ⟨y, runsI_seq _ 2 _ 0 2 9 x x2 y (runsI_seq _ 1 1 0 1 2 x x1 x2 s1 s2) hy, hys, hyu, fun i his hiu => ?_⟩
  rw [hyo i his hiu]
  show upd (upd x u _) u _ i = x i
  rw [upd_other _ u i _ hiu]; exact upd_other x u i _ hiu

end Found.Pnp2880

#print axioms Found.Pnp2880.wmv_run
#print axioms Found.Pnp2880.wmv_blk
#print axioms Found.Pnp2880.wcp_run
#print axioms Found.Pnp2880.wloop
#print axioms Found.Pnp2880.wenc_run
