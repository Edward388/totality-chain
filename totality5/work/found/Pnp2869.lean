/-
  T330 piece 2869. found/Pnp2869 -- cell 3, path (F1) of C2b: a binary counter on the register machine.
  The loop of Owf229 counts in unary, so 2^{n'} rounds cost poly(2^{n'}) fuel. A counter held in binary (least
  significant bit first) in register r is incremented by incP r t: pop the leading ones of r onto the scratch
  register t as zeros, set the first zero (or the end) to one, and push the zeros back. With k leading ones this takes
  6 k + 3 steps (inc_run), and the register then holds incB of the old value; every other register is unchanged.
    * incB, aK, aR, rep, incP, run1_pop1, run1_pop0, run1_popE, run1_push, run1_jmp, runs_ext, phaseA, phaseR,
      rep_aR, inc_run.
  CIC dependence: none.
-/
import found.Pnp21
namespace Found.Pnp2869
set_option autoImplicit false
open Found.Pnp20 (Ins Cfg upd step run nthI popTo upd_same upd_other beq_refl')
open Found.Pnp21 (Runs runs_seq)

/-- Binary increment, least significant bit first. -/
def incB : List Bool -> List Bool
  | [] => [true]
  | false :: l => true :: l
  | true :: l => false :: incB l

/-- Number of leading ones. -/
def aK : List Bool -> Nat
  | [] => 0
  | false :: _ => 0
  | true :: l => aK l + 1

/-- The value after the first phase: the first zero (or the end) set to one. -/
def aR : List Bool -> List Bool
  | [] => [true]
  | false :: l => true :: l
  | true :: l => aR l

def rep (k : Nat) (b : Bool) : List Bool :=
  match k with
  | 0 => []
  | k + 1 => b :: rep k b

/-- The increment program on counter r with scratch register t (t empty at the start). Halts at 7. -/
def incP (r t : Nat) : List Ins :=
  [.pop r 3 3 1, .push t false, .jmp 0, .push r true, .pop t 7 5 5, .push r false, .jmp 4]

theorem runs_ext (p : List Ins) (n o o' : Nat) (x y y' : Nat -> List Bool) (h : Runs p n o x o' y)
    (e : forall i, y i = y' i) : Runs p n o x o' y' :=
  And.intro h.1 (fun i => (h.2 i).trans (e i))

theorem run1_pop1 (p : List Ins) (o r e z w : Nat) (h : nthI p o = some (.pop r e z w)) (x : Nat -> List Bool)
    (l : List Bool) (hx : x r = true :: l) : Runs p 1 o x w (upd x r l) := by
  show (step p (Cfg.mk o x)).pc = w /\ forall i, (step p (Cfg.mk o x)).regs i = upd x r l i
  have e1 : step p (Cfg.mk o x) = popTo (Cfg.mk o x) r e z w (x r) := by
    show Found.Pnp20.exec (Cfg.mk o x) (nthI p o) = _
    rw [h]; rfl
  rw [e1, hx]
  exact And.intro rfl (fun _ => rfl)

theorem run1_pop0 (p : List Ins) (o r e z w : Nat) (h : nthI p o = some (.pop r e z w)) (x : Nat -> List Bool)
    (l : List Bool) (hx : x r = false :: l) : Runs p 1 o x z (upd x r l) := by
  show (step p (Cfg.mk o x)).pc = z /\ forall i, (step p (Cfg.mk o x)).regs i = upd x r l i
  have e1 : step p (Cfg.mk o x) = popTo (Cfg.mk o x) r e z w (x r) := by
    show Found.Pnp20.exec (Cfg.mk o x) (nthI p o) = _
    rw [h]; rfl
  rw [e1, hx]
  exact And.intro rfl (fun _ => rfl)

theorem run1_popE (p : List Ins) (o r e z w : Nat) (h : nthI p o = some (.pop r e z w)) (x : Nat -> List Bool)
    (hx : x r = []) : Runs p 1 o x e x := by
  show (step p (Cfg.mk o x)).pc = e /\ forall i, (step p (Cfg.mk o x)).regs i = x i
  have e1 : step p (Cfg.mk o x) = popTo (Cfg.mk o x) r e z w (x r) := by
    show Found.Pnp20.exec (Cfg.mk o x) (nthI p o) = _
    rw [h]; rfl
  rw [e1, hx]
  exact And.intro rfl (fun _ => rfl)

theorem run1_push (p : List Ins) (o r : Nat) (b : Bool) (h : nthI p o = some (.push r b)) (x : Nat -> List Bool) :
    Runs p 1 o x (o + 1) (upd x r (b :: x r)) := by
  show (step p (Cfg.mk o x)).pc = o + 1 /\ forall i, (step p (Cfg.mk o x)).regs i = upd x r (b :: x r) i
  have e1 : step p (Cfg.mk o x) = Cfg.mk (o + 1) (upd x r (b :: x r)) := by
    show Found.Pnp20.exec (Cfg.mk o x) (nthI p o) = _
    rw [h]; rfl
  rw [e1]
  exact And.intro rfl (fun _ => rfl)

theorem run1_jmp (p : List Ins) (o l : Nat) (h : nthI p o = some (.jmp l)) (x : Nat -> List Bool) :
    Runs p 1 o x l x := by
  show (step p (Cfg.mk o x)).pc = l /\ forall i, (step p (Cfg.mk o x)).regs i = x i
  have e1 : step p (Cfg.mk o x) = Cfg.mk l x := by
    show Found.Pnp20.exec (Cfg.mk o x) (nthI p o) = _
    rw [h]; rfl
  rw [e1]
  exact And.intro rfl (fun _ => rfl)

theorem ne_sym (a b : Nat) (h : Nat.beq a b = false) : Nat.beq b a = false :=
  Found.Pnp2.beq_false_of_ne b a (fun e => by rw [e, beq_refl'] at h; exact Bool.noConfusion h)

/-- Phase A: pop the leading ones onto t as zeros, then set the first zero (or the end) to one; ends at 4. -/
theorem phaseA (r t : Nat) (hrt : Nat.beq r t = false) : forall (l : List Bool) (j : Nat) (x : Nat -> List Bool),
    x r = l -> x t = rep j false ->
    Exists fun y : Nat -> List Bool => Runs (incP r t) (3 * aK l + 2) 0 x 4 y /\ y r = aR l /\
      y t = rep (aK l + j) false /\ (forall i, Nat.beq i r = false -> Nat.beq i t = false -> y i = x i)
  | [], j, x, hr, ht => by
    have s1 := run1_popE (incP r t) 0 r 3 3 1 rfl x hr
    have s2 := run1_push (incP r t) 3 r true rfl x
    refine ⟨upd x r (true :: x r), runs_seq _ 1 1 0 3 4 x x _ s1 s2, ?_, ?_, ?_⟩
    · rw [upd_same, hr]; rfl
    · rw [upd_other x r t _ (ne_sym r t hrt), ht]; exact congrArg (fun k => rep k false) (Nat.zero_add j).symm
    · intro i hi _; exact upd_other x r i _ hi
  | false :: l, j, x, hr, ht => by
    have s1 := run1_pop0 (incP r t) 0 r 3 3 1 rfl x l hr
    have s2 := run1_push (incP r t) 3 r true rfl (upd x r l)
    refine ⟨upd (upd x r l) r (true :: upd x r l r), runs_seq _ 1 1 0 3 4 x _ _ s1 s2, ?_, ?_, ?_⟩
    · rw [upd_same, upd_same]; rfl
    · rw [upd_other _ r t _ (ne_sym r t hrt), upd_other x r t _ (ne_sym r t hrt), ht]
      exact congrArg (fun k => rep k false) (Nat.zero_add j).symm
    · intro i hi _; rw [upd_other _ r i _ hi]; exact upd_other x r i _ hi
  | true :: l, j, x, hr, ht => by
    have s1 := run1_pop1 (incP r t) 0 r 3 3 1 rfl x l hr
    have s2 := run1_push (incP r t) 1 t false rfl (upd x r l)
    have s3 := run1_jmp (incP r t) 2 0 rfl (upd (upd x r l) t (false :: upd x r l t))
    let x3 := upd (upd x r l) t (false :: upd x r l t)
    have h3r : x3 r = l := by
      show upd (upd x r l) t (false :: upd x r l t) r = l
      rw [upd_other _ t r _ hrt]; exact upd_same x r l
    have h3t : x3 t = rep (j + 1) false := by
      show upd (upd x r l) t (false :: upd x r l t) t = _
      rw [upd_same, upd_other x r t _ (ne_sym r t hrt), ht]; rfl
    have ⟨y, hy, hyr, hyt, hyo⟩ := phaseA r t hrt l (j + 1) x3 h3r h3t
    have s12 := runs_seq _ 1 1 0 1 2 x _ _ s1 s2
    have s123 := runs_seq _ 2 1 0 2 0 x _ _ s12 s3
    have all := runs_seq _ 3 (3 * aK l + 2) 0 0 4 x _ y s123 hy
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
    Exists fun y : Nat -> List Bool => Runs (incP r t) (3 * k + 1) 4 x 7 y /\ y r = rep k false ++ v /\
      y t = [] /\ (forall i, Nat.beq i r = false -> Nat.beq i t = false -> y i = x i)
  | 0, x, v, ht, hr => ⟨x, run1_popE (incP r t) 4 t 7 5 5 rfl x ht, hr, ht, fun _ _ _ => rfl⟩
  | k + 1, x, v, ht, hr => by
    have s1 := run1_pop0 (incP r t) 4 t 7 5 5 rfl x (rep k false) ht
    have s2 := run1_push (incP r t) 5 r false rfl (upd x t (rep k false))
    have s3 := run1_jmp (incP r t) 6 4 rfl (upd (upd x t (rep k false)) r (false :: upd x t (rep k false) r))
    let x3 := upd (upd x t (rep k false)) r (false :: upd x t (rep k false) r)
    have h3t : x3 t = rep k false := by
      show upd (upd x t (rep k false)) r _ t = _
      rw [upd_other _ r t _ (ne_sym r t hrt)]; exact upd_same x t _
    have h3r : x3 r = false :: v := by
      show upd (upd x t (rep k false)) r _ r = _
      rw [upd_same, upd_other x t r _ hrt, hr]
    have ⟨y, hy, hyr, hyt, hyo⟩ := phaseR r t hrt k x3 (false :: v) h3t h3r
    have s12 := runs_seq _ 1 1 4 5 6 x _ _ s1 s2
    have s123 := runs_seq _ 2 1 4 6 4 x _ _ s12 s3
    have all := runs_seq _ 3 (3 * k + 1) 4 4 7 x _ y s123 hy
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
    Exists fun y : Nat -> List Bool => Runs (incP r t) ((3 * aK l + 2) + (3 * aK l + 1)) 0 x 7 y /\ y r = incB l /\
      y t = [] /\ (forall i, Nat.beq i r = false -> Nat.beq i t = false -> y i = x i) := by
  have ⟨y1, h1, h1r, h1t, h1o⟩ := phaseA r t hrt l 0 x hr ht
  have h1t' : y1 t = rep (aK l) false := h1t
  have ⟨y2, h2, h2r, h2t, h2o⟩ := phaseR r t hrt (aK l) y1 (aR l) h1t' h1r
  refine ⟨y2, runs_seq _ _ _ 0 4 7 x y1 y2 h1 h2, ?_, h2t, fun i hi hti => (h2o i hi hti).trans (h1o i hi hti)⟩
  rw [h2r]; exact rep_aR l

end Found.Pnp2869

#print axioms Found.Pnp2869.runs_ext
#print axioms Found.Pnp2869.run1_pop1
#print axioms Found.Pnp2869.run1_pop0
#print axioms Found.Pnp2869.run1_popE
#print axioms Found.Pnp2869.run1_push
#print axioms Found.Pnp2869.run1_jmp
#print axioms Found.Pnp2869.ne_sym
#print axioms Found.Pnp2869.phaseA
#print axioms Found.Pnp2869.phaseR
#print axioms Found.Pnp2869.rep_aR
#print axioms Found.Pnp2869.inc_run
