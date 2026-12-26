/-
  T330 piece 2879. found/Pnp2879 -- cell 3, step C2b-3e-4: runs that stay inside the program, and placing them.
  Pnp68.frag_run moves a run of a program P into a larger program that holds P at offset o, provided the run stays on
  instructions of P (Inside). RunsI P n o x o' y is Runs together with Inside. One-step runs are RunsI (run1I_pop1,
  run1I_pop0, run1I_popE, run1I_push, run1I_jmp), RunsI composes (runsI_seq, via inside_seq), and a RunsI run of P
  from pc is a Runs run of the larger program from o + pc to o + o' (runsI_frag). So the register programs of
  Pnp2869-2878, rewritten with these lemmas, can be placed as fragments of one program.
    * RunsI, lt_add_cancel, inside_seq, runsI_seq, inside1, run1I_pop1, run1I_pop0, run1I_popE, run1I_push,
      run1I_jmp, runsI_frag, runsI_ext.
  CIC dependence: none.
-/
import found.Pnp68
import found.Pnp2869
namespace Found.Pnp2879
set_option autoImplicit false
open Found.Pnp20 (Ins Cfg upd run nthI run_add run_eqv Eqv)
open Found.Pnp21 (Runs runs_seq Frag)
open Found.Pnp68 (Inside frag_run)
open Found.Pnp2869 (run1_pop1 run1_pop0 run1_popE run1_push run1_jmp)

def RunsI (P : List Ins) (n o : Nat) (x : Nat -> List Bool) (o' : Nat) (y : Nat -> List Bool) : Prop :=
  Runs P n o x o' y /\ Inside P n (Cfg.mk o x)

theorem lt_add_cancel : forall (a b c : Nat), a + b < a + c -> b < c
  | 0, b, c, h => by rw [Nat.zero_add, Nat.zero_add] at h; exact h
  | a + 1, b, c, h => by
    rw [Nat.add_right_comm a 1 b, Nat.add_right_comm a 1 c] at h
    exact lt_add_cancel a b c (Nat.lt_of_succ_lt_succ h)

theorem inside_seq (P : List Ins) (n1 n2 o1 o2 : Nat) (x y : Nat -> List Bool)
    (h1 : Inside P n1 (Cfg.mk o1 x)) (hr : Runs P n1 o1 x o2 y) (h2 : Inside P n2 (Cfg.mk o2 y)) :
    Inside P (n1 + n2) (Cfg.mk o1 x) := by
  intro m hm
  cases Nat.lt_or_ge m n1 with
  | inl hl => exact h1 m hl
  | inr hg =>
    have ⟨k, hk⟩ := Nat.le.dest hg
    have hk2 : k < n2 := lt_add_cancel n1 k n2 (by rw [hk]; exact hm)
    have ⟨ins, hi⟩ := h2 k hk2
    refine ⟨ins, ?_⟩
    have e : Eqv (run P n1 (Cfg.mk o1 x)) (Cfg.mk o2 y) := And.intro hr.1 hr.2
    have e2 := run_eqv P k _ _ e
    rw [← hk, run_add, e2.1]
    exact hi

theorem runsI_seq (P : List Ins) (n1 n2 o1 o2 o3 : Nat) (x y z : Nat -> List Bool)
    (h1 : RunsI P n1 o1 x o2 y) (h2 : RunsI P n2 o2 y o3 z) : RunsI P (n1 + n2) o1 x o3 z :=
  And.intro (runs_seq P n1 n2 o1 o2 o3 x y z h1.1 h2.1) (inside_seq P n1 n2 o1 o2 x y h1.2 h1.1 h2.2)

theorem inside1 (P : List Ins) (o : Nat) (x : Nat -> List Bool) (ins : Ins) (h : nthI P o = some ins) :
    Inside P 1 (Cfg.mk o x) := fun m hm => by
  have e : m = 0 := Nat.le_antisymm (Nat.le_of_lt_succ hm) (Nat.zero_le m)
  rw [e]
  exact ⟨ins, h⟩

theorem run1I_pop1 (p : List Ins) (o r e z w : Nat) (h : nthI p o = some (.pop r e z w)) (x : Nat -> List Bool)
    (l : List Bool) (hx : x r = true :: l) : RunsI p 1 o x w (upd x r l) :=
  And.intro (run1_pop1 p o r e z w h x l hx) (inside1 p o x _ h)

theorem run1I_pop0 (p : List Ins) (o r e z w : Nat) (h : nthI p o = some (.pop r e z w)) (x : Nat -> List Bool)
    (l : List Bool) (hx : x r = false :: l) : RunsI p 1 o x z (upd x r l) :=
  And.intro (run1_pop0 p o r e z w h x l hx) (inside1 p o x _ h)

theorem run1I_popE (p : List Ins) (o r e z w : Nat) (h : nthI p o = some (.pop r e z w)) (x : Nat -> List Bool)
    (hx : x r = []) : RunsI p 1 o x e x :=
  And.intro (run1_popE p o r e z w h x hx) (inside1 p o x _ h)

theorem run1I_push (p : List Ins) (o r : Nat) (b : Bool) (h : nthI p o = some (.push r b)) (x : Nat -> List Bool) :
    RunsI p 1 o x (o + 1) (upd x r (b :: x r)) :=
  And.intro (run1_push p o r b h x) (inside1 p o x _ h)

theorem run1I_jmp (p : List Ins) (o l : Nat) (h : nthI p o = some (.jmp l)) (x : Nat -> List Bool) :
    RunsI p 1 o x l x :=
  And.intro (run1_jmp p o l h x) (inside1 p o x _ h)

theorem runsI_ext (p : List Ins) (n o o' : Nat) (x y y' : Nat -> List Bool) (h : RunsI p n o x o' y)
    (e : forall i, y i = y' i) : RunsI p n o x o' y' :=
  And.intro (And.intro h.1.1 (fun i => (h.1.2 i).trans (e i))) h.2

/-- **A run inside P is a run of any program holding P at offset o.** -/
theorem runsI_frag (prog : List Ins) (o : Nat) (P : List Ins) (hf : Frag prog o P) (n pc e : Nat)
    (x y : Nat -> List Bool) (h : RunsI P n pc x e y) : Runs prog n (o + pc) x (o + e) y := by
  have r := frag_run prog o P hf n pc x h.2
  refine And.intro ?_ (fun i => ?_)
  · rw [r.1, h.1.1]
  · rw [r.2]; exact h.1.2 i

end Found.Pnp2879

#print axioms Found.Pnp2879.lt_add_cancel
#print axioms Found.Pnp2879.inside_seq
#print axioms Found.Pnp2879.runsI_seq
#print axioms Found.Pnp2879.inside1
#print axioms Found.Pnp2879.run1I_pop1
#print axioms Found.Pnp2879.run1I_pop0
#print axioms Found.Pnp2879.run1I_popE
#print axioms Found.Pnp2879.run1I_push
#print axioms Found.Pnp2879.run1I_jmp
#print axioms Found.Pnp2879.runsI_ext
#print axioms Found.Pnp2879.runsI_frag
