/-
  T330 piece 274. found/Pnp274 -- a register program that doubles a unary register once per
  element of a counter (route W, step W4a: exponential padding).

  dbl c a s: the outer loop pops the counter c; its body is an inner loop that pops a and pushes
  two ones onto s for each element, followed by MOVE s a. From c = l, a = 1^m, s = [] the program
  exits at pc 11 with a = 1^(2^|l| * m), s = [], c = [] and every other register unchanged.
    * dbl, fin, in_body, in_iter, in_run, dbl_frag, mvR, mv_run;
    * fo, nbo, out_body, out_keep, dN, dN_val, out_iter, dbl_run.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp273

namespace Found.Pnp274

open Found.Pnp9 (pow2)
open Found.Pnp20 (Ins Cfg run upd selR nthI move revApp upd_same upd_other beq_refl')
open Found.Pnp21 (Frag Runs runs_seq frag_move_run shift)
open Found.Pnp22 (steps iter loop_run)
open Found.Pnp23 (tr revApp_tr)
open Found.Owf147 (tr_len)

section
variable (c a s : Nat)

def dbl : List Ins :=
  [.pop c 11 1 1, .pop a 5 2 2, .push s true, .push s true, .jmp 1,
   .pop s 10 6 8, .push a false, .jmp 5, .push a true, .jmp 5, .jmp 0]

def fin (x : Nat -> List Bool) : Nat -> List Bool := upd x s (true :: true :: x s)

theorem in_body (x : Nat -> List Bool) : Runs (dbl c a s) 2 2 x 4 (fin s x) := by
  refine And.intro rfl (fun i => ?_)
  show selR (Nat.beq i s) (true :: selR (Nat.beq s s) (true :: x s) (x s)) (selR (Nat.beq i s) (true :: x s) (x i)) =
    selR (Nat.beq i s) (true :: true :: x s) (x i)
  rw [beq_refl']
  cases Nat.beq i s <;> rfl

theorem tr_two (k : Nat) (w : List Bool) : tr k ++ true :: true :: w = tr ((k + 1) + 1) ++ w := by
  rw [Found.Pnp253.tr_snoc, Found.Pnp253.tr_snoc]
  rfl

theorem two_succ (n : Nat) : (n + 1) + (n + 1) = (n + n + 1) + 1 :=
  congrArg Nat.succ (Nat.succ_add n n)

theorem in_iter (has : Nat.beq a s = false) (hsa : Nat.beq s a = false) : forall (l : List Bool) (x : Nat -> List Bool),
    x a = l -> iter a (fin s) l x a = [] /\ iter a (fin s) l x s = tr (l.length + l.length) ++ x s /\
      (forall i, Nat.beq i a = false -> Nat.beq i s = false -> iter a (fin s) l x i = x i)
  | [], x, hx => And.intro hx (And.intro rfl (fun _ _ _ => rfl))
  | _ :: l, x, _ => by
    have ya : fin s (upd x a l) a = l := (upd_other _ s a _ has).trans (upd_same x a l)
    have ys : fin s (upd x a l) s = true :: true :: x s := by
      show upd (upd x a l) s (true :: true :: upd x a l s) s = _
      rw [upd_same, upd_other x a s l hsa]
    have ⟨A, S, O⟩ := in_iter has hsa l (fin s (upd x a l)) ya
    refine And.intro A (And.intro ?_ (fun i hia his => ?_))
    · show iter a (fin s) l (fin s (upd x a l)) s = tr ((l.length + 1) + (l.length + 1)) ++ x s
      rw [S, ys, tr_two, two_succ]
    · show iter a (fin s) l (fin s (upd x a l)) i = x i
      rw [O i hia his]
      show upd (upd x a l) s _ i = x i
      rw [upd_other _ s i _ his, upd_other x a i l hia]

theorem in_run (has : Nat.beq a s = false) (x : Nat -> List Bool) :
    Runs (dbl c a s) (steps a (fun _ => 2) (fin s) (x a) x) 1 x 5 (iter a (fin s) (x a) x) :=
  loop_run a (fun _ => 2) (fin s) (dbl c a s) 1 2 5 rfl rfl (fun y => in_body c a s y)
    (fun y => upd_other y s a _ has) (x a) x rfl

theorem dbl_frag : Frag (dbl c a s) 5 (move s a) := fun i ins h =>
  match i, h with
  | 0, h => by cases h; rfl
  | 1, h => by cases h; rfl
  | 2, h => by cases h; rfl
  | 3, h => by cases h; rfl
  | 4, h => by cases h; rfl
  | _ + 5, h => by cases h

def mvR (y : Nat -> List Bool) : Nat -> List Bool := upd (upd y a (revApp (y s) (y a))) s []

theorem mv_run (hsa : Nat.beq s a = false) (y : Nat -> List Bool) :
    Runs (dbl c a s) (3 * (y s).length + 1) 5 y 10 (mvR a s y) := by
  have mv := frag_move_run (dbl c a s) 5 s a (dbl_frag c a s) hsa (y s) (y a) y rfl rfl
  refine And.intro mv.1 (fun i => ?_)
  show _ = selR (Nat.beq i s) [] (selR (Nat.beq i a) (revApp (y s) (y a)) (y i))
  cases hi : Nat.beq i s with
  | true =>
    rw [Found.Pnp2.beq_eq i s hi]
    exact mv.2.1
  | false =>
    cases hj : Nat.beq i a with
    | true =>
      rw [Found.Pnp2.beq_eq i a hj]
      exact mv.2.2.1
    | false => exact mv.2.2.2 i hi hj

def fo (x : Nat -> List Bool) : Nat -> List Bool := mvR a s (iter a (fin s) (x a) x)

def nbo (x : Nat -> List Bool) : Nat :=
  steps a (fun _ => 2) (fin s) (x a) x + (3 * (iter a (fin s) (x a) x s).length + 1)

theorem out_body (has : Nat.beq a s = false) (hsa : Nat.beq s a = false) (x : Nat -> List Bool) :
    Runs (dbl c a s) (nbo a s x) 1 x 10 (fo a s x) :=
  runs_seq (dbl c a s) _ _ 1 5 10 x _ _ (in_run c a s has x) (mv_run c a s hsa _)

theorem fo_other (has : Nat.beq a s = false) (hsa : Nat.beq s a = false) (x : Nat -> List Bool) (i : Nat)
    (hia : Nat.beq i a = false) (his : Nat.beq i s = false) : fo a s x i = x i := by
  show upd (upd _ a _) s [] i = x i
  rw [upd_other _ s i _ his, upd_other _ a i _ hia]
  exact (in_iter a s has hsa (x a) x rfl).2.2 i hia his

theorem fo_a (has : Nat.beq a s = false) (hsa : Nat.beq s a = false) (x : Nat -> List Bool) (m : Nat)
    (ha : x a = tr m) (hs : x s = []) : fo a s x a = tr (m + m) := by
  have ⟨A, S, _⟩ := in_iter a s has hsa (x a) x rfl
  show upd (upd _ a _) s [] a = _
  rw [upd_other _ s a _ has, upd_same, S, A, hs, ha, tr_len, Found.Owf125.app_nil', revApp_tr,
    Found.Owf125.app_nil']

theorem fo_s (x : Nat -> List Bool) : fo a s x s = [] := upd_same _ s []

def dN : Nat -> Nat -> Nat
  | 0, m => m
  | k + 1, m => dN k (m + m)

theorem dN_val : forall (k m : Nat), dN k m = pow2 k * m
  | 0, m => (Nat.one_mul m).symm
  | k + 1, m => by
    show dN k (m + m) = (pow2 k + pow2 k) * m
    rw [dN_val k (m + m)]
    lib_nat

theorem out_iter (has : Nat.beq a s = false) (hsa : Nat.beq s a = false) (hac : Nat.beq a c = false)
    (hsc : Nat.beq s c = false) : forall (l : List Bool) (x : Nat -> List Bool) (m : Nat),
    x a = tr m -> x s = [] ->
    iter c (fo a s) l x a = tr (dN l.length m) /\ iter c (fo a s) l x s = [] /\
      (forall i, Nat.beq i c = false -> Nat.beq i a = false -> Nat.beq i s = false -> iter c (fo a s) l x i = x i)
  | [], _, _, ha, hs => And.intro ha (And.intro hs (fun _ _ _ _ => rfl))
  | _ :: l, x, m, ha, hs => by
    have ha' : upd x c l a = tr m := (upd_other x c a l hac).trans ha
    have hs' : upd x c l s = [] := (upd_other x c s l hsc).trans hs
    have ⟨A, S, O⟩ := out_iter has hsa hac hsc l (fo a s (upd x c l)) (m + m)
      (fo_a a s has hsa _ m ha' hs') (fo_s a s _)
    refine And.intro A (And.intro S (fun i hic hia his => ?_))
    show iter c (fo a s) l (fo a s (upd x c l)) i = x i
    rw [O i hic hia his, fo_other a s has hsa _ i hia his, upd_other x c i l hic]

/-- The doubling program: from c = l, a = 1^m, s = [] it exits at 11 with a = 1^(2^|l| m). -/
theorem dbl_run (has : Nat.beq a s = false) (hsa : Nat.beq s a = false) (hac : Nat.beq a c = false)
    (hsc : Nat.beq s c = false) (hca : Nat.beq c a = false) (hcs : Nat.beq c s = false)
    (l : List Bool) (x : Nat -> List Bool) (m : Nat) (hc : x c = l) (ha : x a = tr m) (hs : x s = []) :
    Runs (dbl c a s) (steps c (nbo a s) (fo a s) l x) 0 x 11 (iter c (fo a s) l x) /\
      iter c (fo a s) l x a = tr (pow2 l.length * m) /\ iter c (fo a s) l x s = [] /\
      (forall i, Nat.beq i c = false -> Nat.beq i a = false -> Nat.beq i s = false -> iter c (fo a s) l x i = x i) := by
  have R := loop_run c (nbo a s) (fo a s) (dbl c a s) 0 9 11 rfl rfl (fun y => out_body c a s has hsa y)
    (fun y => fo_other a s has hsa y c hca hcs) l x hc
  have ⟨A, S, O⟩ := out_iter c a s has hsa hac hsc l x m ha hs
  rw [dN_val] at A
  exact And.intro R (And.intro A (And.intro S O))

end

end Found.Pnp274

#print axioms Found.Pnp274.in_body
#print axioms Found.Pnp274.tr_two
#print axioms Found.Pnp274.two_succ
#print axioms Found.Pnp274.in_iter
#print axioms Found.Pnp274.in_run
#print axioms Found.Pnp274.dbl_frag
#print axioms Found.Pnp274.mv_run
#print axioms Found.Pnp274.out_body
#print axioms Found.Pnp274.fo_other
#print axioms Found.Pnp274.fo_a
#print axioms Found.Pnp274.fo_s
#print axioms Found.Pnp274.dN_val
#print axioms Found.Pnp274.out_iter
#print axioms Found.Pnp274.dbl_run
