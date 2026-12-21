/-
  T330 piece 2343. found/Pnp2343 -- moving a whole register and moving a unary number with a copy (cell 3, step
  (S0'): after a fetch the walked program code is moved back, and the fields of the fetched instruction are copied
  into work registers while the code is walked).

  MVALL A B: 0: pop A (empty -> 5, 0 -> 3, 1 -> 1)  1: push B true  2: jmp 0  3: push B false  4: jmp 0  (end 5).
  mvall_run: with A = a and B = b the run reaches o + 5 in 3 |a| + 1 steps with A empty, B = revApp a b.
  MVU2 C D E: 0: pop C (empty -> 6, 0 -> 4, 1 -> 1)  1: push D true  2: push E true  3: jmp 0  4: push D false
  5: push E false  (end 6). mvu2_run: with C = unC n ++ c it reaches o + 6 in 4 n + 3 steps with C = c,
  D = revApp (unC n) d and E = revApp (unC n) e.
    * mvallP, mvall_run, mvu2P, mvu2_run.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2342

namespace Found.Pnp2343

set_option autoImplicit false

open Found.Pnp20 (Ins upd upd_same upd_other revApp)
open Found.Pnp21 (Frag Runs runs_seq)
open Found.Pnp70 (run1_push run1_jmp run1_pop_cons run1_pop_nil nsym)
open Found.Pnp238 (unC)

def mvallP (A B : Nat) : List Ins := [.pop A 5 3 1, .push B true, .jmp 0, .push B false, .jmp 0]

theorem three_one (n : Nat) : 3 + (3 * n + 1) = 3 * (n + 1) + 1 := by
  rw [Nat.left_distrib, Nat.mul_one, Nat.add_comm 3 (3 * n + 1), Nat.add_right_comm]

theorem mvall_run (prog : List Ins) (o A B : Nat) (hf : Frag prog o (mvallP A B)) (hAB : Nat.beq A B = false) :
    forall (a b : List Bool) (x : Nat -> List Bool), x A = a -> x B = b ->
      Exists fun y => Runs prog (3 * a.length + 1) o x (o + 5) y /\ y A = [] /\ y B = revApp a b /\
        (forall i, Nat.beq i A = false -> Nat.beq i B = false -> y i = x i)
  | [], b, x, ha, hb =>
    Exists.intro x (And.intro (run1_pop_nil prog o A (o + 5) (o + 3) (o + 1) (hf 0 _ rfl) x ha)
      (And.intro ha (And.intro hb (fun _ _ _ => rfl))))
  | v :: a, b, x, ha, hb => by
    have s0 := run1_pop_cons prog o A (o + 5) (o + 3) (o + 1) (hf 0 _ rfl) x v a ha
    have hb1 : upd x A a B = b := by rw [upd_other x A B a (nsym A B hAB)]; exact hb
    have step : Runs prog 3 o x o (upd (upd x A a) B (v :: b)) := by
      cases v with
      | false =>
        have s1 := run1_push prog (o + 3) B false (hf 3 _ rfl) (upd x A a)
        rw [hb1] at s1
        exact runs_seq prog 2 1 o (o + 4) o x _ _ (runs_seq prog 1 1 o (o + 3) (o + 4) x _ _ s0 s1)
          (run1_jmp prog (o + 4) o (hf 4 _ rfl) _)
      | true =>
        have s1 := run1_push prog (o + 1) B true (hf 1 _ rfl) (upd x A a)
        rw [hb1] at s1
        exact runs_seq prog 2 1 o (o + 2) o x _ _ (runs_seq prog 1 1 o (o + 1) (o + 2) x _ _ s0 s1)
          (run1_jmp prog (o + 2) o (hf 2 _ rfl) _)
    have ha2 : upd (upd x A a) B (v :: b) A = a := by rw [upd_other _ B A _ hAB, upd_same]
    cases mvall_run prog o A B hf hAB a (v :: b) _ ha2 (upd_same _ B _) with
    | intro y hy =>
      have s := runs_seq prog 3 (3 * a.length + 1) o o (o + 5) x _ y step hy.1
      rw [three_one] at s
      refine Exists.intro y (And.intro s (And.intro hy.2.1 (And.intro hy.2.2.1 ?_)))
      intro i h1 h2
      rw [hy.2.2.2 i h1 h2, upd_other _ B i _ h2, upd_other x A i a h1]

def mvu2P (C D E : Nat) : List Ins := [.pop C 6 4 1, .push D true, .push E true, .jmp 0, .push D false, .push E false]

theorem four_three (n : Nat) : 4 + (4 * n + 3) = 4 * (n + 1) + 3 := by
  rw [Nat.left_distrib, Nat.mul_one, Nat.add_comm 4 (4 * n + 3), Nat.add_right_comm]

theorem mvu2_run (prog : List Ins) (o C D E : Nat) (hf : Frag prog o (mvu2P C D E)) (hCD : Nat.beq C D = false)
    (hCE : Nat.beq C E = false) (hDE : Nat.beq D E = false) :
    forall (n : Nat) (c d e : List Bool) (x : Nat -> List Bool), x C = unC n ++ c -> x D = d -> x E = e ->
      Exists fun y => Runs prog (4 * n + 3) o x (o + 6) y /\ y C = c /\ y D = revApp (unC n) d /\
        y E = revApp (unC n) e /\
        (forall i, Nat.beq i C = false -> Nat.beq i D = false -> Nat.beq i E = false -> y i = x i)
  | 0, c, d, e, x, hc, hd, he => by
    have s0 := run1_pop_cons prog o C (o + 6) (o + 4) (o + 1) (hf 0 _ rfl) x false c hc
    have hd1 : upd x C c D = d := by rw [upd_other x C D c (nsym C D hCD)]; exact hd
    have s1 := run1_push prog (o + 4) D false (hf 4 _ rfl) (upd x C c)
    rw [hd1] at s1
    have he2 : upd (upd x C c) D (false :: d) E = e := by
      rw [upd_other _ D E _ (nsym D E hDE), upd_other x C E c (nsym C E hCE)]; exact he
    have s2 := run1_push prog (o + 5) E false (hf 5 _ rfl) (upd (upd x C c) D (false :: d))
    rw [he2] at s2
    have s := runs_seq prog 2 1 o (o + 5) (o + 5 + 1) x _ _ (runs_seq prog 1 1 o (o + 4) (o + 4 + 1) x _ _ s0 s1) s2
    refine Exists.intro _ (And.intro s (And.intro ?_ (And.intro ?_ (And.intro (upd_same _ E _) ?_))))
    · rw [upd_other _ E C _ hCE, upd_other _ D C _ hCD, upd_same]
    · rw [upd_other _ E D _ hDE, upd_same]
      rfl
    · intro i h1 h2 h3
      rw [upd_other _ E i _ h3, upd_other _ D i _ h2, upd_other x C i c h1]
  | n + 1, c, d, e, x, hc, hd, he => by
    have s0 := run1_pop_cons prog o C (o + 6) (o + 4) (o + 1) (hf 0 _ rfl) x true (unC n ++ c) hc
    have hd1 : upd x C (unC n ++ c) D = d := by rw [upd_other x C D _ (nsym C D hCD)]; exact hd
    have s1 := run1_push prog (o + 1) D true (hf 1 _ rfl) (upd x C (unC n ++ c))
    rw [hd1] at s1
    have he2 : upd (upd x C (unC n ++ c)) D (true :: d) E = e := by
      rw [upd_other _ D E _ (nsym D E hDE), upd_other x C E _ (nsym C E hCE)]; exact he
    have s2 := run1_push prog (o + 2) E true (hf 2 _ rfl) (upd (upd x C (unC n ++ c)) D (true :: d))
    rw [he2] at s2
    have s3 := run1_jmp prog (o + 3) o (hf 3 _ rfl) (upd (upd (upd x C (unC n ++ c)) D (true :: d)) E (true :: e))
    have s := runs_seq prog 3 1 o (o + 3) o x _ _
      (runs_seq prog 2 1 o (o + 2) (o + 3) x _ _ (runs_seq prog 1 1 o (o + 1) (o + 2) x _ _ s0 s1) s2) s3
    have hc3 : upd (upd (upd x C (unC n ++ c)) D (true :: d)) E (true :: e) C = unC n ++ c := by
      rw [upd_other _ E C _ hCE, upd_other _ D C _ hCD, upd_same]
    have hd3 : upd (upd (upd x C (unC n ++ c)) D (true :: d)) E (true :: e) D = true :: d := by
      rw [upd_other _ E D _ hDE, upd_same]
    cases mvu2_run prog o C D E hf hCD hCE hDE n c (true :: d) (true :: e) _ hc3 hd3 (upd_same _ E _) with
    | intro y hy =>
      have s' := runs_seq prog 4 (4 * n + 3) o o (o + 6) x _ y s hy.1
      rw [four_three] at s'
      refine Exists.intro y (And.intro s' (And.intro hy.2.1 (And.intro hy.2.2.1 (And.intro hy.2.2.2.1 ?_))))
      intro i h1 h2 h3
      rw [hy.2.2.2.2 i h1 h2 h3, upd_other _ E i _ h3, upd_other _ D i _ h2, upd_other x C i _ h1]

end Found.Pnp2343
#print axioms Found.Pnp2343.mvallP
#print axioms Found.Pnp2343.three_one
#print axioms Found.Pnp2343.mvall_run
#print axioms Found.Pnp2343.mvu2P
#print axioms Found.Pnp2343.four_three
#print axioms Found.Pnp2343.mvu2_run
