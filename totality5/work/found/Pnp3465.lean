/-
  T330 piece 3465. found/Pnp3465 -- H67 route (i), near-linear decider, step (c4g-14c-8f-2b): halving a register.
  HALF A B: 0: pop A (empty -> 4, else -> 1)  1: pop A (empty -> 4, else -> 2)  2: push B true  3: jmp 0  (end 4).
  half_run: with A = a and B = b the run reaches o + 4 in hsL a <= 2 |a| + 2 steps (hsL_le) with A empty,
  B = true^(hv |a|) ++ b (hv the structural half of Pnp2290) and every other register kept. Repeating it gives the
  structural log of the table length (Pnp3463 lg_tab) in linear time per round.
    * halfP, hsL, hsL_le, rep_mid, half_run (bsel_same from Pnp2349).
  CIC dependence: none.
-/
import found.Pnp3463
import found.Pnp2349
import lib.Semi
namespace Found.Pnp3465
set_option autoImplicit false
open Found.Pnp20 (Ins upd upd_same upd_other)
open Found.Pnp21 (Frag Runs runs_seq)
open Found.Pnp70 (run1_push run1_jmp run1_pop_cons run1_pop_nil nsym)
open Found.Pnp2290 (hv)

def halfP (A B : Nat) : List Ins := [.pop A 4 1 1, .pop A 4 2 2, .push B true, .jmp 0]

/-- the step count of HALF on a. -/
def hsL : List Bool -> Nat
  | [] => 1
  | [_] => 2
  | _ :: _ :: a => 4 + hsL a

theorem hsL_le : forall a : List Bool, hsL a <= 2 * a.length + 2
  | [] => Nat.le_succ 1
  | [_] => Nat.le_add_left 2 2
  | _ :: _ :: a => by
    show 4 + hsL a <= 2 * (a.length + 1 + 1) + 2
    have e : 4 + (2 * a.length + 2) = 2 * (a.length + 1 + 1) + 2 := by lib_nat
    rw [← e]
    exact Nat.add_le_add_left (hsL_le a) 4

theorem rep_mid (b : List Bool) : forall k : Nat,
    List.replicate k true ++ (true :: b) = List.replicate (k + 1) true ++ b
  | 0 => rfl
  | k + 1 => congrArg (List.cons true) (rep_mid b k)

/-- **HALF: A is emptied and half of its length (rounded down) is pushed onto B as ones.** -/
theorem half_run (prog : List Ins) (o A B : Nat) (hf : Frag prog o (halfP A B)) (hAB : Nat.beq A B = false) :
    forall (a b : List Bool) (x : Nat -> List Bool), x A = a -> x B = b ->
      Exists fun y => Runs prog (hsL a) o x (o + 4) y /\ y A = [] /\
        y B = List.replicate (hv a.length) true ++ b /\
        (forall i, Nat.beq i A = false -> Nat.beq i B = false -> y i = x i)
  | [], b, x, ha, hb =>
    Exists.intro x (And.intro (run1_pop_nil prog o A (o + 4) (o + 1) (o + 1) (hf 0 _ rfl) x ha)
      (And.intro ha (And.intro hb (fun _ _ _ => rfl))))
  | [v], b, x, ha, hb => by
    have s0 := run1_pop_cons prog o A (o + 4) (o + 1) (o + 1) (hf 0 _ rfl) x v [] ha
    rw [Found.Pnp2349.bsel_same] at s0
    have s1 := run1_pop_nil prog (o + 1) A (o + 4) (o + 2) (o + 2) (hf 1 _ rfl) (upd x A []) (upd_same x A [])
    refine Exists.intro (upd x A []) (And.intro (runs_seq prog 1 1 o (o + 1) (o + 4) x _ _ s0 s1)
      (And.intro (upd_same x A []) (And.intro ?_ ?_)))
    · show upd x A [] B = b
      rw [upd_other x A B [] (nsym A B hAB)]
      exact hb
    · intro i h1 _
      exact upd_other x A i [] h1
  | v :: w :: a, b, x, ha, hb => by
    have s0 := run1_pop_cons prog o A (o + 4) (o + 1) (o + 1) (hf 0 _ rfl) x v (w :: a) ha
    rw [Found.Pnp2349.bsel_same] at s0
    have s1 := run1_pop_cons prog (o + 1) A (o + 4) (o + 2) (o + 2) (hf 1 _ rfl) (upd x A (w :: a)) w a
      (upd_same x A (w :: a))
    rw [Found.Pnp2349.bsel_same] at s1
    have hb2 : upd (upd x A (w :: a)) A a B = b := by
      rw [upd_other _ A B a (nsym A B hAB), upd_other x A B (w :: a) (nsym A B hAB)]
      exact hb
    have s2 := run1_push prog (o + 2) B true (hf 2 _ rfl) (upd (upd x A (w :: a)) A a)
    rw [hb2] at s2
    have s3 := run1_jmp prog (o + 2 + 1) o (hf 3 _ rfl) (upd (upd (upd x A (w :: a)) A a) B (true :: b))
    have step : Runs prog 4 o x o (upd (upd (upd x A (w :: a)) A a) B (true :: b)) :=
      runs_seq prog 3 1 o (o + 2 + 1) o x _ _
        (runs_seq prog 2 1 o (o + 2) (o + 2 + 1) x _ _ (runs_seq prog 1 1 o (o + 1) (o + 2) x _ _ s0 s1) s2) s3
    have ha3 : upd (upd (upd x A (w :: a)) A a) B (true :: b) A = a := by
      rw [upd_other _ B A _ hAB, upd_same]
    cases half_run prog o A B hf hAB a (true :: b) _ ha3 (upd_same _ B _) with
    | intro y hy =>
      refine Exists.intro y (And.intro (runs_seq prog 4 (hsL a) o o (o + 4) x _ y step hy.1)
        (And.intro hy.2.1 (And.intro ?_ ?_)))
      · rw [hy.2.2.1, rep_mid]
        rfl
      · intro i h1 h2
        rw [hy.2.2.2 i h1 h2, upd_other _ B i _ h2, upd_other _ A i a h1, upd_other x A i (w :: a) h1]

end Found.Pnp3465

#print axioms Found.Pnp3465.hsL_le
#print axioms Found.Pnp3465.rep_mid
#print axioms Found.Pnp3465.half_run
