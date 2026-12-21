/-
  T330 piece 2305. found/Pnp2305 -- a level automaton is a check of neighbouring events (cell 3, (S1')).

  lev l keeps, from a height-annotated operation list, the events of level l: a push at height l becomes W b, a pop
  of a bit at height l + 1 becomes R b. The level automaton Pnp2303.chkL l is the automaton chkE on this filtered
  list (chk_lev). And chkE is a check of neighbours (chkE_pairs): the first event is fine against the initial bit
  (okF), and every neighbouring pair (x, y) is fine (ok2: a read R b must follow the write W b). So once the events
  are sorted by (level, time), the whole stack check reads each event with its predecessor only.
    * Ev, lev, chkE, chk_lev, okF, ok2, pairs, chkE_pairs.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2303

namespace Found.Pnp2305

set_option autoImplicit false

open Found.Pnp2300 (beqO)
open Found.Pnp2303 (Op chkL)

inductive Ev where
  | W : Bool -> Ev
  | R : Bool -> Ev

def lev (l : Nat) : List (Op × Nat) -> List Ev
  | [] => []
  | (.psh b, h) :: t => match Nat.beq h l with
    | true => .W b :: lev l t
    | false => lev l t
  | (.pp (some b), h) :: t => match Nat.beq h (l + 1) with
    | true => .R b :: lev l t
    | false => lev l t
  | (.pp none, _) :: t => lev l t
  | (.sk, _) :: t => lev l t

def chkE : Option Bool -> List Ev -> Bool
  | _, [] => true
  | _, .W b :: t => chkE (some b) t
  | cur, .R b :: t => beqO cur (some b) && chkE none t

theorem chk_lev (l : Nat) : forall (L : List (Op × Nat)) (cur : Option Bool), chkL l cur L = chkE cur (lev l L)
  | [], _ => rfl
  | (.psh b, h) :: t, cur => by
    show (match Nat.beq h l with | true => chkL l (some b) t | false => chkL l cur t) =
      chkE cur (match Nat.beq h l with | true => .W b :: lev l t | false => lev l t)
    cases Nat.beq h l with
    | true => exact chk_lev l t (some b)
    | false => exact chk_lev l t cur
  | (.pp (some b), h) :: t, cur => by
    show (match Nat.beq h (l + 1) with | true => beqO cur (some b) && chkL l none t | false => chkL l cur t) =
      chkE cur (match Nat.beq h (l + 1) with | true => .R b :: lev l t | false => lev l t)
    cases Nat.beq h (l + 1) with
    | true =>
      show (beqO cur (some b) && chkL l none t) = (beqO cur (some b) && chkE none (lev l t))
      rw [chk_lev l t none]
    | false => exact chk_lev l t cur
  | (.pp none, _) :: t, cur => chk_lev l t cur
  | (.sk, _) :: t, cur => chk_lev l t cur

/-- The first event against the initial bit. -/
def okF : Option Bool -> Ev -> Bool
  | _, .W _ => true
  | cur, .R b => beqO cur (some b)

/-- A neighbouring pair. -/
def ok2 : Ev -> Ev -> Bool
  | _, .W _ => true
  | .W a, .R b => beqO (some a) (some b)
  | .R _, .R _ => false

/-- All neighbouring pairs of a list starting after x. -/
def pairs : Ev -> List Ev -> Bool
  | _, [] => true
  | x, y :: t => ok2 x y && pairs y t

theorem chkE_pairs : forall (cur : Option Bool) (e : Ev) (t : List Ev),
    chkE cur (e :: t) = (okF cur e && pairs e t)
  | _, .W b, [] => rfl
  | cur, .R b, [] => by
    show (beqO cur (some b) && true) = (beqO cur (some b) && true)
    rfl
  | _, .W a, y :: t => by
    show chkE (some a) (y :: t) = (true && (ok2 (.W a) y && pairs y t))
    rw [chkE_pairs (some a) y t]
    cases y with
    | W c => rfl
    | R c => rfl
  | cur, .R b, y :: t => by
    show (beqO cur (some b) && chkE none (y :: t)) = (beqO cur (some b) && (ok2 (.R b) y && pairs y t))
    rw [chkE_pairs none y t]
    cases y with
    | W c => rfl
    | R c => rfl

end Found.Pnp2305
#print axioms Found.Pnp2305.lev
#print axioms Found.Pnp2305.chkE
#print axioms Found.Pnp2305.chk_lev
#print axioms Found.Pnp2305.okF
#print axioms Found.Pnp2305.ok2
#print axioms Found.Pnp2305.pairs
#print axioms Found.Pnp2305.chkE_pairs
