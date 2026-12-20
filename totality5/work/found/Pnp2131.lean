/-
  T330 piece 2131. found/Pnp2131 -- the cone test in machine order (route (a)-2, concrete checker H10 step
  (v), part (E6) F5). The cone test coneB (Pnp2107) asks whether a list of numbers is increasing (incB, all
  pairs) and up-closed (upB, checked from the tail). A machine reading the numbers left to right checks
  consecutive pairs (incC) and the head condition before the tail (upM); inc_eq and up_eq show these are
  the same Bool values. memB_app and mem_prC turn membership in the predecessor list prP (Pnp1287) into a
  scan over the claims r < K (memPr), and mem_prP gives the two cases v = 0 and v = u + 1.

  incC, allLt_tr, inc_eq, upM, up_eq, coneM, cone_eq, memB_app, memPr, mem_prC, mem_prP.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2108

namespace Found.Pnp2131

set_option autoImplicit false

open Found.Pnp2098 (ltB ltB_t ltB_of)
open Found.Pnp2107 (memB anyB allLt upB incB coneB)
open Found.Pnp1287 (prP prC)
open Found.Pnp1286 (clm)
open Found.Pnp741 (dflt)

/-- Consecutive pairs increase. -/
def incC : List Nat -> Bool
  | [] => true
  | _ :: [] => true
  | x :: y :: l => ltB x y && incC (y :: l)

theorem allLt_tr (x y : Nat) (h : x < y) : forall l : List Nat, allLt y l = true -> allLt x l = true
  | [], _ => rfl
  | z :: l, hz => by
    have a : ltB y z = true := Found.Pnp2104.and_l hz
    have b : allLt y l = true := Found.Pnp2104.and_r hz
    show (ltB x z && allLt x l) = true
    rw [ltB_of (Nat.lt_trans h (ltB_t a)), allLt_tr x y h l b]
    rfl

theorem inc_true : forall l : List Nat, incC l = true -> incB l = true
  | [], _ => rfl
  | _ :: [], _ => rfl
  | x :: y :: l, h => by
    have a : ltB x y = true := Found.Pnp2104.and_l h
    have b : incB (y :: l) = true := inc_true (y :: l) (Found.Pnp2104.and_r h)
    have c : allLt y l = true := Found.Pnp2104.and_l b
    show (allLt x (y :: l) && incB (y :: l)) = true
    rw [b]
    show ((ltB x y && allLt x l) && true) = true
    rw [a, allLt_tr x y (ltB_t a) l c]
    rfl

theorem inc_true' : forall l : List Nat, incB l = true -> incC l = true
  | [], _ => rfl
  | _ :: [], _ => rfl
  | x :: y :: l, h => by
    have a : allLt x (y :: l) = true := Found.Pnp2104.and_l h
    have b : incB (y :: l) = true := Found.Pnp2104.and_r h
    show (ltB x y && incC (y :: l)) = true
    rw [Found.Pnp2104.and_l a, inc_true' (y :: l) b]
    rfl

theorem inc_eq (l : List Nat) : incB l = incC l := by
  cases c : incC l with
  | true => exact inc_true l c
  | false =>
    cases d : incB l with
    | false => rfl
    | true => rw [inc_true' l d] at c; exact c

/-- Up-closure checked head first. -/
def upM (pr : Nat -> List Nat) (J : Nat -> Bool) (j : Nat) : List Nat -> Bool
  | [] => true
  | x :: l => (Nat.beq x j || (!(J x) && anyB (fun v => !(J v) && memB x (pr v)) l)) && upM pr J j l

theorem and_sw (a b : Bool) : (a && b) = (b && a) := by
  cases a with
  | false => cases b with
    | false => rfl
    | true => rfl
  | true => cases b with
    | false => rfl
    | true => rfl

theorem up_eq (pr : Nat -> List Nat) (J : Nat -> Bool) (j : Nat) : forall l : List Nat, upB pr J j l = upM pr J j l
  | [] => rfl
  | x :: l => by
    show (upB pr J j l && _) = (_ && upM pr J j l)
    rw [up_eq pr J j l, and_sw]

def coneM (pr : Nat -> List Nat) (J : Nat -> Bool) (j : Nat) (l : List Nat) : Bool := upM pr J j l && incC l

theorem cone_eq (pr : Nat -> List Nat) (J : Nat -> Bool) (j : Nat) (l : List Nat) : coneB pr J j l = coneM pr J j l := by
  show (upB pr J j l && incB l) = (upM pr J j l && incC l)
  rw [up_eq, inc_eq]

theorem memB_app (x : Nat) : forall a b : List Nat, memB x (a ++ b) = (memB x a || memB x b)
  | [], _ => rfl
  | y :: a, b => by
    show (Nat.beq y x || memB x (a ++ b)) = ((Nat.beq y x || memB x a) || memB x b)
    rw [memB_app x a b, Bool.or_assoc]

/-- Membership in the claims of the first r registers. -/
def memPr (C : Nat -> Nat -> Prod Bool Nat) (u x : Nat) : Nat -> Bool
  | 0 => false
  | r + 1 => memPr C u x r || (Nat.beq (dflt (clm (C r 0).1 (C r 0).2) u) x || Nat.beq (dflt (clm (C r 1).1 (C r 1).2) u) x)

theorem mem_prC (C : Nat -> Nat -> Prod Bool Nat) (u x : Nat) : forall r, memB x (prC C u r) = memPr C u x r
  | 0 => rfl
  | r + 1 => by
    show memB x (prC C u r ++ [dflt (clm (C r 0).1 (C r 0).2) u, dflt (clm (C r 1).1 (C r 1).2) u]) = _
    rw [memB_app, mem_prC C u x r]
    show (memPr C u x r || (Nat.beq (dflt (clm (C r 0).1 (C r 0).2) u) x || (Nat.beq (dflt (clm (C r 1).1 (C r 1).2) u) x || false))) = _
    rw [Bool.or_false]
    rfl

theorem mem_prP0 (K : Nat) (C : Nat -> Nat -> Nat -> Prod Bool Nat) (x : Nat) : memB x (prP K C 0) = false := rfl

theorem mem_prP (K : Nat) (C : Nat -> Nat -> Nat -> Prod Bool Nat) (x u : Nat) :
    memB x (prP K C (u + 1)) = (Nat.beq u x || memPr (C (u + 1)) u x K) := by
  show (Nat.beq u x || memB x (prC (C (u + 1)) u K)) = _
  rw [mem_prC]

end Found.Pnp2131

#print axioms Found.Pnp2131.allLt_tr
#print axioms Found.Pnp2131.inc_true
#print axioms Found.Pnp2131.inc_true'
#print axioms Found.Pnp2131.inc_eq
#print axioms Found.Pnp2131.and_sw
#print axioms Found.Pnp2131.up_eq
#print axioms Found.Pnp2131.cone_eq
#print axioms Found.Pnp2131.memB_app
#print axioms Found.Pnp2131.mem_prC
#print axioms Found.Pnp2131.mem_prP0
#print axioms Found.Pnp2131.mem_prP
