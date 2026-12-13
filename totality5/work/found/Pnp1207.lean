/-
  T330 piece 1207. found/Pnp1207 -- a checker for the clock registers (route (a)-2, PNP_MAP note 91
  progress 17, step (iv), clock C5: avB X i is true when the instruction i touches no register of X,
  avPB X q when no instruction of q does; avPB_sound turns a true check into AvoidP X q, so for a
  concrete program the hypothesis of Pnp1206 is one computation).

  avB, avPB; avB_sound, inth_cons, avPB_sound.
    * avB, avPB; avB_sound, avPB_sound.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1202

namespace Found.Pnp1207

open Found.Pnp774 (IIns inthI)
open Found.Pnp1202 (Avoid AvoidP)

def avB (X : Nat -> Bool) : IIns -> Bool
  | .base (.push r _) => !(X r)
  | .base (.pop r _ _ _) => !(X r)
  | .base (.jmp _) => true
  | .rdx _ i _ _ _ => !(X i)

def avPB (X : Nat -> Bool) : List IIns -> Bool
  | [] => true
  | i :: p => avB X i && avPB X p

theorem not_true (b : Bool) (h : (!b) = true) : b = false := by
  cases b with
  | false => rfl
  | true => exact Bool.noConfusion h

theorem avB_sound (X : Nat -> Bool) : forall i : IIns, avB X i = true -> Avoid X i
  | .base (.push r _), h => not_true (X r) h
  | .base (.pop r _ _ _), h => not_true (X r) h
  | .base (.jmp _), _ => True.intro
  | .rdx _ i _ _ _, h => not_true (X i) h

theorem and_l (a b : Bool) (h : (a && b) = true) : a = true := by
  cases a with
  | true => rfl
  | false => exact Bool.noConfusion h

theorem and_r (a b : Bool) (h : (a && b) = true) : b = true := by
  cases a with
  | true => exact h
  | false => exact Bool.noConfusion h

theorem avPB_sound (X : Nat -> Bool) : forall q : List IIns, avPB X q = true -> AvoidP X q
  | [], _, _, _, hn => nomatch hn
  | i :: _, _, 0, j, hn => by
    cases hn
    exact avB_sound X i (and_l _ _ (by assumption))
  | _ :: p, h, n + 1, j, hn => avPB_sound X p (and_r _ _ h) n j hn

end Found.Pnp1207

#print axioms Found.Pnp1207.not_true
#print axioms Found.Pnp1207.avB_sound
#print axioms Found.Pnp1207.and_l
#print axioms Found.Pnp1207.and_r
#print axioms Found.Pnp1207.avPB_sound
