/-
  T330 piece 824. found/Pnp824 -- ACC0 witnesses in the NP-level Williams frame (route (a)-3: the
  frame of Pnp667 with witnesses described by ACC0 formulas, the target class of PNP_MAP 47).

  evD F y d evaluates on input y the ACC0 formula decoded from d with fuel F (false if d does not
  decode). ExA m F x d is its table on m |x| inputs. For a real description with enough fuel it is
  the table of the formula (exA_enc). EasyAcc: every yes-instance of the diagonal language has a
  witness that is the table of an ACC0 formula with nesting below F |x| and a description of
  length at most B; then EasyWit holds for ExA (easy_of_acc) and, with a fast check of ExA, the
  hierarchy is contradicted (frame_acc).
    * evD, ExA, tabA, EasyAcc; evD_enc, exA_enc, easy_of_acc, frame_acc.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp821
import found.Pnp806

namespace Found.Pnp824

open Found.Pnp3 (PE pe)
open Found.Pnp191 (asg)
open Found.Pnp815 (AF evA)
open Found.Pnp821 (encA decA mz dec_enc)
open Found.Pnp667 (Wit EasyWit FastCheck frame)
open Found.Pnp268 (Ld)
open Found.Pnp806 (map_congr')

def evD (F : Nat) (y d : List Bool) : Bool :=
  match decA F d with
  | none => false
  | some (f, _) => evA (asg y) f

def ExA (m F : Nat -> Nat) (x d : List Bool) : List Bool :=
  (Found.Pnp8.allBits (m x.length)).map (fun y => evD (F x.length) y d)

def tabA (m : Nat) (f : AF) : List Bool := (Found.Pnp8.allBits m).map (fun y => evA (asg y) f)

theorem evD_enc (F : Nat) (y : List Bool) (f : AF) (hF : mz f < F) : evD F y (encA f []) = evA (asg y) f := by
  unfold evD
  rw [dec_enc f F [] hF]

theorem exA_enc (m F : Nat -> Nat) (x : List Bool) (f : AF) (hF : mz f < F x.length) :
    ExA m F x (encA f []) = tabA (m x.length) f :=
  map_congr' _ _ (fun y => evD_enc (F x.length) y f hF) _

def EasyAcc (A B : PE) (m F : Nat -> Nat) : Prop :=
  forall x, Ld A B x = true -> Exists fun f : AF =>
    mz f < F x.length /\ (encA f []).length <= pe B x.length /\ Wit A B x (tabA (m x.length) f)

theorem easy_of_acc (A B : PE) (m F : Nat -> Nat) (h : EasyAcc A B m F) : EasyWit A B (ExA m F) :=
  fun x hx => match h x hx with
    | ⟨f, hF, hl, hw⟩ => ⟨encA f [], hl, by rw [exA_enc m F x f hF]; exact hw⟩

theorem frame_acc (A B : PE) (m F : Nat -> Nat) (hE : EasyAcc A B m F) (hF : FastCheck A B (ExA m F)) : False :=
  frame A B (ExA m F) (easy_of_acc A B m F hE) hF

end Found.Pnp824

#print axioms Found.Pnp824.evD_enc
#print axioms Found.Pnp824.exA_enc
#print axioms Found.Pnp824.easy_of_acc
#print axioms Found.Pnp824.frame_acc
