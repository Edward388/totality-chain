/-
  T330 piece 806. found/Pnp806 -- circuit witnesses in the NP-level Williams frame (route (a)-3,
  step (a3-1): the frame of Pnp667 with witnesses described by circuits).

  ExT m F k x d is the truth table on m |x| inputs of the circuit described by d, read with the
  description evaluator of Pnp772 (bounds F, k depending on |x|). For a real description it is the
  table of that circuit (exT_enc). EasyCirc says every yes-instance of the diagonal language has a
  witness which is the table of a circuit with fewer than k |x| wires, at most F |x| nodes and a
  description of length at most B (the easy-witness half, A3-EW); then EasyWit holds for ExT
  (easy_of_circ), and with a fast check of ExT (A3-SAT) the hierarchy is contradicted (frame_circ).
    * ExT, EasyCirc; exT_enc, easy_of_circ, frame_circ.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp772

namespace Found.Pnp806

open Found.Pnp3 (PE pe)
open Found.Pnp679 (Circ rdW evalC)
open Found.Pnp191 (asg)
open Found.Pnp760 (tabC encD)
open Found.Pnp772 (cvp mxN cvp_encD)
open Found.Pnp667 (Wit EasyWit FastCheck frame)
open Found.Pnp268 (Ld)

def ExT (m F k : Nat -> Nat) (x d : List Bool) : List Bool :=
  (Found.Pnp8.allBits (m x.length)).map (fun y => cvp (asg y) (F x.length) (k x.length) d)

theorem map_congr' {β : Type} (f g : List Bool -> β) (h : forall p, f p = g p) :
    forall A : List (List Bool), A.map f = A.map g
  | [] => rfl
  | a :: A => by
    show f a :: A.map f = g a :: A.map g
    rw [h a, map_congr' f g h A]

theorem exT_enc (m F k : Nat -> Nat) (x : List Bool) (C : Circ) (o : Nat) (hk : C.length < k x.length)
    (hF : mxN C <= F x.length) : ExT m F k x (encD C o) = tabC (m x.length) C o :=
  map_congr' _ _ (fun y => cvp_encD (asg y) C o (F x.length) (k x.length) hk hF) _

def EasyCirc (A B : PE) (m F k : Nat -> Nat) : Prop :=
  forall x, Ld A B x = true -> Exists fun C : Circ => Exists fun o : Nat =>
    C.length < k x.length /\ mxN C <= F x.length /\ (encD C o).length <= pe B x.length /\
      Wit A B x (tabC (m x.length) C o)

theorem easy_of_circ (A B : PE) (m F k : Nat -> Nat) (h : EasyCirc A B m F k) : EasyWit A B (ExT m F k) :=
  fun x hx => match h x hx with
    | ⟨C, o, hk, hF, hl, hw⟩ => ⟨encD C o, hl, by rw [exT_enc m F k x C o hk hF]; exact hw⟩

/-- Circuit witnesses and a fast check of described tables contradict the hierarchy. -/
theorem frame_circ (A B : PE) (m F k : Nat -> Nat) (hE : EasyCirc A B m F k)
    (hF : FastCheck A B (ExT m F k)) : False :=
  frame A B (ExT m F k) (easy_of_circ A B m F k hE) hF

end Found.Pnp806

#print axioms Found.Pnp806.map_congr'
#print axioms Found.Pnp806.exT_enc
#print axioms Found.Pnp806.easy_of_circ
#print axioms Found.Pnp806.frame_circ
