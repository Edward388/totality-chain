/-
  T330 piece 914. found/Pnp914 -- the register-machine hierarchy collapses, and fixed-polynomial
  circuits for P_RM would separate (route (a)-3: Kannan's argument turned around: if NP_RM is
  inside P_RM then every level SigK k is inside P_RM; a language of a fixed level that has no
  circuits of a given size (Kannan, Pnp775/Pnp777/Pnp780) then lies in P_RM; so if all of P_RM had
  such circuits, NP_RM is not inside P_RM).

  SigK 0 is P_RM; SigK (k + 1) L says L x iff some y of length at most pe b |x| makes the negation of
  a SigK k predicate V true on enc x y. If NP_RM is inside P_RM, every SigK k language is in P_RM
  (sigK_collapse). For any size predicate Small: if some SigK k language is not Small and every
  P_RM language is Small, NP_RM is not inside P_RM (kan_frame).
    * SigK; sigK_collapse, kan_frame.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp761

namespace Found.Pnp914

open Found.Pnp3 (PE pe)
open Found.Pnp4 (enc)
open Found.Owf4 (InPrm InNPrm)
open Found.Pnp761 (p_compl)

def SigK : Nat -> (List Bool -> Bool) -> Prop
  | 0, L => InPrm L
  | k + 1, L => Exists fun V : List Bool -> Bool => Exists fun b : PE => SigK k V /\
      forall x, L x = true <-> Exists fun y : List Bool => y.length <= pe b x.length /\ (!(V (enc x y))) = true

theorem sigK_collapse (h : forall L, InNPrm L -> InPrm L) : forall (k : Nat) (L : List Bool -> Bool), SigK k L -> InPrm L
  | 0, _, hs => hs
  | k + 1, L, hs => by
    obtain ⟨V, b, hV, hL⟩ := hs
    exact h L ⟨fun w => !(V w), b, p_compl V (sigK_collapse h k V hV), hL⟩

theorem kan_frame (Small : (List Bool -> Bool) -> Prop) (k : Nat)
    (hk : Exists fun L => SigK k L /\ (Small L -> False)) (hP : forall L, InPrm L -> Small L) :
    (forall L, InNPrm L -> InPrm L) -> False :=
  fun h => match hk with
    | ⟨L, hs, hn⟩ => hn (hP L (sigK_collapse h k L hs))

end Found.Pnp914

#print axioms Found.Pnp914.sigK_collapse
#print axioms Found.Pnp914.kan_frame
