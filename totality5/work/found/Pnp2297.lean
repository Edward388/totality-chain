/-
  T330 piece 2297. found/Pnp2297 -- the Williams frame at quasi-polynomial certificate length (M5 route (b), step 3:
  the frame of cell 3 for InNQPw).

  The frame of Pnp667, Pnp824 and Pnp827 with the hierarchy of Pnp2296 in place of Pnp268. WitQ x w: w is a
  certificate of the diagonal language Ldq A c a at x. EasyWitQ: every yes-instance has a witness Ex x d with a
  description d of length at most qpC c a |x|. FastCheckQ: a register program within time A decides, for every
  description, whether it describes a witness. Together they contradict nqp_hierarchy (frameQ). With descriptions
  that encode ACC0 formulas and witnesses their truth tables on m |x| variables (Pnp824.ExA, tabA), easy ACC0
  witnesses (EasyAccQ) and a fast check of ACC0 tables give the same contradiction (frame_accQ), and hence
  (ew_accQ): if every InNQPw language in ACC0 yields easy ACC0 witnesses of the diagonal language for some admissible
  parameters, and the tables have a fast check for all admissible parameters, then InNQPw is not inside ACC0.
    * WitQ, EasyWitQ, FastCheckQ, witq_ld, frameQ, EasyAccQ, easyq_of_acc, frame_accQ, ew_accQ.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2296
import found.Pnp827

namespace Found.Pnp2297

set_option autoImplicit false

open Found.Pnp3 (PE pe)
open Found.Pnp20 (Ins)
open Found.Pnp4 (enc)
open Found.Owf4 (DecRM outBit)
open Found.Pnp76 (upTo_of)
open Found.Pnp815 (AF)
open Found.Pnp821 (encA mz)
open Found.Pnp824 (ExA tabA exA_enc)
open Found.Pnp827 (InAcc)
open Found.Pnp2292 (qpC)
open Found.Pnp2294 (vFq)
open Found.Pnp2296 (InNQPw Ldq nqp_hierarchy)

section
variable (A : PE) (c a : Nat)

/-- w is a certificate of the diagonal language Ldq at x. -/
def WitQ (x w : List Bool) : Prop :=
  w.length <= qpC c a (x.length + 1) /\ outBit (vFq A c a (enc x w)) = true

def EasyWitQ (Ex : List Bool -> List Bool -> List Bool) : Prop :=
  forall x, Ldq A c a x = true -> Exists fun d : List Bool => d.length <= qpC c a x.length /\ WitQ A c a x (Ex x d)

def FastCheckQ (Ex : List Bool -> List Bool -> List Bool) : Prop :=
  Exists fun V : List Ins => Exists fun e : PE => Exists fun V' : List Bool -> Bool =>
    (forall n, pe e n <= pe A n) /\ DecRM V e V' /\
    forall x d, V' (enc x d) = true <-> WitQ A c a x (Ex x d)

theorem witq_ld (x w : List Bool) (h : WitQ A c a x w) : Ldq A c a x = true :=
  upTo_of (fun w => outBit (vFq A c a (enc x w))) w h.2 (qpC c a (x.length + 1)) h.1

theorem frameQ (Ex : List Bool -> List Bool -> List Bool) (hE : EasyWitQ A c a Ex) (hF : FastCheckQ A c a Ex) :
    False :=
  match hF with
  | Exists.intro V (Exists.intro e (Exists.intro V' hV)) =>
    (nqp_hierarchy A c a).2 V e V' hV.1 hV.2.1 (fun x => Iff.intro
      (fun h => match hE x h with
        | Exists.intro d hd => Exists.intro d (And.intro hd.1 ((hV.2.2 x d).2 hd.2)))
      (fun h => match h with
        | Exists.intro d hd => witq_ld A c a x (Ex x d) ((hV.2.2 x d).1 hd.2)))

/-- Easy ACC0 witnesses: every yes-instance has a witness that is the truth table of an ACC0 formula with a short
code. -/
def EasyAccQ (m F : Nat -> Nat) : Prop :=
  forall x, Ldq A c a x = true -> Exists fun f : AF =>
    mz f < F x.length /\ (encA f []).length <= qpC c a x.length /\ WitQ A c a x (tabA (m x.length) f)

theorem easyq_of_acc (m F : Nat -> Nat) (h : EasyAccQ A c a m F) : EasyWitQ A c a (ExA m F) :=
  fun x hx => match h x hx with
    | ⟨f, hF, hl, hw⟩ => ⟨encA f [], hl, by rw [exA_enc m F x f hF]; exact hw⟩

theorem frame_accQ (m F : Nat -> Nat) (hE : EasyAccQ A c a m F) (hF : FastCheckQ A c a (ExA m F)) : False :=
  frameQ A c a (ExA m F) (easyq_of_acc A c a m F hE) hF

/-- The ACC0 frame at quasi-polynomial certificate length. -/
theorem ew_accQ (Ok : (Nat -> Nat) -> (Nat -> Nat) -> Prop)
    (EW : (forall L, InNQPw L -> InAcc L) -> Exists fun m => Exists fun F => Ok m F /\ EasyAccQ A c a m F)
    (SAT : forall m F, Ok m F -> FastCheckQ A c a (ExA m F)) :
    Not (forall L, InNQPw L -> InAcc L) :=
  fun hall => match EW hall with
    | ⟨m, F, hok, he⟩ => frame_accQ A c a m F he (SAT m F hok)

end

end Found.Pnp2297
#print axioms Found.Pnp2297.WitQ
#print axioms Found.Pnp2297.EasyWitQ
#print axioms Found.Pnp2297.FastCheckQ
#print axioms Found.Pnp2297.witq_ld
#print axioms Found.Pnp2297.frameQ
#print axioms Found.Pnp2297.EasyAccQ
#print axioms Found.Pnp2297.easyq_of_acc
#print axioms Found.Pnp2297.frame_accQ
#print axioms Found.Pnp2297.ew_accQ
