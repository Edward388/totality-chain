/-
  T330 piece 667. found/Pnp667 -- the conditional Williams frame at the level of NP (route (a),
  PNP_MAP 2026-12-11 37: the algorithmic method on the concrete register machine).

  Williams' method has three parts: a hierarchy, an easy-witness lemma (yes-instances have
  witnesses with short descriptions in a class C) and a fast check of a described witness (a
  satisfiability algorithm for C beating search). Here the hierarchy is Pnp268.ntime_hierarchy,
  which fixes both the time A and the certificate bound B, so the frame lives in NP and not in
  NEXP. Wit A B x w says w is a certificate of the diagonal language Ld A B at x. If every
  yes-instance has a witness Ex d with a description d of length at most B (EasyWit), and a
  register program within time A decides, for every description d, whether Ex d is a witness
  (FastCheck), the hierarchy is contradicted (frame). So for every A and B one of the two fails
  (frame_or): proving both for a class C at some A, B is impossible, and a lower bound comes from
  proving one of them while the other is assumed of a hypothetical small class.
    * Wit, EasyWit, FastCheck; wit_ld, ld_wit, frame, frame_or.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp268

namespace Found.Pnp667

open Found.Pnp3 (PE pe)
open Found.Pnp20 (Ins)
open Found.Pnp4 (enc)
open Found.Owf4 (DecRM outBit)
open Found.Pnp76 (upTo_true upTo_of)
open Found.Pnp267 (vF)
open Found.Pnp268 (bD Ld ntime_hierarchy)

/-- w is a certificate of the diagonal language at x. -/
def Wit (A B : PE) (x w : List Bool) : Prop :=
  w.length <= pe (bD B) x.length /\ outBit (vF A B (enc x w)) = true

/-- Easy witnesses: every yes-instance has a witness Ex d with a description d of length at most B. -/
def EasyWit (A B : PE) (Ex : List Bool -> List Bool -> List Bool) : Prop :=
  forall x, Ld A B x = true -> Exists fun d : List Bool => d.length <= pe B x.length /\ Wit A B x (Ex x d)

/-- A fast check: a register program within time A decides, for every description, whether it
    describes a witness. -/
def FastCheck (A B : PE) (Ex : List Bool -> List Bool -> List Bool) : Prop :=
  Exists fun V : List Ins => Exists fun e : PE => Exists fun V' : List Bool -> Bool =>
    (forall n, pe e n <= pe A n) /\ DecRM V e V' /\
    forall x d, V' (enc x d) = true <-> Wit A B x (Ex x d)

theorem wit_ld (A B : PE) (x w : List Bool) (h : Wit A B x w) : Ld A B x = true :=
  upTo_of (fun w => outBit (vF A B (enc x w))) w h.2 (pe (bD B) x.length) h.1

theorem ld_wit (A B : PE) (x : List Bool) (h : Ld A B x = true) : Exists fun w => Wit A B x w :=
  match upTo_true (fun w => outBit (vF A B (enc x w))) (pe (bD B) x.length) h with
  | Exists.intro w hw => Exists.intro w (And.intro hw.1 hw.2)

/-- Easy witnesses and a fast check together contradict the hierarchy. -/
theorem frame (A B : PE) (Ex : List Bool -> List Bool -> List Bool) (hE : EasyWit A B Ex)
    (hF : FastCheck A B Ex) : False :=
  match hF with
  | Exists.intro V (Exists.intro e (Exists.intro V' hV)) =>
    (ntime_hierarchy A B).2 V e V' hV.1 hV.2.1 (fun x => Iff.intro
      (fun h => match hE x h with
        | Exists.intro d hd => Exists.intro d (And.intro hd.1 ((hV.2.2 x d).2 hd.2)))
      (fun h => match h with
        | Exists.intro d hd => wit_ld A B x (Ex x d) ((hV.2.2 x d).1 hd.2)))

/-- For every time A, certificate bound B and description scheme, one of the two fails. -/
theorem frame_or (A B : PE) (Ex : List Bool -> List Bool -> List Bool) :
    Not (EasyWit A B Ex /\ FastCheck A B Ex) :=
  fun h => frame A B Ex h.1 h.2

end Found.Pnp667

#print axioms Found.Pnp667.wit_ld
#print axioms Found.Pnp667.ld_wit
#print axioms Found.Pnp667.frame
#print axioms Found.Pnp667.frame_or
