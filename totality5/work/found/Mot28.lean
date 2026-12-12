/-
  T333 piece Mot28. found/Mot28 -- lengths for any ideal predicate, the ideal up to trailing zero
  exponents, and the simple intersection multiplicity (definition ladder toward intersection
  numbers, the standard conjectures and motives).

  Mot27 measured quotients by the ideal of gs with polynomials compared by PEq; there [0] and []
  are different monomials, so a constant written with a trailing zero would count again. Here the
  argument is run for any predicate Ip closed under zero, sums, polynomial multiples and PEq
  (IdealP): bases (BasisP), length (LenP) and its uniqueness (lenP_unique). The ideal of gs up to
  trailing zeros (InIdN: equal up to PEqN to an element of the ideal) is such a predicate
  (idealN). The simple intersection multiplicity of Z and W at the origin is the length of the
  quotient by I_Z + I_W, i.e. by the generators of both (IMult), and it is unique (imult_unique);
  by Mot17-Mot22 a point pt is moved to the origin first.
    * IdealP, BasisP, LenP, InIdN, IMult;
    * inIdP_lcL, pairP_zip, pairP_supp, allP_span, basisP_le, lenP_unique, idealN, imult_unique.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Mot27

namespace Found.Mot28

open DetChain (CRing)
open Found.Mot1 (Fld Mon Pol PEq addP mulP coeff coeff_add)
open Found.Mot2 (InId)
open Found.Mot10 (negP)
open Found.Mot15 (inId_add inId_mul)
open Found.Mot16 (inId_zero)
open Found.Mot19 (PEqN peqN_refl peqN_trans peqN_of_peq peqN_mul peqN_add)
open Found.Mot23 (allFit)
open Found.Mot26 (lc SuppL nz dep)
open Found.Mot27 (AllL PairL pair_len blt_antisymm cst lcF lcL SJ_ext SJ_zero coeff_lcL_map coeff_lcL_split zipD
  trunc lcF_trunc trunc_supp collect)

section
variable {R : Type} (F : Fld R)

/-- A predicate on polynomials closed like an ideal. -/
structure IdealP where
  P : Pol R -> Prop
  z : P []
  ad : forall f g, P f -> P g -> P (addP f g)
  ml : forall h f, P f -> P (mulP F.toCRing h f)
  pq : forall f g, PEq F.toCRing f g -> P g -> P f

theorem inIdP_lcL (I : IdealP F) : forall (ds : List R) (ps : List (Pol R)), AllL I.P ps -> I.P (lcL F ds ps)
  | [], [], _ => I.z
  | [], _ :: _, _ => I.z
  | _ :: _, [], _ => I.z
  | d :: ds, p :: ps, h => I.ad _ _ (I.ml (cst d) p h.1) (inIdP_lcL I ds ps h.2)

theorem pairP_zip (I : IdealP F) (B : List (Pol R)) (n : Nat) : forall (C : List (Pol R)) (as : List (Nat -> R)),
    PairL (fun c a => I.P (addP c (negP F.toCRing (lcF F a B))) /\ (forall j, Nat.ble n j = true -> a j = F.zero)) C as ->
    AllL I.P (zipD F B C as)
  | [], [], _ => True.intro
  | [], _ :: _, h => False.elim h
  | _ :: _, [], h => False.elim h
  | _ :: C, _ :: as, h => And.intro h.1.1 (pairP_zip I B n C as h.2)

theorem pairP_supp (I : IdealP F) (B : List (Pol R)) (n : Nat) : forall (C : List (Pol R)) (as : List (Nat -> R)),
    PairL (fun c a => I.P (addP c (negP F.toCRing (lcF F a B))) /\ (forall j, Nat.ble n j = true -> a j = F.zero)) C as ->
    SuppL F n as
  | [], [], _ => True.intro
  | [], _ :: _, h => False.elim h
  | _ :: _, [], h => False.elim h
  | _ :: C, _ :: as, h => And.intro h.1.2 (pairP_supp I B n C as h.2)

/-- B is a basis of the quotient by I, for polynomials with at most N variables. -/
def BasisP (I : IdealP F) (N : Nat) (B : List (Pol R)) : Prop :=
  AllL (fun b => allFit N b = true) B /\
  (forall p : Pol R, allFit N p = true -> Exists fun a => I.P (addP p (negP F.toCRing (lcF F a B)))) /\
  (forall cs : List R, cs.length = B.length -> I.P (lcL F cs B) -> nz F cs -> False)

def LenP (I : IdealP F) (N n : Nat) : Prop := Exists fun B => BasisP F I N B /\ B.length = n

theorem allP_span (I : IdealP F) (B : List (Pol R)) (N : Nat)
    (hs : forall p : Pol R, allFit N p = true -> Exists fun a => I.P (addP p (negP F.toCRing (lcF F a B)))) :
    forall C : List (Pol R), AllL (fun b => allFit N b = true) C ->
    AllL (fun c => Exists fun a => I.P (addP c (negP F.toCRing (lcF F a B))) /\
      (forall j, Nat.ble B.length j = true -> a j = F.zero)) C
  | [], _ => True.intro
  | c :: C, h => by
    have ⟨a, ha⟩ := hs c h.1
    refine And.intro (Exists.intro (trunc F B.length a) (And.intro ?_ (trunc_supp F B.length a))) (allP_span I B N hs C h.2)
    rw [lcF_trunc]
    exact ha

theorem basisP_le (I : IdealP F) (N : Nat) (B C : List (Pol R)) (hB : BasisP F I N B) (hC : BasisP F I N C) :
    Nat.blt B.length C.length = false := by
  cases hl : Nat.blt B.length C.length with
  | false => rfl
  | true =>
    have ⟨as, hp⟩ := collect _ C (allP_span F I B N hB.2.1 C hC.1)
    have hlen := pair_len _ C as hp
    have hl' : Nat.blt B.length as.length = true := by
      rw [<- hlen]
      exact hl
    have ⟨d, hdl, hnz, hz⟩ := dep F B.length as (pairP_supp F I B B.length C as hp) hl'
    have hI : I.P (lcL F d C) := by
      refine I.pq _ (lcL F d (zipD F B C as)) (fun e => ?_) (inIdP_lcL F I d _ (pairP_zip F I B B.length C as hp))
      rw [coeff_lcL_split F e B d C as (hdl.trans hlen.symm) hlen, coeff_lcL_map,
        SJ_ext F e B _ (fun _ => F.zero) hz, SJ_zero, DetChain.add_zero' F.toCRing]
    exact False.elim (hC.2.2 d (hdl.trans hlen.symm) hI hnz)

theorem lenP_unique (I : IdealP F) (N n m : Nat) (hn : LenP F I N n) (hm : LenP F I N m) : n = m := by
  have ⟨B, hB, eB⟩ := hn
  have ⟨C, hC, eC⟩ := hm
  rw [<- eB, <- eC]
  exact blt_antisymm _ _ (basisP_le F I N B C hB hC) (basisP_le F I N C B hC hB)

/-- Membership in the ideal of gs up to trailing zero exponents. -/
def InIdN (gs : List (Pol R)) (f : Pol R) : Prop := Exists fun g => InId F.toCRing gs g /\ PEqN F.toCRing f g

def idealN (gs : List (Pol R)) : IdealP F where
  P := InIdN F gs
  z := Exists.intro [] (And.intro (inId_zero F.toCRing gs) (peqN_refl F.toCRing []))
  ad := fun f g hf hg => by
    have ⟨f', hf1, hf2⟩ := hf
    have ⟨g', hg1, hg2⟩ := hg
    exact Exists.intro (addP f' g') (And.intro (inId_add F.toCRing gs f' g' hf1 hg1) (peqN_add F.toCRing _ _ _ _ hf2 hg2))
  ml := fun h f hf => by
    have ⟨f', hf1, hf2⟩ := hf
    exact Exists.intro (mulP F.toCRing h f')
      (And.intro (inId_mul F.toCRing gs h f' hf1) (peqN_mul F.toCRing _ _ _ _ (peqN_refl F.toCRing h) hf2))
  pq := fun f g e hg => by
    have ⟨g', hg1, hg2⟩ := hg
    exact Exists.intro g' (And.intro hg1 (peqN_trans F.toCRing _ _ _ (peqN_of_peq F.toCRing f g e) hg2))

/-- The simple intersection multiplicity at the origin of Z (generators gz) and W (generators gw),
    polynomials in at most N variables: the length of the quotient by I_Z + I_W. -/
def IMult (gz gw : List (Pol R)) (N n : Nat) : Prop := LenP F (idealN F (gz ++ gw)) N n

theorem imult_unique (gz gw : List (Pol R)) (N n m : Nat) (hn : IMult F gz gw N n) (hm : IMult F gz gw N m) : n = m :=
  lenP_unique F _ N n m hn hm

end

end Found.Mot28

#print axioms Found.Mot28.inIdP_lcL
#print axioms Found.Mot28.pairP_zip
#print axioms Found.Mot28.pairP_supp
#print axioms Found.Mot28.allP_span
#print axioms Found.Mot28.basisP_le
#print axioms Found.Mot28.lenP_unique
#print axioms Found.Mot28.imult_unique
