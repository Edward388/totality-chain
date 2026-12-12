/-
  T333 piece Mot27. found/Mot27 -- the length of a quotient by an ideal: any two bases have the same
  size (definition ladder toward intersection numbers, the standard conjectures and motives).

  For an ideal given by generators gs, a basis of the quotient (Basis gs N B) is a list B of
  polynomials with at most N variables such that every polynomial with at most N variables is a
  combination lcF a B of B modulo the ideal (spanning) and no combination lcL cs B with a nonzero
  coefficient lies in the ideal (independence). If B and C are bases then C has no more elements
  than B (basis_le): writing every element of C through B gives more coefficient vectors than
  coordinates, which are dependent (Mot26.dep); the same dependence makes a nonzero combination of C
  lie in the ideal. So the length (Len gs N n: some basis has n elements) is unique (len_unique).
    * AllL, PairL, cst, lcF, lcL, SJ, zipD, selR, trunc, Basis, Len;
    * coeff_lcF, SJ_lin, SJ_zero, SJ_ext, coeff_lcL_map, lcF_ext, lcF_trunc, trunc_supp, inId_lcL,
      alg_split, coeff_lcL_split, collect, pair_zip, pair_supp, pair_len, blt_antisymm, basis_le,
      len_unique.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Mot26

namespace Found.Mot27

open DetChain (CRing)
open Found.Mot1 (Fld Mon Pol PEq addP mulP coeff coeff_add)
open Found.Mot2 (InId)
open Found.Mot10 (negP)
open Found.Mot13 (coeff_negP inId_peq)
open Found.Mot15 (inId_add inId_mul)
open Found.Mot16 (inId_zero)
open Found.Mot18 (coeff_scal)
open Found.Mot23 (allFit)
open Found.Mot26 (lc SuppL nz dep ble_trans ble_succ_self)

/-- Every element of the list satisfies P. -/
def AllL {A : Type} (P : A -> Prop) : List A -> Prop
  | [] => True
  | a :: l => P a /\ AllL P l

/-- The two lists have the same length and P holds at every place. -/
def PairL {A B : Type} (P : A -> B -> Prop) : List A -> List B -> Prop
  | [], [] => True
  | [], _ :: _ => False
  | _ :: _, [] => False
  | a :: l, b :: m => P a b /\ PairL P l m

theorem pair_len {A B : Type} (P : A -> B -> Prop) : forall (l : List A) (m : List B), PairL P l m -> l.length = m.length
  | [], [], _ => rfl
  | [], _ :: _, h => False.elim h
  | _ :: _, [], h => False.elim h
  | _ :: l, _ :: m, h => congrArg Nat.succ (pair_len P l m h.2)

theorem blt_antisymm : forall a b : Nat, Nat.blt a b = false -> Nat.blt b a = false -> a = b
  | 0, 0, _, _ => rfl
  | 0, _ + 1, h, _ => Bool.noConfusion h
  | _ + 1, 0, _, h => Bool.noConfusion h
  | a + 1, b + 1, h1, h2 => congrArg Nat.succ (blt_antisymm a b h1 h2)

section
variable {R : Type} (F : Fld R)

def cst (c : R) : Pol R := [(c, [])]

/-- The sum over j of a j * B_j. -/
def lcF : (Nat -> R) -> List (Pol R) -> Pol R
  | _, [] => []
  | a, b :: B => addP (mulP F.toCRing (cst (a 0)) b) (lcF (fun j => a (j + 1)) B)

/-- The sum of cs_k * ps_k. -/
def lcL : List R -> List (Pol R) -> Pol R
  | [], [] => []
  | [], _ :: _ => []
  | _ :: _, [] => []
  | c :: cs, p :: ps => addP (mulP F.toCRing (cst c) p) (lcL cs ps)

/-- The coefficient at e of lcF a B. -/
def SJ (e : Mon) : (Nat -> R) -> List (Pol R) -> R
  | _, [] => F.zero
  | a, b :: B => F.add (F.mul (a 0) (coeff F.toCRing e b)) (SJ e (fun j => a (j + 1)) B)

theorem coeff_lcF (e : Mon) : forall (B : List (Pol R)) (a : Nat -> R), coeff F.toCRing e (lcF F a B) = SJ F e a B
  | [], _ => rfl
  | b :: B, a => by
    show coeff F.toCRing e (addP (mulP F.toCRing [(a 0, [])] b) (lcF F (fun j => a (j + 1)) B)) =
      F.add (F.mul (a 0) (coeff F.toCRing e b)) (SJ F e (fun j => a (j + 1)) B)
    rw [coeff_add, coeff_scal, coeff_lcF e B]

theorem SJ_lin (e : Mon) (x : R) : forall (B : List (Pol R)) (f g : Nat -> R),
    SJ F e (fun j => F.add (F.mul x (f j)) (g j)) B = F.add (F.mul x (SJ F e f B)) (SJ F e g B)
  | [], _, _ => by
    show F.zero = F.add (F.mul x F.zero) F.zero
    rw [DetChain.mul_zero F.toCRing, F.zero_add]
  | b :: B, f, g => by
    show F.add (F.mul (F.add (F.mul x (f 0)) (g 0)) (coeff F.toCRing e b))
        (SJ F e (fun j => F.add (F.mul x (f (j + 1))) (g (j + 1))) B) =
      F.add (F.mul x (F.add (F.mul (f 0) (coeff F.toCRing e b)) (SJ F e (fun j => f (j + 1)) B)))
        (F.add (F.mul (g 0) (coeff F.toCRing e b)) (SJ F e (fun j => g (j + 1)) B))
    rw [SJ_lin e x B (fun j => f (j + 1)) (fun j => g (j + 1)), DetChain.right_distrib F.toCRing, F.distrib, F.mul_assoc]
    exact DetChain.add_mid4 F.toCRing _ _ _ _

theorem SJ_zero (e : Mon) : forall B : List (Pol R), SJ F e (fun _ => F.zero) B = F.zero
  | [] => rfl
  | b :: B => by
    show F.add (F.mul F.zero (coeff F.toCRing e b)) (SJ F e (fun _ => F.zero) B) = F.zero
    rw [SJ_zero e B, DetChain.zero_mul' F.toCRing, F.zero_add]

theorem SJ_ext (e : Mon) : forall (B : List (Pol R)) (f g : Nat -> R), (forall j, f j = g j) -> SJ F e f B = SJ F e g B
  | [], _, _, _ => rfl
  | b :: B, f, g, h => by
    show F.add (F.mul (f 0) (coeff F.toCRing e b)) (SJ F e (fun j => f (j + 1)) B) =
      F.add (F.mul (g 0) (coeff F.toCRing e b)) (SJ F e (fun j => g (j + 1)) B)
    rw [h 0, SJ_ext e B (fun j => f (j + 1)) (fun j => g (j + 1)) (fun j => h (j + 1))]

theorem coeff_lcL_map (e : Mon) (B : List (Pol R)) : forall (ds : List R) (as : List (Nat -> R)),
    coeff F.toCRing e (lcL F ds (as.map (fun a => lcF F a B))) = SJ F e (fun j => lc F ds as j) B
  | [], [] => (SJ_zero F e B).symm
  | [], _ :: _ => (SJ_zero F e B).symm
  | _ :: _, [] => (SJ_zero F e B).symm
  | d :: ds, a :: as => by
    show coeff F.toCRing e (addP (mulP F.toCRing [(d, [])] (lcF F a B)) (lcL F ds (as.map (fun a => lcF F a B)))) =
      SJ F e (fun j => F.add (F.mul d (a j)) (lc F ds as j)) B
    rw [coeff_add, coeff_scal, coeff_lcF, coeff_lcL_map e B ds as, SJ_lin]

theorem lcF_ext : forall (B : List (Pol R)) (a b : Nat -> R), (forall j, Nat.blt j B.length = true -> a j = b j) ->
    lcF F a B = lcF F b B
  | [], _, _, _ => rfl
  | _ :: B, a, b, h => by
    show addP (mulP F.toCRing (cst (a 0)) _) (lcF F (fun j => a (j + 1)) B) =
      addP (mulP F.toCRing (cst (b 0)) _) (lcF F (fun j => b (j + 1)) B)
    rw [h 0 rfl, lcF_ext B (fun j => a (j + 1)) (fun j => b (j + 1)) (fun j hj => h (j + 1) hj)]

def selR : Bool -> R -> R -> R
  | true, a, _ => a
  | false, _, b => b

/-- a below n, zero from n on. -/
def trunc (n : Nat) (a : Nat -> R) : Nat -> R := fun j => selR (Nat.blt j n) (a j) F.zero

theorem lcF_trunc (B : List (Pol R)) (a : Nat -> R) : lcF F (trunc F B.length a) B = lcF F a B :=
  lcF_ext F B _ _ (fun j hj => by
    show selR (Nat.blt j B.length) (a j) F.zero = a j
    rw [hj]
    rfl)

theorem trunc_supp (n : Nat) (a : Nat -> R) : forall j, Nat.ble n j = true -> trunc F n a j = F.zero := by
  intro j hj
  show selR (Nat.blt j n) (a j) F.zero = F.zero
  cases hb : Nat.blt j n with
  | false => rfl
  | true =>
    have h := ble_trans (j + 1) n j hb hj
    rw [ble_succ_self] at h
    exact Bool.noConfusion h

theorem inId_lcL (gs : List (Pol R)) : forall (ds : List R) (ps : List (Pol R)), AllL (InId F.toCRing gs) ps ->
    InId F.toCRing gs (lcL F ds ps)
  | [], [], _ => inId_zero F.toCRing gs
  | [], _ :: _, _ => inId_zero F.toCRing gs
  | _ :: _, [], _ => inId_zero F.toCRing gs
  | d :: ds, p :: ps, h => inId_add F.toCRing gs _ _ (inId_mul F.toCRing gs (cst d) p h.1) (inId_lcL gs ds ps h.2)

/-- c - a B for corresponding entries. -/
def zipD (B : List (Pol R)) : List (Pol R) -> List (Nat -> R) -> List (Pol R)
  | [], [] => []
  | [], _ :: _ => []
  | _ :: _, [] => []
  | c :: C, a :: as => addP c (negP F.toCRing (lcF F a B)) :: zipD B C as

theorem alg_split (d c X r1 r2 : R) :
    F.add (F.mul d c) (F.add r1 r2) = F.add (F.add (F.mul d (F.add c (F.neg X))) r1) (F.add (F.mul d X) r2) := by
  rw [DetChain.add_mid4 F.toCRing (F.mul d (F.add c (F.neg X))) r1 (F.mul d X) r2, <- F.distrib, F.add_assoc,
    DetChain.add_neg' F.toCRing, DetChain.add_zero' F.toCRing]

theorem coeff_lcL_split (e : Mon) (B : List (Pol R)) : forall (ds : List R) (C : List (Pol R)) (as : List (Nat -> R)),
    ds.length = C.length -> C.length = as.length ->
    coeff F.toCRing e (lcL F ds C) =
      F.add (coeff F.toCRing e (lcL F ds (zipD F B C as))) (coeff F.toCRing e (lcL F ds (as.map (fun a => lcF F a B))))
  | [], [], [], _, _ => (F.zero_add F.zero).symm
  | [], [], _ :: _, _, h => Nat.noConfusion h
  | [], _ :: _, _, h, _ => Nat.noConfusion h
  | _ :: _, [], _, h, _ => Nat.noConfusion h
  | _ :: _, _ :: _, [], _, h => Nat.noConfusion h
  | d :: ds, c :: C, a :: as, h1, h2 => by
    show coeff F.toCRing e (addP (mulP F.toCRing [(d, [])] c) (lcL F ds C)) =
      F.add (coeff F.toCRing e (addP (mulP F.toCRing [(d, [])] (addP c (negP F.toCRing (lcF F a B)))) (lcL F ds (zipD F B C as))))
        (coeff F.toCRing e (addP (mulP F.toCRing [(d, [])] (lcF F a B)) (lcL F ds (as.map (fun a => lcF F a B)))))
    rw [coeff_add, coeff_add, coeff_add, coeff_scal, coeff_scal, coeff_scal, coeff_add, coeff_negP,
      coeff_lcL_split e B ds C as (Nat.succ.inj h1) (Nat.succ.inj h2)]
    exact alg_split F _ _ _ _ _

theorem collect (P : Pol R -> (Nat -> R) -> Prop) : forall C : List (Pol R),
    AllL (fun c => Exists fun a => P c a) C -> Exists fun as => PairL P C as
  | [], _ => Exists.intro [] True.intro
  | c :: C, h => by
    have ⟨a, ha⟩ := h.1
    have ⟨as, has⟩ := collect P C h.2
    exact Exists.intro (a :: as) (And.intro ha has)

theorem pair_zip (gs B : List (Pol R)) (n : Nat) : forall (C : List (Pol R)) (as : List (Nat -> R)),
    PairL (fun c a => InId F.toCRing gs (addP c (negP F.toCRing (lcF F a B))) /\ (forall j, Nat.ble n j = true -> a j = F.zero)) C as ->
    AllL (InId F.toCRing gs) (zipD F B C as)
  | [], [], _ => True.intro
  | [], _ :: _, h => False.elim h
  | _ :: _, [], h => False.elim h
  | _ :: C, _ :: as, h => And.intro h.1.1 (pair_zip gs B n C as h.2)

theorem pair_supp (gs B : List (Pol R)) (n : Nat) : forall (C : List (Pol R)) (as : List (Nat -> R)),
    PairL (fun c a => InId F.toCRing gs (addP c (negP F.toCRing (lcF F a B))) /\ (forall j, Nat.ble n j = true -> a j = F.zero)) C as ->
    SuppL F n as
  | [], [], _ => True.intro
  | [], _ :: _, h => False.elim h
  | _ :: _, [], h => False.elim h
  | _ :: C, _ :: as, h => And.intro h.1.2 (pair_supp gs B n C as h.2)

/-- B is a basis of the quotient by the ideal of gs, for polynomials with at most N variables. -/
def Basis (gs : List (Pol R)) (N : Nat) (B : List (Pol R)) : Prop :=
  AllL (fun b => allFit N b = true) B /\
  (forall p : Pol R, allFit N p = true -> Exists fun a => InId F.toCRing gs (addP p (negP F.toCRing (lcF F a B)))) /\
  (forall cs : List R, cs.length = B.length -> InId F.toCRing gs (lcL F cs B) -> nz F cs -> False)

/-- The quotient has length n: some basis has n elements. -/
def Len (gs : List (Pol R)) (N n : Nat) : Prop := Exists fun B => Basis F gs N B /\ B.length = n

theorem all_span (gs B : List (Pol R)) (N : Nat)
    (hs : forall p : Pol R, allFit N p = true -> Exists fun a => InId F.toCRing gs (addP p (negP F.toCRing (lcF F a B)))) :
    forall C : List (Pol R), AllL (fun b => allFit N b = true) C ->
    AllL (fun c => Exists fun a => InId F.toCRing gs (addP c (negP F.toCRing (lcF F a B))) /\
      (forall j, Nat.ble B.length j = true -> a j = F.zero)) C
  | [], _ => True.intro
  | c :: C, h => by
    have ⟨a, ha⟩ := hs c h.1
    refine And.intro (Exists.intro (trunc F B.length a) (And.intro ?_ (trunc_supp F B.length a))) (all_span gs B N hs C h.2)
    rw [lcF_trunc]
    exact ha

/-- A basis has no more elements than any other basis. -/
theorem basis_le (gs : List (Pol R)) (N : Nat) (B C : List (Pol R)) (hB : Basis F gs N B) (hC : Basis F gs N C) :
    Nat.blt B.length C.length = false := by
  cases hl : Nat.blt B.length C.length with
  | false => rfl
  | true =>
    have ⟨as, hp⟩ := collect _ C (all_span F gs B N hB.2.1 C hC.1)
    have hlen := pair_len _ C as hp
    have hl' : Nat.blt B.length as.length = true := by
      rw [<- hlen]
      exact hl
    have ⟨d, hdl, hnz, hz⟩ := dep F B.length as (pair_supp F gs B B.length C as hp) hl'
    have hI : InId F.toCRing gs (lcL F d C) := by
      refine inId_peq F.toCRing gs _ (lcL F d (zipD F B C as)) (fun e => ?_) (inId_lcL F gs d _ (pair_zip F gs B B.length C as hp))
      rw [coeff_lcL_split F e B d C as (hdl.trans hlen.symm) hlen, coeff_lcL_map,
        SJ_ext F e B _ (fun _ => F.zero) hz, SJ_zero, DetChain.add_zero' F.toCRing]
    exact False.elim (hC.2.2 d (hdl.trans hlen.symm) hI hnz)

/-- The length of the quotient is well defined. -/
theorem len_unique (gs : List (Pol R)) (N n m : Nat) (hn : Len F gs N n) (hm : Len F gs N m) : n = m := by
  have ⟨B, hB, eB⟩ := hn
  have ⟨C, hC, eC⟩ := hm
  rw [<- eB, <- eC]
  exact blt_antisymm _ _ (basis_le F gs N B C hB hC) (basis_le F gs N C B hC hB)

end

end Found.Mot27

#print axioms Found.Mot27.pair_len
#print axioms Found.Mot27.blt_antisymm
#print axioms Found.Mot27.coeff_lcF
#print axioms Found.Mot27.SJ_lin
#print axioms Found.Mot27.SJ_zero
#print axioms Found.Mot27.SJ_ext
#print axioms Found.Mot27.coeff_lcL_map
#print axioms Found.Mot27.lcF_ext
#print axioms Found.Mot27.lcF_trunc
#print axioms Found.Mot27.trunc_supp
#print axioms Found.Mot27.inId_lcL
#print axioms Found.Mot27.alg_split
#print axioms Found.Mot27.coeff_lcL_split
#print axioms Found.Mot27.collect
#print axioms Found.Mot27.pair_zip
#print axioms Found.Mot27.pair_supp
#print axioms Found.Mot27.all_span
#print axioms Found.Mot27.basis_le
#print axioms Found.Mot27.len_unique
