/-
  T333 piece Mot30. found/Mot30 -- intersection numbers of properly meeting subvarieties and
  numerical equivalence of cycles (definition ladder toward the standard conjectures and motives).

  A point pt is moved to the origin by shP pt (Mot17-Mot22); the multiplicity of Z (generators gz)
  and W (generators gw) at pt is the simple intersection multiplicity (Mot28) of the moved
  generators (IMultAt). For a list pts that contains every common zero of gz and gw with N
  coordinates (Covers), the intersection number is the sum of the multiplicities at the points of
  pts (IntNum); for a fixed pts it is unique (intNum_unique). A cycle is a list of subvarieties with
  signed multiplicities (a positive and a negative part); its intersection number with a test
  subvariety, through a list of points, is the signed sum (IntC, unique: intC_unique). Two cycles
  are numerically equivalent when they have the same intersection numbers, as differences, with
  every test subvariety (NumEq); this is an equivalence relation.
    * Mem, sumL, IMultAt, Covers, IntNum, Cyc, IntC, IntD, NumEq;
    * ms_unique, intNum_unique, intC_unique, numEq_refl, numEq_symm, numEq_trans.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Mot29

namespace Found.Mot30

open DetChain (CRing)
open Found.Mot1 (Fld Pol)
open Found.Mot9 (evalP)
open Found.Mot17 (shP)
open Found.Mot27 (AllL PairL)
open Found.Mot28 (IMult imult_unique)

def Mem {A : Type} (a : A) : List A -> Prop
  | [] => False
  | b :: l => a = b \/ Mem a l

def sumL : List Nat -> Nat
  | [] => 0
  | m :: ms => m + sumL ms

section
variable {R : Type} (F : Fld R)

/-- The simple intersection multiplicity of Z and W at the point pt. -/
def IMultAt (gz gw : List (Pol R)) (N : Nat) (pt : List R) (m : Nat) : Prop :=
  IMult F (gz.map (shP F.toCRing pt)) (gw.map (shP F.toCRing pt)) N m

/-- pts contains every common zero of gz and gw with N coordinates. -/
def Covers (gz gw : List (Pol R)) (N : Nat) (pts : List (List R)) : Prop :=
  forall pt : List R, pt.length = N -> AllL (fun g => evalP F.toCRing g pt = F.zero) (gz ++ gw) -> Mem pt pts

/-- The intersection number of Z and W, through the intersection points pts. -/
def IntNum (gz gw : List (Pol R)) (N : Nat) (pts : List (List R)) (n : Nat) : Prop :=
  Covers F gz gw N pts /\
  Exists fun ms : List Nat => PairL (fun pt m => IMultAt F gz gw N pt m) pts ms /\ sumL ms = n

theorem ms_unique (gz gw : List (Pol R)) (N : Nat) : forall (pts : List (List R)) (ms ms' : List Nat),
    PairL (fun pt m => IMultAt F gz gw N pt m) pts ms -> PairL (fun pt m => IMultAt F gz gw N pt m) pts ms' -> ms = ms'
  | [], [], [], _, _ => rfl
  | [], _ :: _, _, h, _ => False.elim h
  | [], [], _ :: _, _, h => False.elim h
  | _ :: _, [], _, h, _ => False.elim h
  | _ :: _, _ :: _, [], _, h => False.elim h
  | pt :: pts, m :: ms, m' :: ms', h, h' => by
    rw [imult_unique F _ _ N m m' h.1 h'.1, ms_unique gz gw N pts ms ms' h.2 h'.2]

theorem intNum_unique (gz gw : List (Pol R)) (N : Nat) (pts : List (List R)) (n n' : Nat)
    (h : IntNum F gz gw N pts n) (h' : IntNum F gz gw N pts n') : n = n' := by
  have ⟨_, ms, hm, e⟩ := h
  have ⟨_, ms', hm', e'⟩ := h'
  rw [<- e, <- e', ms_unique F gz gw N pts ms ms' hm hm']

/-- A cycle: subvarieties (by generators) with a positive and a negative multiplicity. -/
abbrev Cyc (R : Type) := List ((Nat × Nat) × List (Pol R))

/-- The intersection number of the cycle Z with the test subvariety W (generators gw), through the
    points pts (containing every intersection point of every component; a point outside an
    intersection adds multiplicity 0), as a positive and a negative part. -/
def IntC (gw : List (Pol R)) (N : Nat) (pts : List (List R)) : Cyc R -> Nat × Nat -> Prop
  | [], n => n = (0, 0)
  | c :: Z, n => Exists fun k : Nat => Exists fun r : Nat × Nat =>
      IntNum F c.2 gw N pts k /\ IntC gw N pts Z r /\ n = (c.1.1 * k + r.1, c.1.2 * k + r.2)

/-- The cycle has intersection number d (as a difference of two naturals) with the test. -/
def IntD (gw : List (Pol R)) (N : Nat) (pts : List (List R)) (Z : Cyc R) (d : Nat × Nat) : Prop :=
  Exists fun n : Nat × Nat => IntC F gw N pts Z n /\ n.1 + d.2 = d.1 + n.2

/-- Numerical equivalence: the same intersection numbers with every test subvariety. -/
def NumEq (N : Nat) (Z Z' : Cyc R) : Prop :=
  forall (gw : List (Pol R)) (pts : List (List R)) (d : Nat × Nat), IntD F gw N pts Z d <-> IntD F gw N pts Z' d

theorem intC_unique (gw : List (Pol R)) (N : Nat) (pts : List (List R)) : forall (Z : Cyc R) (n n' : Nat × Nat),
    IntC F gw N pts Z n -> IntC F gw N pts Z n' -> n = n'
  | [], _, _, h, h' => h.trans h'.symm
  | _ :: Z, _, _, h, h' => by
    have ⟨k, r, hk, hr, e⟩ := h
    have ⟨k', r', hk', hr', e'⟩ := h'
    rw [e, e', intNum_unique F _ gw N pts k k' hk hk', intC_unique gw N pts Z r r' hr hr']

theorem numEq_refl (N : Nat) (Z : Cyc R) : NumEq F N Z Z := fun _ _ _ => Iff.rfl

theorem numEq_symm (N : Nat) (Z Z' : Cyc R) (h : NumEq F N Z Z') : NumEq F N Z' Z :=
  fun gw pts d => (h gw pts d).symm

theorem numEq_trans (N : Nat) (Z Z' Z'' : Cyc R) (h : NumEq F N Z Z') (h' : NumEq F N Z' Z'') : NumEq F N Z Z'' :=
  fun gw pts d => (h gw pts d).trans (h' gw pts d)

end

end Found.Mot30

#print axioms Found.Mot30.ms_unique
#print axioms Found.Mot30.intNum_unique
#print axioms Found.Mot30.intC_unique
#print axioms Found.Mot30.numEq_refl
#print axioms Found.Mot30.numEq_symm
#print axioms Found.Mot30.numEq_trans
