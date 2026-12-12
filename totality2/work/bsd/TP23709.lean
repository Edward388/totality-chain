/-
  bsd/TP23709.lean — T39 (goal G289f-4h-5e2/5e3): the image V of E_23709 (32 classes: three Rank3Cert points and E[2])
  and five translation points away from E[2] whose first coordinates span all 32 sign/prime classes, with their
  certificates (points and square roots from tools/g289f4h_tp.py, a computation tool; everything is rechecked here by rfl).
    beqB, beqL, beqCL, inV23709    V-membership by Boolean comparison (no decidability instances)
    vtor23709                       the classes of E[2] lie in V
    tp1 … tp5, ok1 … ok5           the translation points and AssembleN.TPok for each
  Lean 4 core plus bsd/AssembleN, bsd/Tor23709, bsd/PtCertZ.
-/
import bsd.AssembleN
import bsd.Tor23709
import bsd.PtCertZ

set_option maxRecDepth 100000

namespace TP23709
open DetChain LibRing LibRat LibInt QModel QCls SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN
  QModelZ TorGen Tor23709 AssembleN PtCertZ

def beqB : Bool → Bool → Bool
  | true, true => true
  | true, false => false
  | false, true => false
  | false, false => true

theorem beqB_eq : ∀ a b : Bool, beqB a b = true → a = b
  | true, true, _ => rfl
  | true, false, h => Bool.noConfusion h
  | false, true, h => Bool.noConfusion h
  | false, false, _ => rfl

def beqL : List Bool → List Bool → Bool
  | [], [] => true
  | [], _ :: _ => false
  | _ :: _, [] => false
  | a :: l, b :: m => beqB a b && beqL l m

def beqCL (c d : CL) : Bool := beqB c.s d.s && beqL c.b d.b

def Vlist : List (CL × CL) := [
  (⟨false, [false, false, false, false]⟩, ⟨false, [false, false, false, false]⟩),
  (⟨false, [false, false, false, false]⟩, ⟨false, [false, false, false, true]⟩),
  (⟨false, [false, false, false, true]⟩, ⟨false, [false, false, false, false]⟩),
  (⟨false, [false, false, false, true]⟩, ⟨false, [false, false, false, true]⟩),
  (⟨false, [false, false, true, false]⟩, ⟨false, [false, false, true, false]⟩),
  (⟨false, [false, false, true, false]⟩, ⟨false, [false, false, true, true]⟩),
  (⟨false, [false, false, true, true]⟩, ⟨false, [false, false, true, false]⟩),
  (⟨false, [false, false, true, true]⟩, ⟨false, [false, false, true, true]⟩),
  (⟨false, [false, true, false, false]⟩, ⟨false, [true, false, true, false]⟩),
  (⟨false, [false, true, false, false]⟩, ⟨false, [true, false, true, true]⟩),
  (⟨false, [false, true, false, true]⟩, ⟨false, [true, false, true, false]⟩),
  (⟨false, [false, true, false, true]⟩, ⟨false, [true, false, true, true]⟩),
  (⟨false, [false, true, true, false]⟩, ⟨false, [true, false, false, false]⟩),
  (⟨false, [false, true, true, false]⟩, ⟨false, [true, false, false, true]⟩),
  (⟨false, [false, true, true, true]⟩, ⟨false, [true, false, false, false]⟩),
  (⟨false, [false, true, true, true]⟩, ⟨false, [true, false, false, true]⟩),
  (⟨true, [false, false, false, false]⟩, ⟨true, [false, true, true, false]⟩),
  (⟨true, [false, false, false, false]⟩, ⟨true, [false, true, true, true]⟩),
  (⟨true, [false, false, false, true]⟩, ⟨true, [false, true, true, false]⟩),
  (⟨true, [false, false, false, true]⟩, ⟨true, [false, true, true, true]⟩),
  (⟨true, [false, false, true, false]⟩, ⟨true, [false, true, false, false]⟩),
  (⟨true, [false, false, true, false]⟩, ⟨true, [false, true, false, true]⟩),
  (⟨true, [false, false, true, true]⟩, ⟨true, [false, true, false, false]⟩),
  (⟨true, [false, false, true, true]⟩, ⟨true, [false, true, false, true]⟩),
  (⟨true, [false, true, false, false]⟩, ⟨true, [true, true, false, false]⟩),
  (⟨true, [false, true, false, false]⟩, ⟨true, [true, true, false, true]⟩),
  (⟨true, [false, true, false, true]⟩, ⟨true, [true, true, false, false]⟩),
  (⟨true, [false, true, false, true]⟩, ⟨true, [true, true, false, true]⟩),
  (⟨true, [false, true, true, false]⟩, ⟨true, [true, true, true, false]⟩),
  (⟨true, [false, true, true, false]⟩, ⟨true, [true, true, true, true]⟩),
  (⟨true, [false, true, true, true]⟩, ⟨true, [true, true, true, false]⟩),
  (⟨true, [false, true, true, true]⟩, ⟨true, [true, true, true, true]⟩)]

def inV23709 (β β' : CL) : Bool := Vlist.any (fun p => beqCL p.1 β && beqCL p.2 β')

theorem vtor23709 : ∀ s t : Bool, inV23709 (tcA P23709 td23709 s t) (tcB P23709 td23709 s t) = true
  | false, false => rfl
  | true, false => rfl
  | false, true => rfl
  | true, true => rfl

def invChk (c c' : CL) : Bool :=
  allCL 4 (fun β => allCL 4 (fun β' => beqB (inV23709 (cxor β c) (cxor β' c')) (inV23709 β β')))

theorem inv_of_chk (c c' : CL) (h : invChk c c' = true) :
    ∀ β β' : CL, WF P23709 β → WF P23709 β' → inV23709 (cxor β c) (cxor β' c') = inV23709 β β' := fun β β' w w' =>
  beqB_eq _ _ (allCL_app P23709 _ (allCL_app P23709 _ h β w) β' w')

theorem ne_ofNat (k : Nat) : Int.ofNat (k + 1) ≠ 0 := fun h => Nat.noConfusion (Int.ofNat.inj h)

-- point 1: x = 24843
def tp1 : TP := ⟨PtCert.mkQ (24843) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (1169532) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨false, [false, true, false, false]⟩, ⟨false, [true, false, true, false]⟩⟩
theorem ok1 : TPok n23709 P23709 inV23709 tp1 :=
  ⟨onE_of_intZ 23709 _ _ rfl, nd_ofZ 23709 _ rfl rfl rfl,
   hc_of_intZ 23709 P23709 _ (PtCert.mkQ (91) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (9) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 2: x = -20667
def tp2 : TP := ⟨PtCert.mkQ (-20667) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (1670292) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨true, [false, true, false, false]⟩, ⟨true, [true, true, false, false]⟩⟩
theorem ok2 : TPok n23709 P23709 inV23709 tp2 :=
  ⟨onE_of_intZ 23709 _ _ rfl, nd_ofZ 23709 _ rfl rfl rfl,
   hc_of_intZ 23709 P23709 _ (PtCert.mkQ (83) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (86) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 3: x = 9135868/9
def tp3 : TP := ⟨PtCert.mkQ (9135868) 9 (Nat.succ_pos 8) (-2) (2030193) rfl, PtCert.mkQ (-27606174778) 27 (Nat.succ_pos 26) (10) (-10224509177) rfl, ⟨false, [false, false, true, true]⟩, ⟨false, [false, false, true, false]⟩⟩
theorem ok3 : TPok n23709 P23709 inV23709 tp3 :=
  ⟨onE_of_intZ 23709 _ _ rfl, nd_ofZ 23709 _ rfl rfl rfl,
   hc_of_intZ 23709 P23709 _ (PtCert.mkQ (34) 3 (Nat.succ_pos 2) (1) (-11) rfl) (PtCert.mkQ (1129) 3 (Nat.succ_pos 2) (1) (-376) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 4: x = -5440701/289
def tp4 : TP := ⟨PtCert.mkQ (-5440701) 289 (Nat.succ_pos 288) (-89) (1675510) rfl, PtCert.mkQ (9715018320) 4913 (Nat.succ_pos 4912) (-2049) (4051714337) rfl, ⟨true, [false, true, true, false]⟩, ⟨true, [true, true, true, false]⟩⟩
theorem ok4 : TPok n23709 P23709 inV23709 tp4 :=
  ⟨onE_of_intZ 23709 _ _ rfl, nd_ofZ 23709 _ rfl rfl rfl,
   hc_of_intZ 23709 P23709 _ (PtCert.mkQ (509) 17 (Nat.succ_pos 16) (-1) (30) rfl) (PtCert.mkQ (541) 17 (Nat.succ_pos 16) (-6) (191) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

end TP23709

#print axioms TP23709.beqB_eq
#print axioms TP23709.vtor23709
#print axioms TP23709.inv_of_chk
#print axioms TP23709.ne_ofNat
#print axioms TP23709.ok1
#print axioms TP23709.ok2
#print axioms TP23709.ok3
#print axioms TP23709.ok4
