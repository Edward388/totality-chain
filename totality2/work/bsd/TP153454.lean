/-
  bsd/TP153454.lean — T39 (goal G289f-4h-5e2/5e3): the image V of E_153454 (32 classes: three Rank3Cert points and E[2])
  and five translation points away from E[2] whose first coordinates span all 32 sign/prime classes, with their
  certificates (points and square roots from tools/g289f4h_tp.py, a computation tool; everything is rechecked here by rfl).
    beqB, beqL, beqCL, inV153454    V-membership by Boolean comparison (no decidability instances)
    vtor153454                       the classes of E[2] lie in V
    tp1 … tp5, ok1 … ok5           the translation points and AssembleN.TPok for each
  Lean 4 core plus bsd/AssembleN, bsd/Tor153454, bsd/PtCertZ.
-/
import bsd.AssembleN
import bsd.Tor153454
import bsd.PtCertZ

set_option maxRecDepth 100000

namespace TP153454
open DetChain LibRing LibRat LibInt QModel QCls SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN
  QModelZ TorGen Tor153454 AssembleN PtCertZ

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
  (⟨false, [false, true, true, false]⟩, ⟨false, [true, false, false, false]⟩),
  (⟨false, [false, true, true, false]⟩, ⟨false, [true, false, false, true]⟩),
  (⟨false, [false, true, true, true]⟩, ⟨false, [true, false, false, false]⟩),
  (⟨false, [false, true, true, true]⟩, ⟨false, [true, false, false, true]⟩),
  (⟨false, [true, false, false, false]⟩, ⟨false, [false, false, false, false]⟩),
  (⟨false, [true, false, false, false]⟩, ⟨false, [false, false, false, true]⟩),
  (⟨false, [true, false, false, true]⟩, ⟨false, [false, false, false, false]⟩),
  (⟨false, [true, false, false, true]⟩, ⟨false, [false, false, false, true]⟩),
  (⟨false, [true, true, true, false]⟩, ⟨false, [true, false, false, false]⟩),
  (⟨false, [true, true, true, false]⟩, ⟨false, [true, false, false, true]⟩),
  (⟨false, [true, true, true, true]⟩, ⟨false, [true, false, false, false]⟩),
  (⟨false, [true, true, true, true]⟩, ⟨false, [true, false, false, true]⟩),
  (⟨true, [false, false, false, false]⟩, ⟨true, [true, true, true, false]⟩),
  (⟨true, [false, false, false, false]⟩, ⟨true, [true, true, true, true]⟩),
  (⟨true, [false, false, false, true]⟩, ⟨true, [true, true, true, false]⟩),
  (⟨true, [false, false, false, true]⟩, ⟨true, [true, true, true, true]⟩),
  (⟨true, [false, true, true, false]⟩, ⟨true, [false, true, true, false]⟩),
  (⟨true, [false, true, true, false]⟩, ⟨true, [false, true, true, true]⟩),
  (⟨true, [false, true, true, true]⟩, ⟨true, [false, true, true, false]⟩),
  (⟨true, [false, true, true, true]⟩, ⟨true, [false, true, true, true]⟩),
  (⟨true, [true, false, false, false]⟩, ⟨true, [true, true, true, false]⟩),
  (⟨true, [true, false, false, false]⟩, ⟨true, [true, true, true, true]⟩),
  (⟨true, [true, false, false, true]⟩, ⟨true, [true, true, true, false]⟩),
  (⟨true, [true, false, false, true]⟩, ⟨true, [true, true, true, true]⟩),
  (⟨true, [true, true, true, false]⟩, ⟨true, [false, true, true, false]⟩),
  (⟨true, [true, true, true, false]⟩, ⟨true, [false, true, true, true]⟩),
  (⟨true, [true, true, true, true]⟩, ⟨true, [false, true, true, false]⟩),
  (⟨true, [true, true, true, true]⟩, ⟨true, [false, true, true, true]⟩)]

def inV153454 (β β' : CL) : Bool := Vlist.any (fun p => beqCL p.1 β && beqCL p.2 β')

theorem vtor153454 : ∀ s t : Bool, inV153454 (tcA P153454 td153454 s t) (tcB P153454 td153454 s t) = true
  | false, false => rfl
  | true, false => rfl
  | false, true => rfl
  | true, true => rfl

def invChk (c c' : CL) : Bool :=
  allCL 4 (fun β => allCL 4 (fun β' => beqB (inV153454 (cxor β c) (cxor β' c')) (inV153454 β β')))

theorem inv_of_chk (c c' : CL) (h : invChk c c' = true) :
    ∀ β β' : CL, WF P153454 β → WF P153454 β' → inV153454 (cxor β c) (cxor β' c') = inV153454 β β' := fun β β' w w' =>
  beqB_eq _ _ (allCL_app P153454 _ (allCL_app P153454 _ h β w) β' w')

theorem ne_ofNat (k : Nat) : Int.ofNat (k + 1) ≠ 0 := fun h => Nat.noConfusion (Int.ofNat.inj h)

-- point 1: x = 160178
def tp1 : TP := ⟨PtCert.mkQ (160178) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (18379152) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨false, [true, false, false, false]⟩, ⟨false, [false, false, false, false]⟩⟩
theorem ok1 : TPok n153454 P153454 inV153454 tp1 :=
  ⟨onE_of_intZ 153454 _ _ rfl, nd_ofZ 153454 _ rfl rfl rfl,
   hc_of_intZ 153454 P153454 _ (PtCert.mkQ (283) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (82) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 2: x = 74842096
def tp2 : TP := ⟨PtCert.mkQ (74842096) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (647467538760) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨false, [false, true, true, false]⟩, ⟨false, [true, false, false, false]⟩⟩
theorem ok2 : TPok n153454 P153454 inV153454 tp2 :=
  ⟨onE_of_intZ 153454 _ _ rfl, nd_ofZ 153454 _ rfl rfl rfl,
   hc_of_intZ 153454 P153454 _ (PtCert.mkQ (332) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (6111) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 3: x = 11643633/64
def tp3 : TP := ⟨PtCert.mkQ (11643633) 64 (Nat.succ_pos 63) (17) (-3092840) rfl, PtCert.mkQ (21342706743) 512 (Nat.succ_pos 511) (-121) (5043881867) rfl, ⟨false, [false, false, false, true]⟩, ⟨false, [false, false, false, true]⟩⟩
theorem ok3 : TPok n153454 P153454 inV153454 tp3 :=
  ⟨onE_of_intZ 153454 _ _ rfl, nd_ofZ 153454 _ rfl rfl rfl,
   hc_of_intZ 153454 P153454 _ (PtCert.mkQ (321) 8 (Nat.succ_pos 7) (1) (-40) rfl) (PtCert.mkQ (127) 8 (Nat.succ_pos 7) (-1) (16) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 4: x = -21903182/1681
def tp4 : TP := ⟨PtCert.mkQ (-21903182) 1681 (Nat.succ_pos 1680) (61) (-794821) rfl, PtCert.mkQ (-1202896540608) 68921 (Nat.succ_pos 68920) (30539) (-533005287991) rfl, ⟨true, [true, true, true, false]⟩, ⟨true, [false, true, true, false]⟩⟩
theorem ok4 : TPok n153454 P153454 inV153454 tp4 :=
  ⟨onE_of_intZ 153454 _ _ rfl, nd_ofZ 153454 _ rfl rfl rfl,
   hc_of_intZ 153454 P153454 _ (PtCert.mkQ (127) 41 (Nat.succ_pos 40) (-10) (31) rfl) (PtCert.mkQ (642) 41 (Nat.succ_pos 40) (-3) (47) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

end TP153454

#print axioms TP153454.beqB_eq
#print axioms TP153454.vtor153454
#print axioms TP153454.inv_of_chk
#print axioms TP153454.ne_ofNat
#print axioms TP153454.ok1
#print axioms TP153454.ok2
#print axioms TP153454.ok3
#print axioms TP153454.ok4
