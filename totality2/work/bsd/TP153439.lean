/-
  bsd/TP153439.lean — T39 (goal G289f-4h-5e2/5e3): the image V of E_153439 (32 classes: three Rank3Cert points and E[2])
  and five translation points away from E[2] whose first coordinates span all 32 sign/prime classes, with their
  certificates (points and square roots from tools/g289f4h_tp.py, a computation tool; everything is rechecked here by rfl).
    beqB, beqL, beqCL, inV153439    V-membership by Boolean comparison (no decidability instances)
    vtor153439                       the classes of E[2] lie in V
    tp1 … tp5, ok1 … ok5           the translation points and AssembleN.TPok for each
  Lean 4 core plus bsd/AssembleN, bsd/Tor153439, bsd/PtCertZ.
-/
import bsd.AssembleN
import bsd.Tor153439
import bsd.PtCertZ

set_option maxRecDepth 100000

namespace TP153439
open DetChain LibRing LibRat LibInt QModel QCls SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN
  QModelZ TorGen Tor153439 AssembleN PtCertZ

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
  (⟨false, [false, false, false, false, false]⟩, ⟨false, [false, false, false, false, false]⟩),
  (⟨false, [false, false, false, false, false]⟩, ⟨false, [false, false, true, true, false]⟩),
  (⟨false, [false, false, false, false, false]⟩, ⟨false, [true, false, false, true, true]⟩),
  (⟨false, [false, false, false, false, false]⟩, ⟨false, [true, false, true, false, true]⟩),
  (⟨false, [false, false, true, true, false]⟩, ⟨false, [false, false, false, false, true]⟩),
  (⟨false, [false, false, true, true, false]⟩, ⟨false, [false, false, true, true, true]⟩),
  (⟨false, [false, false, true, true, false]⟩, ⟨false, [true, false, false, true, false]⟩),
  (⟨false, [false, false, true, true, false]⟩, ⟨false, [true, false, true, false, false]⟩),
  (⟨false, [false, true, false, false, true]⟩, ⟨false, [false, false, false, true, false]⟩),
  (⟨false, [false, true, false, false, true]⟩, ⟨false, [false, false, true, false, false]⟩),
  (⟨false, [false, true, false, false, true]⟩, ⟨false, [true, false, false, false, true]⟩),
  (⟨false, [false, true, false, false, true]⟩, ⟨false, [true, false, true, true, true]⟩),
  (⟨false, [false, true, true, true, true]⟩, ⟨false, [false, false, false, true, true]⟩),
  (⟨false, [false, true, true, true, true]⟩, ⟨false, [false, false, true, false, true]⟩),
  (⟨false, [false, true, true, true, true]⟩, ⟨false, [true, false, false, false, false]⟩),
  (⟨false, [false, true, true, true, true]⟩, ⟨false, [true, false, true, true, false]⟩),
  (⟨true, [false, false, false, false, false]⟩, ⟨true, [false, true, false, false, true]⟩),
  (⟨true, [false, false, false, false, false]⟩, ⟨true, [false, true, true, true, true]⟩),
  (⟨true, [false, false, false, false, false]⟩, ⟨true, [true, true, false, true, false]⟩),
  (⟨true, [false, false, false, false, false]⟩, ⟨true, [true, true, true, false, false]⟩),
  (⟨true, [false, false, true, true, false]⟩, ⟨true, [false, true, false, false, false]⟩),
  (⟨true, [false, false, true, true, false]⟩, ⟨true, [false, true, true, true, false]⟩),
  (⟨true, [false, false, true, true, false]⟩, ⟨true, [true, true, false, true, true]⟩),
  (⟨true, [false, false, true, true, false]⟩, ⟨true, [true, true, true, false, true]⟩),
  (⟨true, [false, true, false, false, true]⟩, ⟨true, [false, true, false, true, true]⟩),
  (⟨true, [false, true, false, false, true]⟩, ⟨true, [false, true, true, false, true]⟩),
  (⟨true, [false, true, false, false, true]⟩, ⟨true, [true, true, false, false, false]⟩),
  (⟨true, [false, true, false, false, true]⟩, ⟨true, [true, true, true, true, false]⟩),
  (⟨true, [false, true, true, true, true]⟩, ⟨true, [false, true, false, true, false]⟩),
  (⟨true, [false, true, true, true, true]⟩, ⟨true, [false, true, true, false, false]⟩),
  (⟨true, [false, true, true, true, true]⟩, ⟨true, [true, true, false, false, true]⟩),
  (⟨true, [false, true, true, true, true]⟩, ⟨true, [true, true, true, true, true]⟩)]

def inV153439 (β β' : CL) : Bool := Vlist.any (fun p => beqCL p.1 β && beqCL p.2 β')

theorem vtor153439 : ∀ s t : Bool, inV153439 (tcA P153439 td153439 s t) (tcB P153439 td153439 s t) = true
  | false, false => rfl
  | true, false => rfl
  | false, true => rfl
  | true, true => rfl

def invChk (c c' : CL) : Bool :=
  allCL 5 (fun β => allCL 5 (fun β' => beqB (inV153439 (cxor β c) (cxor β' c')) (inV153439 β β')))

theorem inv_of_chk (c c' : CL) (h : invChk c c' = true) :
    ∀ β β' : CL, WF P153439 β → WF P153439 β' → inV153439 (cxor β c) (cxor β' c') = inV153439 β β' := fun β β' w w' =>
  beqB_eq _ _ (allCL_app P153439 _ (allCL_app P153439 _ h β w) β' w')

theorem ne_ofNat (k : Nat) : Int.ofNat (k + 1) ≠ 0 := fun h => Nat.noConfusion (Int.ofNat.inj h)

-- point 1: x = 633737
def tp1 : TP := ⟨PtCert.mkQ (633737) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (489492276) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨false, [false, false, true, true, false]⟩, ⟨false, [true, false, false, true, false]⟩⟩
theorem ok1 : TPok n153439 P153439 inV153439 tp1 :=
  ⟨onE_of_intZ 153439 _ _ rfl, nd_ofZ 153439 _ rfl rfl rfl,
   hc_of_intZ 153439 P153439 _ (PtCert.mkQ (41) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (91) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 2: x = -101761
def tp2 : TP := ⟨PtCert.mkQ (-101761) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (36633960) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨true, [false, false, false, false, false]⟩, ⟨true, [true, true, false, true, false]⟩⟩
theorem ok2 : TPok n153439 P153439 inV153439 tp2 :=
  ⟨onE_of_intZ 153439 _ _ rfl, nd_ofZ 153439 _ rfl rfl rfl,
   hc_of_intZ 153439 P153439 _ (PtCert.mkQ (319) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (20) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 3: x = -3370367/36
def tp3 : TP := ⟨PtCert.mkQ (-3370367) 36 (Nat.succ_pos 35) (-13) (1217077) rfl, PtCert.mkQ (-8034473447) 216 (Nat.succ_pos 215) (-73) (2715354452) rfl, ⟨true, [false, true, false, false, true]⟩, ⟨true, [false, true, true, false, true]⟩⟩
theorem ok3 : TPok n153439 P153439 inV153439 tp3 :=
  ⟨onE_of_intZ 153439 _ _ rfl, nd_ofZ 153439 _ rfl rfl rfl,
   hc_of_intZ 153439 P153439 _ (PtCert.mkQ (91) 6 (Nat.succ_pos 5) (1) (-15) rfl) (PtCert.mkQ (41) 6 (Nat.succ_pos 5) (-1) (7) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

end TP153439

#print axioms TP153439.beqB_eq
#print axioms TP153439.vtor153439
#print axioms TP153439.inv_of_chk
#print axioms TP153439.ne_ofNat
#print axioms TP153439.ok1
#print axioms TP153439.ok2
#print axioms TP153439.ok3
