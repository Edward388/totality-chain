/-
  bsd/TP153510.lean — T39 (goal G289f-4h-5e2/5e3): the image V of E_153510 (32 classes: three Rank3Cert points and E[2])
  and five translation points away from E[2] whose first coordinates span all 32 sign/prime classes, with their
  certificates (points and square roots from tools/g289f4h_tp.py, a computation tool; everything is rechecked here by rfl).
    beqB, beqL, beqCL, inV153510    V-membership by Boolean comparison (no decidability instances)
    vtor153510                       the classes of E[2] lie in V
    tp1 … tp5, ok1 … ok5           the translation points and AssembleN.TPok for each
  Lean 4 core plus bsd/AssembleN, bsd/Tor153510, bsd/PtCertZ.
-/
import bsd.AssembleN
import bsd.Tor153510
import bsd.PtCertZ

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace TP153510
open DetChain LibRing LibRat LibInt QModel QCls SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN
  QModelZ TorGen Tor153510 AssembleN PtCertZ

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
  (⟨false, [false, false, false, false, false, false]⟩, ⟨false, [false, false, false, false, false, false]⟩),
  (⟨false, [false, false, false, true, true, false]⟩, ⟨false, [true, true, true, false, false, true]⟩),
  (⟨false, [false, false, true, false, true, false]⟩, ⟨false, [false, false, true, false, true, true]⟩),
  (⟨false, [false, false, true, true, false, false]⟩, ⟨false, [true, true, false, false, true, false]⟩),
  (⟨false, [false, true, false, false, true, false]⟩, ⟨false, [true, false, false, false, false, true]⟩),
  (⟨false, [false, true, false, true, false, false]⟩, ⟨false, [false, true, true, false, false, false]⟩),
  (⟨false, [false, true, true, false, false, false]⟩, ⟨false, [true, false, true, false, true, false]⟩),
  (⟨false, [false, true, true, true, true, false]⟩, ⟨false, [false, true, false, false, true, true]⟩),
  (⟨false, [true, false, false, false, false, true]⟩, ⟨false, [true, true, false, false, true, true]⟩),
  (⟨false, [true, false, false, true, true, true]⟩, ⟨false, [false, false, true, false, true, false]⟩),
  (⟨false, [true, false, true, false, true, true]⟩, ⟨false, [true, true, true, false, false, false]⟩),
  (⟨false, [true, false, true, true, false, true]⟩, ⟨false, [false, false, false, false, false, true]⟩),
  (⟨false, [true, true, false, false, true, true]⟩, ⟨false, [false, true, false, false, true, false]⟩),
  (⟨false, [true, true, false, true, false, true]⟩, ⟨false, [true, false, true, false, true, true]⟩),
  (⟨false, [true, true, true, false, false, true]⟩, ⟨false, [false, true, true, false, false, true]⟩),
  (⟨false, [true, true, true, true, true, true]⟩, ⟨false, [true, false, false, false, false, false]⟩),
  (⟨true, [false, false, false, false, false, false]⟩, ⟨true, [true, true, true, true, true, true]⟩),
  (⟨true, [false, false, false, true, true, false]⟩, ⟨true, [false, false, false, true, true, false]⟩),
  (⟨true, [false, false, true, false, true, false]⟩, ⟨true, [true, true, false, true, false, false]⟩),
  (⟨true, [false, false, true, true, false, false]⟩, ⟨true, [false, false, true, true, false, true]⟩),
  (⟨true, [false, true, false, false, true, false]⟩, ⟨true, [false, true, true, true, true, false]⟩),
  (⟨true, [false, true, false, true, false, false]⟩, ⟨true, [true, false, false, true, true, true]⟩),
  (⟨true, [false, true, true, false, false, false]⟩, ⟨true, [false, true, false, true, false, true]⟩),
  (⟨true, [false, true, true, true, true, false]⟩, ⟨true, [true, false, true, true, false, false]⟩),
  (⟨true, [true, false, false, false, false, true]⟩, ⟨true, [false, false, true, true, false, false]⟩),
  (⟨true, [true, false, false, true, true, true]⟩, ⟨true, [true, true, false, true, false, true]⟩),
  (⟨true, [true, false, true, false, true, true]⟩, ⟨true, [false, false, false, true, true, true]⟩),
  (⟨true, [true, false, true, true, false, true]⟩, ⟨true, [true, true, true, true, true, false]⟩),
  (⟨true, [true, true, false, false, true, true]⟩, ⟨true, [true, false, true, true, false, true]⟩),
  (⟨true, [true, true, false, true, false, true]⟩, ⟨true, [false, true, false, true, false, false]⟩),
  (⟨true, [true, true, true, false, false, true]⟩, ⟨true, [true, false, false, true, true, false]⟩),
  (⟨true, [true, true, true, true, true, true]⟩, ⟨true, [false, true, true, true, true, true]⟩)]

def inV153510 (β β' : CL) : Bool := Vlist.any (fun p => beqCL p.1 β && beqCL p.2 β')

theorem vtor153510 : ∀ s t : Bool, inV153510 (tcA P153510 td153510 s t) (tcB P153510 td153510 s t) = true
  | false, false => rfl
  | true, false => rfl
  | false, true => rfl
  | true, true => rfl

def invChk (c c' : CL) : Bool :=
  allCL 6 (fun β => allCL 6 (fun β' => beqB (inV153510 (cxor β c) (cxor β' c')) (inV153510 β β')))

theorem inv_of_chk (c c' : CL) (h : invChk c c' = true) :
    ∀ β β' : CL, WF P153510 β → WF P153510 β' → inV153510 (cxor β c) (cxor β' c') = inV153510 β β' := fun β β' w w' =>
  beqB_eq _ _ (allCL_app P153510 _ (allCL_app P153510 _ h β w) β' w')

theorem ne_ofNat (k : Nat) : Int.ofNat (k + 1) ≠ 0 := fun h => Nat.noConfusion (Int.ofNat.inj h)

-- point 1: x = -1806
def tp1 : TP := ⟨PtCert.mkQ (-1806) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (6523272) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨true, [true, true, false, true, false, true]⟩, ⟨true, [false, true, false, true, false, false]⟩⟩
theorem ok1 : TPok n153510 P153510 inV153510 tp1 :=
  ⟨onE_of_intZ 153510 _ _ rfl, nd_ofZ 153510 _ rfl rfl rfl,
   hc_of_intZ 153510 P153510 _ (PtCert.mkQ (1) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (86) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 2: x = 189525
def tp2 : TP := ⟨PtCert.mkQ (189525) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (48388725) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨false, [false, true, false, true, false, false]⟩, ⟨false, [false, true, true, false, false, false]⟩⟩
theorem ok2 : TPok n153510 P153510 inV153510 tp2 :=
  ⟨onE_of_intZ 153510 _ _ rfl, nd_ofZ 153510 _ rfl rfl rfl,
   hc_of_intZ 153510 P153510 _ (PtCert.mkQ (95) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (49) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 3: x = 277440
def tp3 : TP := ⟨PtCert.mkQ (277440) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (121726800) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨false, [false, true, true, false, false, false]⟩, ⟨false, [true, false, true, false, true, false]⟩⟩
theorem ok3 : TPok n153510 P153510 inV153510 tp3 :=
  ⟨onE_of_intZ 153510 _ _ rfl, nd_ofZ 153510 _ rfl rfl rfl,
   hc_of_intZ 153510 P153510 _ (PtCert.mkQ (136) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (27) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 4: x = 157165
def tp4 : TP := ⟨PtCert.mkQ (157165) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (-13359025) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨false, [false, false, true, false, true, false]⟩, ⟨false, [false, false, true, false, true, true]⟩⟩
theorem ok4 : TPok n153510 P153510 inV153510 tp4 :=
  ⟨onE_of_intZ 153510 _ _ rfl, nd_ofZ 153510 _ rfl rfl rfl,
   hc_of_intZ 153510 P153510 _ (PtCert.mkQ (43) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (1) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 5: x = -149940
def tp5 : TP := ⟨PtCert.mkQ (-149940) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (-12744900) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨true, [false, false, true, false, true, false]⟩, ⟨true, [true, true, false, true, false, false]⟩⟩
theorem ok5 : TPok n153510 P153510 inV153510 tp5 :=
  ⟨onE_of_intZ 153510 _ _ rfl, nd_ofZ 153510 _ rfl rfl rfl,
   hc_of_intZ 153510 P153510 _ (PtCert.mkQ (42) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (85) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

end TP153510

#print axioms TP153510.beqB_eq
#print axioms TP153510.vtor153510
#print axioms TP153510.inv_of_chk
#print axioms TP153510.ne_ofNat
#print axioms TP153510.ok1
#print axioms TP153510.ok2
#print axioms TP153510.ok3
#print axioms TP153510.ok4
#print axioms TP153510.ok5
