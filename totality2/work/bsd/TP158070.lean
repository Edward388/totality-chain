/-
  bsd/TP158070.lean — T39 (goal G289f-4h-5e2/5e3): the image V of E_158070 (32 classes: three Rank3Cert points and E[2])
  and five translation points away from E[2] whose first coordinates span all 32 sign/prime classes, with their
  certificates (points and square roots from tools/g289f4h_tp.py, a computation tool; everything is rechecked here by rfl).
    beqB, beqL, beqCL, inV158070    V-membership by Boolean comparison (no decidability instances)
    vtor158070                       the classes of E[2] lie in V
    tp1 … tp5, ok1 … ok5           the translation points and AssembleN.TPok for each
  Lean 4 core plus bsd/AssembleN, bsd/Tor158070, bsd/PtCertZ.
-/
import bsd.AssembleN
import bsd.Tor158070
import bsd.PtCertZ

set_option maxRecDepth 100000

namespace TP158070
open DetChain LibRing LibRat LibInt QModel QCls SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN
  QModelZ TorGen Tor158070 AssembleN PtCertZ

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
  (⟨false, [false, false, false, false, true]⟩, ⟨false, [true, true, true, true, false]⟩),
  (⟨false, [false, false, false, true, false]⟩, ⟨false, [true, true, false, false, false]⟩),
  (⟨false, [false, false, false, true, true]⟩, ⟨false, [false, false, true, true, false]⟩),
  (⟨false, [false, false, true, false, false]⟩, ⟨false, [false, true, true, false, false]⟩),
  (⟨false, [false, false, true, false, true]⟩, ⟨false, [true, false, false, true, false]⟩),
  (⟨false, [false, false, true, true, false]⟩, ⟨false, [true, false, true, false, false]⟩),
  (⟨false, [false, false, true, true, true]⟩, ⟨false, [false, true, false, true, false]⟩),
  (⟨false, [true, true, false, false, false]⟩, ⟨false, [true, true, false, true, false]⟩),
  (⟨false, [true, true, false, false, true]⟩, ⟨false, [false, false, true, false, false]⟩),
  (⟨false, [true, true, false, true, false]⟩, ⟨false, [false, false, false, true, false]⟩),
  (⟨false, [true, true, false, true, true]⟩, ⟨false, [true, true, true, false, false]⟩),
  (⟨false, [true, true, true, false, false]⟩, ⟨false, [true, false, true, true, false]⟩),
  (⟨false, [true, true, true, false, true]⟩, ⟨false, [false, true, false, false, false]⟩),
  (⟨false, [true, true, true, true, false]⟩, ⟨false, [false, true, true, true, false]⟩),
  (⟨false, [true, true, true, true, true]⟩, ⟨false, [true, false, false, false, false]⟩),
  (⟨true, [false, false, false, false, false]⟩, ⟨true, [true, true, true, true, true]⟩),
  (⟨true, [false, false, false, false, true]⟩, ⟨true, [false, false, false, false, true]⟩),
  (⟨true, [false, false, false, true, false]⟩, ⟨true, [false, false, true, true, true]⟩),
  (⟨true, [false, false, false, true, true]⟩, ⟨true, [true, true, false, false, true]⟩),
  (⟨true, [false, false, true, false, false]⟩, ⟨true, [true, false, false, true, true]⟩),
  (⟨true, [false, false, true, false, true]⟩, ⟨true, [false, true, true, false, true]⟩),
  (⟨true, [false, false, true, true, false]⟩, ⟨true, [false, true, false, true, true]⟩),
  (⟨true, [false, false, true, true, true]⟩, ⟨true, [true, false, true, false, true]⟩),
  (⟨true, [true, true, false, false, false]⟩, ⟨true, [false, false, true, false, true]⟩),
  (⟨true, [true, true, false, false, true]⟩, ⟨true, [true, true, false, true, true]⟩),
  (⟨true, [true, true, false, true, false]⟩, ⟨true, [true, true, true, false, true]⟩),
  (⟨true, [true, true, false, true, true]⟩, ⟨true, [false, false, false, true, true]⟩),
  (⟨true, [true, true, true, false, false]⟩, ⟨true, [false, true, false, false, true]⟩),
  (⟨true, [true, true, true, false, true]⟩, ⟨true, [true, false, true, true, true]⟩),
  (⟨true, [true, true, true, true, false]⟩, ⟨true, [true, false, false, false, true]⟩),
  (⟨true, [true, true, true, true, true]⟩, ⟨true, [false, true, true, true, true]⟩)]

def inV158070 (β β' : CL) : Bool := Vlist.any (fun p => beqCL p.1 β && beqCL p.2 β')

theorem vtor158070 : ∀ s t : Bool, inV158070 (tcA P158070 td158070 s t) (tcB P158070 td158070 s t) = true
  | false, false => rfl
  | true, false => rfl
  | false, true => rfl
  | true, true => rfl

def invChk (c c' : CL) : Bool :=
  allCL 5 (fun β => allCL 5 (fun β' => beqB (inV158070 (cxor β c) (cxor β' c')) (inV158070 β β')))

theorem inv_of_chk (c c' : CL) (h : invChk c c' = true) :
    ∀ β β' : CL, WF P158070 β → WF P158070 β' → inV158070 (cxor β c) (cxor β' c') = inV158070 β β' := fun β β' w w' =>
  beqB_eq _ _ (allCL_app P158070 _ (allCL_app P158070 _ h β w) β' w')

theorem ne_ofNat (k : Nat) : Int.ofNat (k + 1) ≠ 0 := fun h => Nat.noConfusion (Int.ofNat.inj h)

-- point 1: x = 178605
def tp1 : TP := ⟨PtCert.mkQ (178605) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (35139825) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨false, [false, false, true, false, false]⟩, ⟨false, [false, true, true, false, false]⟩⟩
theorem ok1 : TPok n158070 P158070 inV158070 tp1 :=
  ⟨onE_of_intZ 158070 _ _ rfl, nd_ofZ 158070 _ rfl rfl rfl,
   hc_of_intZ 158070 P158070 _ (PtCert.mkQ (189) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (37) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 2: x = 332706
def tp2 : TP := ⟨PtCert.mkQ (332706) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (168864696) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨false, [true, true, false, true, false]⟩, ⟨false, [false, false, false, true, false]⟩⟩
theorem ok2 : TPok n158070 P158070 inV158070 tp2 :=
  ⟨onE_of_intZ 158070 _ _ rfl, nd_ofZ 158070 _ rfl rfl rfl,
   hc_of_intZ 158070 P158070 _ (PtCert.mkQ (71) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (126) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 3: x = 542124
def tp3 : TP := ⟨PtCert.mkQ (542124) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (381816468) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨false, [false, false, false, true, false]⟩, ⟨false, [true, true, false, false, false]⟩⟩
theorem ok3 : TPok n158070 P158070 inV158070 tp3 :=
  ⟨onE_of_intZ 158070 _ _ rfl, nd_ofZ 158070 _ rfl rfl rfl,
   hc_of_intZ 158070 P158070 _ (PtCert.mkQ (222) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (253) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 4: x = -9505755/169
def tp4 : TP := ⟨PtCert.mkQ (-9505755) 169 (Nat.succ_pos 168) (-14) (787459) rfl, PtCert.mkQ (-76971719475) 2197 (Nat.succ_pos 2196) (-402) (14084037883) rfl, ⟨true, [false, false, true, false, true]⟩, ⟨true, [false, true, true, false, true]⟩⟩
theorem ok4 : TPok n158070 P158070 inV158070 tp4 :=
  ⟨onE_of_intZ 158070 _ _ rfl, nd_ofZ 158070 _ rfl rfl rfl,
   hc_of_intZ 158070 P158070 _ (PtCert.mkQ (63) 13 (Nat.succ_pos 12) (6) (-29) rfl) (PtCert.mkQ (71) 13 (Nat.succ_pos 12) (-2) (11) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 5: x = 195901420/441
def tp5 : TP := ⟨PtCert.mkQ (195901420) 441 (Nat.succ_pos 440) (43) (-19101499) rfl, PtCert.mkQ (-2562465920300) 9261 (Nat.succ_pos 9260) (-2710) (749841555341) rfl, ⟨false, [false, false, true, false, true]⟩, ⟨false, [true, false, false, true, false]⟩⟩
theorem ok5 : TPok n158070 P158070 inV158070 tp5 :=
  ⟨onE_of_intZ 158070 _ _ rfl, nd_ofZ 158070 _ rfl rfl rfl,
   hc_of_intZ 158070 P158070 _ (PtCert.mkQ (286) 21 (Nat.succ_pos 20) (-8) (109) rfl) (PtCert.mkQ (2395) 21 (Nat.succ_pos 20) (1) (-114) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

end TP158070

#print axioms TP158070.beqB_eq
#print axioms TP158070.vtor158070
#print axioms TP158070.inv_of_chk
#print axioms TP158070.ne_ofNat
#print axioms TP158070.ok1
#print axioms TP158070.ok2
#print axioms TP158070.ok3
#print axioms TP158070.ok4
#print axioms TP158070.ok5
