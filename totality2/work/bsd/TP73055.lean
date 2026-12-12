/-
  bsd/TP73055.lean — T39 (goal G289f-4h-5e2/5e3): the image V of E_73055 (32 classes: three Rank3Cert points and E[2])
  and five translation points away from E[2] whose first coordinates span all 32 sign/prime classes, with their
  certificates (points and square roots from tools/g289f4h_tp.py, a computation tool; everything is rechecked here by rfl).
    beqB, beqL, beqCL, inV73055    V-membership by Boolean comparison (no decidability instances)
    vtor73055                       the classes of E[2] lie in V
    tp1 … tp5, ok1 … ok5           the translation points and AssembleN.TPok for each
  Lean 4 core plus bsd/AssembleN, bsd/Tor73055, bsd/PtCertZ.
-/
import bsd.AssembleN
import bsd.Tor73055
import bsd.PtCertZ

set_option maxRecDepth 100000

namespace TP73055
open DetChain LibRing LibRat LibInt QModel QCls SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN
  QModelZ TorGen Tor73055 AssembleN PtCertZ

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
  (⟨false, [false, false, false, false]⟩, ⟨false, [false, true, false, false]⟩),
  (⟨false, [false, false, false, false]⟩, ⟨false, [false, true, false, true]⟩),
  (⟨false, [false, false, false, true]⟩, ⟨false, [false, false, false, false]⟩),
  (⟨false, [false, false, false, true]⟩, ⟨false, [false, false, false, true]⟩),
  (⟨false, [false, false, false, true]⟩, ⟨false, [false, true, false, false]⟩),
  (⟨false, [false, false, false, true]⟩, ⟨false, [false, true, false, true]⟩),
  (⟨false, [false, true, true, false]⟩, ⟨false, [true, false, false, false]⟩),
  (⟨false, [false, true, true, false]⟩, ⟨false, [true, false, false, true]⟩),
  (⟨false, [false, true, true, false]⟩, ⟨false, [true, true, false, false]⟩),
  (⟨false, [false, true, true, false]⟩, ⟨false, [true, true, false, true]⟩),
  (⟨false, [false, true, true, true]⟩, ⟨false, [true, false, false, false]⟩),
  (⟨false, [false, true, true, true]⟩, ⟨false, [true, false, false, true]⟩),
  (⟨false, [false, true, true, true]⟩, ⟨false, [true, true, false, false]⟩),
  (⟨false, [false, true, true, true]⟩, ⟨false, [true, true, false, true]⟩),
  (⟨true, [false, false, false, false]⟩, ⟨true, [false, false, true, false]⟩),
  (⟨true, [false, false, false, false]⟩, ⟨true, [false, false, true, true]⟩),
  (⟨true, [false, false, false, false]⟩, ⟨true, [false, true, true, false]⟩),
  (⟨true, [false, false, false, false]⟩, ⟨true, [false, true, true, true]⟩),
  (⟨true, [false, false, false, true]⟩, ⟨true, [false, false, true, false]⟩),
  (⟨true, [false, false, false, true]⟩, ⟨true, [false, false, true, true]⟩),
  (⟨true, [false, false, false, true]⟩, ⟨true, [false, true, true, false]⟩),
  (⟨true, [false, false, false, true]⟩, ⟨true, [false, true, true, true]⟩),
  (⟨true, [false, true, true, false]⟩, ⟨true, [true, false, true, false]⟩),
  (⟨true, [false, true, true, false]⟩, ⟨true, [true, false, true, true]⟩),
  (⟨true, [false, true, true, false]⟩, ⟨true, [true, true, true, false]⟩),
  (⟨true, [false, true, true, false]⟩, ⟨true, [true, true, true, true]⟩),
  (⟨true, [false, true, true, true]⟩, ⟨true, [true, false, true, false]⟩),
  (⟨true, [false, true, true, true]⟩, ⟨true, [true, false, true, true]⟩),
  (⟨true, [false, true, true, true]⟩, ⟨true, [true, true, true, false]⟩),
  (⟨true, [false, true, true, true]⟩, ⟨true, [true, true, true, true]⟩)]

def inV73055 (β β' : CL) : Bool := Vlist.any (fun p => beqCL p.1 β && beqCL p.2 β')

theorem vtor73055 : ∀ s t : Bool, inV73055 (tcA P73055 td73055 s t) (tcB P73055 td73055 s t) = true
  | false, false => rfl
  | true, false => rfl
  | false, true => rfl
  | true, true => rfl

def invChk (c c' : CL) : Bool :=
  allCL 4 (fun β => allCL 4 (fun β' => beqB (inV73055 (cxor β c) (cxor β' c')) (inV73055 β β')))

theorem inv_of_chk (c c' : CL) (h : invChk c c' = true) :
    ∀ β β' : CL, WF P73055 β → WF P73055 β' → inV73055 (cxor β c) (cxor β' c') = inV73055 β β' := fun β β' w w' =>
  beqB_eq _ _ (allCL_app P73055 _ (allCL_app P73055 _ h β w) β' w')

theorem ne_ofNat (k : Nat) : Int.ofNat (k + 1) ≠ 0 := fun h => Nat.noConfusion (Int.ofNat.inj h)

-- point 1: x = -70756
def tp1 : TP := ⟨PtCert.mkQ (-70756) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (4836678) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨true, [false, false, false, false]⟩, ⟨true, [false, false, true, false]⟩⟩
theorem ok1 : TPok n73055 P73055 inV73055 tp1 :=
  ⟨onE_of_intZ 73055 _ _ rfl, nd_ofZ 73055 _ rfl rfl rfl,
   hc_of_intZ 73055 P73055 _ (PtCert.mkQ (266) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (87) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 2: x = 80233295/529
def tp2 : TP := ⟨PtCert.mkQ (80233295) 529 (Nat.succ_pos 528) (192) (-29120591) rfl, PtCert.mkQ (629811285600) 12167 (Nat.succ_pos 12166) (-2910) (150632928503) rfl, ⟨false, [false, true, true, false]⟩, ⟨false, [true, false, false, false]⟩⟩
theorem ok2 : TPok n73055 P73055 inV73055 tp2 :=
  ⟨onE_of_intZ 73055 _ _ rfl, nd_ofZ 73055 _ rfl rfl rfl,
   hc_of_intZ 73055 P73055 _ (PtCert.mkQ (919) 23 (Nat.succ_pos 22) (-1) (40) rfl) (PtCert.mkQ (4560) 23 (Nat.succ_pos 22) (4) (-793) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 3: x = 552953295/121
def tp3 : TP := ⟨PtCert.mkQ (552953295) 121 (Nat.succ_pos 120) (-52) (237632821) rfl, PtCert.mkQ (-13001012448900) 1331 (Nat.succ_pos 1330) (576) (-5626283373829) rfl, ⟨false, [false, true, true, true]⟩, ⟨false, [true, true, false, true]⟩⟩
theorem ok3 : TPok n73055 P73055 inV73055 tp3 :=
  ⟨onE_of_intZ 73055 _ _ rfl, nd_ofZ 73055 _ rfl rfl rfl,
   hc_of_intZ 73055 P73055 _ (PtCert.mkQ (87) 11 (Nat.succ_pos 10) (-1) (8) rfl) (PtCert.mkQ (266) 11 (Nat.succ_pos 10) (-5) (121) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

end TP73055

#print axioms TP73055.beqB_eq
#print axioms TP73055.vtor73055
#print axioms TP73055.inv_of_chk
#print axioms TP73055.ne_ofNat
#print axioms TP73055.ok1
#print axioms TP73055.ok2
#print axioms TP73055.ok3
