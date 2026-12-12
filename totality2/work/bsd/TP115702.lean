/-
  bsd/TP115702.lean — T39 (goal G289f-4h-5e2/5e3): the image V of E_115702 (32 classes: three Rank3Cert points and E[2])
  and five translation points away from E[2] whose first coordinates span all 32 sign/prime classes, with their
  certificates (points and square roots from tools/g289f4h_tp.py, a computation tool; everything is rechecked here by rfl).
    beqB, beqL, beqCL, inV115702    V-membership by Boolean comparison (no decidability instances)
    vtor115702                       the classes of E[2] lie in V
    tp1 … tp5, ok1 … ok5           the translation points and AssembleN.TPok for each
  Lean 4 core plus bsd/AssembleN, bsd/Tor115702, bsd/PtCertZ.
-/
import bsd.AssembleN
import bsd.Tor115702
import bsd.PtCertZ

set_option maxRecDepth 100000

namespace TP115702
open DetChain LibRing LibRat LibInt QModel QCls SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN
  QModelZ TorGen Tor115702 AssembleN PtCertZ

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
  (⟨false, [false, false, false, false]⟩, ⟨false, [false, true, true, false]⟩),
  (⟨false, [false, false, false, true]⟩, ⟨false, [true, false, false, true]⟩),
  (⟨false, [false, false, false, true]⟩, ⟨false, [true, true, true, true]⟩),
  (⟨false, [false, true, true, false]⟩, ⟨false, [false, false, false, false]⟩),
  (⟨false, [false, true, true, false]⟩, ⟨false, [false, true, true, false]⟩),
  (⟨false, [false, true, true, true]⟩, ⟨false, [true, false, false, true]⟩),
  (⟨false, [false, true, true, true]⟩, ⟨false, [true, true, true, true]⟩),
  (⟨false, [true, false, false, false]⟩, ⟨false, [false, false, false, true]⟩),
  (⟨false, [true, false, false, false]⟩, ⟨false, [false, true, true, true]⟩),
  (⟨false, [true, false, false, true]⟩, ⟨false, [true, false, false, false]⟩),
  (⟨false, [true, false, false, true]⟩, ⟨false, [true, true, true, false]⟩),
  (⟨false, [true, true, true, false]⟩, ⟨false, [false, false, false, true]⟩),
  (⟨false, [true, true, true, false]⟩, ⟨false, [false, true, true, true]⟩),
  (⟨false, [true, true, true, true]⟩, ⟨false, [true, false, false, false]⟩),
  (⟨false, [true, true, true, true]⟩, ⟨false, [true, true, true, false]⟩),
  (⟨true, [false, false, false, false]⟩, ⟨true, [true, false, false, true]⟩),
  (⟨true, [false, false, false, false]⟩, ⟨true, [true, true, true, true]⟩),
  (⟨true, [false, false, false, true]⟩, ⟨true, [false, false, false, false]⟩),
  (⟨true, [false, false, false, true]⟩, ⟨true, [false, true, true, false]⟩),
  (⟨true, [false, true, true, false]⟩, ⟨true, [true, false, false, true]⟩),
  (⟨true, [false, true, true, false]⟩, ⟨true, [true, true, true, true]⟩),
  (⟨true, [false, true, true, true]⟩, ⟨true, [false, false, false, false]⟩),
  (⟨true, [false, true, true, true]⟩, ⟨true, [false, true, true, false]⟩),
  (⟨true, [true, false, false, false]⟩, ⟨true, [true, false, false, false]⟩),
  (⟨true, [true, false, false, false]⟩, ⟨true, [true, true, true, false]⟩),
  (⟨true, [true, false, false, true]⟩, ⟨true, [false, false, false, true]⟩),
  (⟨true, [true, false, false, true]⟩, ⟨true, [false, true, true, true]⟩),
  (⟨true, [true, true, true, false]⟩, ⟨true, [true, false, false, false]⟩),
  (⟨true, [true, true, true, false]⟩, ⟨true, [true, true, true, false]⟩),
  (⟨true, [true, true, true, true]⟩, ⟨true, [false, false, false, true]⟩),
  (⟨true, [true, true, true, true]⟩, ⟨true, [false, true, true, true]⟩)]

def inV115702 (β β' : CL) : Bool := Vlist.any (fun p => beqCL p.1 β && beqCL p.2 β')

theorem vtor115702 : ∀ s t : Bool, inV115702 (tcA P115702 td115702 s t) (tcB P115702 td115702 s t) = true
  | false, false => rfl
  | true, false => rfl
  | false, true => rfl
  | true, true => rfl

def invChk (c c' : CL) : Bool :=
  allCL 4 (fun β => allCL 4 (fun β' => beqB (inV115702 (cxor β c) (cxor β' c')) (inV115702 β β')))

theorem inv_of_chk (c c' : CL) (h : invChk c c' = true) :
    ∀ β β' : CL, WF P115702 β → WF P115702 β' → inV115702 (cxor β c) (cxor β' c') = inV115702 β β' := fun β β' w w' =>
  beqB_eq _ _ (allCL_app P115702 _ (allCL_app P115702 _ h β w) β' w')

theorem ne_ofNat (k : Nat) : Int.ofNat (k + 1) ≠ 0 := fun h => Nat.noConfusion (Int.ofNat.inj h)

-- point 1: x = 124002
def tp1 : TP := ⟨PtCert.mkQ (124002) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (15706920) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨false, [true, false, false, false]⟩, ⟨false, [false, false, false, true]⟩⟩
theorem ok1 : TPok n115702 P115702 inV115702 tp1 :=
  ⟨onE_of_intZ 115702 _ _ rfl, nd_ofZ 115702 _ rfl rfl rfl,
   hc_of_intZ 115702 P115702 _ (PtCert.mkQ (249) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (10) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 2: x = -542882/9
def tp2 : TP := ⟨PtCert.mkQ (-542882) 9 (Nat.succ_pos 8) (-4) (241281) rfl, PtCert.mkQ (654730280) 27 (Nat.succ_pos 26) (8) (-193994157) rfl, ⟨true, [true, false, false, false]⟩, ⟨true, [true, false, false, false]⟩⟩
theorem ok2 : TPok n115702 P115702 inV115702 tp2 :=
  ⟨onE_of_intZ 115702 _ _ rfl, nd_ofZ 115702 _ rfl rfl rfl,
   hc_of_intZ 115702 P115702 _ (PtCert.mkQ (521) 3 (Nat.succ_pos 2) (-1) (174) rfl) (PtCert.mkQ (890) 3 (Nat.succ_pos 2) (-1) (297) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 3: x = 127093750
def tp3 : TP := ⟨PtCert.mkQ (127093750) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (1432801776000) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨false, [true, false, false, true]⟩, ⟨false, [true, false, false, false]⟩⟩
theorem ok3 : TPok n115702 P115702 inV115702 tp3 :=
  ⟨onE_of_intZ 115702 _ _ rfl, nd_ofZ 115702 _ rfl rfl rfl,
   hc_of_intZ 115702 P115702 _ (PtCert.mkQ (875) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (7968) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 4: x = 83536844/25
def tp4 : TP := ⟨PtCert.mkQ (83536844) 25 (Nat.succ_pos 24) (4) (-13365895) rfl, PtCert.mkQ (-763056309828) 125 (Nat.succ_pos 124) (-8) (48835603829) rfl, ⟨false, [false, true, true, true]⟩, ⟨false, [true, false, false, true]⟩⟩
theorem ok4 : TPok n115702 P115702 inV115702 tp4 :=
  ⟨onE_of_intZ 115702 _ _ rfl, nd_ofZ 115702 _ rfl rfl rfl,
   hc_of_intZ 115702 P115702 _ (PtCert.mkQ (38) 5 (Nat.succ_pos 4) (2) (-15) rfl) (PtCert.mkQ (697) 5 (Nat.succ_pos 4) (-2) (279) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

end TP115702

#print axioms TP115702.beqB_eq
#print axioms TP115702.vtor115702
#print axioms TP115702.inv_of_chk
#print axioms TP115702.ne_ofNat
#print axioms TP115702.ok1
#print axioms TP115702.ok2
#print axioms TP115702.ok3
#print axioms TP115702.ok4
