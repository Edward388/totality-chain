/-
  bsd/TP110589.lean — T39 (goal G289f-4h-5e2/5e3): the image V of E_110589 (32 classes: three Rank3Cert points and E[2])
  and five translation points away from E[2] whose first coordinates span all 32 sign/prime classes, with their
  certificates (points and square roots from tools/g289f4h_tp.py, a computation tool; everything is rechecked here by rfl).
    beqB, beqL, beqCL, inV110589    V-membership by Boolean comparison (no decidability instances)
    vtor110589                       the classes of E[2] lie in V
    tp1 … tp5, ok1 … ok5           the translation points and AssembleN.TPok for each
  Lean 4 core plus bsd/AssembleN, bsd/Tor110589, bsd/PtCertZ.
-/
import bsd.AssembleN
import bsd.Tor110589
import bsd.PtCertZ

set_option maxRecDepth 100000

namespace TP110589
open DetChain LibRing LibRat LibInt QModel QCls SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN
  QModelZ TorGen Tor110589 AssembleN PtCertZ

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
  (⟨false, [false, false, true, false]⟩, ⟨false, [false, true, false, false]⟩),
  (⟨false, [false, false, true, false]⟩, ⟨false, [false, true, false, true]⟩),
  (⟨false, [false, false, true, true]⟩, ⟨false, [false, true, false, false]⟩),
  (⟨false, [false, false, true, true]⟩, ⟨false, [false, true, false, true]⟩),
  (⟨false, [false, true, false, false]⟩, ⟨false, [true, true, false, false]⟩),
  (⟨false, [false, true, false, false]⟩, ⟨false, [true, true, false, true]⟩),
  (⟨false, [false, true, false, true]⟩, ⟨false, [true, true, false, false]⟩),
  (⟨false, [false, true, false, true]⟩, ⟨false, [true, true, false, true]⟩),
  (⟨false, [false, true, true, false]⟩, ⟨false, [true, false, false, false]⟩),
  (⟨false, [false, true, true, false]⟩, ⟨false, [true, false, false, true]⟩),
  (⟨false, [false, true, true, true]⟩, ⟨false, [true, false, false, false]⟩),
  (⟨false, [false, true, true, true]⟩, ⟨false, [true, false, false, true]⟩),
  (⟨true, [false, false, false, false]⟩, ⟨true, [false, true, true, false]⟩),
  (⟨true, [false, false, false, false]⟩, ⟨true, [false, true, true, true]⟩),
  (⟨true, [false, false, false, true]⟩, ⟨true, [false, true, true, false]⟩),
  (⟨true, [false, false, false, true]⟩, ⟨true, [false, true, true, true]⟩),
  (⟨true, [false, false, true, false]⟩, ⟨true, [false, false, true, false]⟩),
  (⟨true, [false, false, true, false]⟩, ⟨true, [false, false, true, true]⟩),
  (⟨true, [false, false, true, true]⟩, ⟨true, [false, false, true, false]⟩),
  (⟨true, [false, false, true, true]⟩, ⟨true, [false, false, true, true]⟩),
  (⟨true, [false, true, false, false]⟩, ⟨true, [true, false, true, false]⟩),
  (⟨true, [false, true, false, false]⟩, ⟨true, [true, false, true, true]⟩),
  (⟨true, [false, true, false, true]⟩, ⟨true, [true, false, true, false]⟩),
  (⟨true, [false, true, false, true]⟩, ⟨true, [true, false, true, true]⟩),
  (⟨true, [false, true, true, false]⟩, ⟨true, [true, true, true, false]⟩),
  (⟨true, [false, true, true, false]⟩, ⟨true, [true, true, true, true]⟩),
  (⟨true, [false, true, true, true]⟩, ⟨true, [true, true, true, false]⟩),
  (⟨true, [false, true, true, true]⟩, ⟨true, [true, true, true, true]⟩)]

def inV110589 (β β' : CL) : Bool := Vlist.any (fun p => beqCL p.1 β && beqCL p.2 β')

theorem vtor110589 : ∀ s t : Bool, inV110589 (tcA P110589 td110589 s t) (tcB P110589 td110589 s t) = true
  | false, false => rfl
  | true, false => rfl
  | false, true => rfl
  | true, true => rfl

def invChk (c c' : CL) : Bool :=
  allCL 4 (fun β => allCL 4 (fun β' => beqB (inV110589 (cxor β c) (cxor β' c')) (inV110589 β β')))

theorem inv_of_chk (c c' : CL) (h : invChk c c' = true) :
    ∀ β β' : CL, WF P110589 β → WF P110589 β' → inV110589 (cxor β c) (cxor β' c') = inV110589 β β' := fun β β' w w' =>
  beqB_eq _ _ (allCL_app P110589 _ (allCL_app P110589 _ h β w) β' w')

theorem ne_ofNat (k : Nat) : Int.ofNat (k + 1) ≠ 0 := fun h => Nat.noConfusion (Int.ofNat.inj h)

-- point 1: x = 111747
def tp1 : TP := ⟨PtCert.mkQ (111747) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (5363856) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨false, [false, true, false, false]⟩, ⟨false, [true, true, false, true]⟩⟩
theorem ok1 : TPok n110589 P110589 inV110589 tp1 :=
  ⟨onE_of_intZ 110589 _ _ rfl, nd_ofZ 110589 _ rfl rfl rfl,
   hc_of_intZ 110589 P110589 _ (PtCert.mkQ (193) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (1) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 2: x = -109443
def tp2 : TP := ⟨PtCert.mkQ (-109443) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (5253264) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨true, [false, true, false, false]⟩, ⟨true, [true, false, true, false]⟩⟩
theorem ok2 : TPok n110589 P110589 inV110589 tp2 :=
  ⟨onE_of_intZ 110589 _ _ rfl, nd_ofZ 110589 _ rfl rfl rfl,
   hc_of_intZ 110589 P110589 _ (PtCert.mkQ (191) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (24) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 3: x = 21233088
def tp3 : TP := ⟨PtCert.mkQ (21233088) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (-97839415368) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨false, [false, false, true, true]⟩, ⟨false, [false, true, false, true]⟩⟩
theorem ok3 : TPok n110589 P110589 inV110589 tp3 :=
  ⟨onE_of_intZ 110589 _ _ rfl, nd_ofZ 110589 _ rfl rfl rfl,
   hc_of_intZ 110589 P110589 _ (PtCert.mkQ (24) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (191) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 4: x = 710734273/2304
def tp4 : TP := ⟨PtCert.mkQ (710734273) 2304 (Nat.succ_pos 2303) (-959) (295830802) rfl, PtCert.mkQ (17688431996767) 110592 (Nat.succ_pos 110591) (44191) (-7068047402788) rfl, ⟨false, [false, false, false, true]⟩, ⟨false, [false, false, false, true]⟩⟩
theorem ok4 : TPok n110589 P110589 inV110589 tp4 :=
  ⟨onE_of_intZ 110589 _ _ rfl, nd_ofZ 110589 _ rfl rfl rfl,
   hc_of_intZ 110589 P110589 _ (PtCert.mkQ (1919) 48 (Nat.succ_pos 47) (-1) (40) rfl) (PtCert.mkQ (1537) 48 (Nat.succ_pos 47) (1) (-32) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

end TP110589

#print axioms TP110589.beqB_eq
#print axioms TP110589.vtor110589
#print axioms TP110589.inv_of_chk
#print axioms TP110589.ne_ofNat
#print axioms TP110589.ok1
#print axioms TP110589.ok2
#print axioms TP110589.ok3
#print axioms TP110589.ok4
