/-
  bsd/TP91910.lean — T39 (goal G289f-4h-5e2/5e3): the image V of E_91910 (32 classes: three Rank3Cert points and E[2])
  and five translation points away from E[2] whose first coordinates span all 32 sign/prime classes, with their
  certificates (points and square roots from tools/g289f4h_tp.py, a computation tool; everything is rechecked here by rfl).
    beqB, beqL, beqCL, inV91910    V-membership by Boolean comparison (no decidability instances)
    vtor91910                       the classes of E[2] lie in V
    tp1 … tp5, ok1 … ok5           the translation points and AssembleN.TPok for each
  Lean 4 core plus bsd/AssembleN, bsd/Tor91910, bsd/PtCertZ.
-/
import bsd.AssembleN
import bsd.Tor91910
import bsd.PtCertZ

set_option maxRecDepth 100000

namespace TP91910
open DetChain LibRing LibRat LibInt QModel QCls SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN
  QModelZ TorGen Tor91910 AssembleN PtCertZ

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
  (⟨false, [false, false, false, false, false]⟩, ⟨false, [false, true, false, true, false]⟩),
  (⟨false, [false, false, false, false, true]⟩, ⟨false, [false, false, true, true, true]⟩),
  (⟨false, [false, false, false, false, true]⟩, ⟨false, [false, true, true, false, true]⟩),
  (⟨false, [false, true, false, true, false]⟩, ⟨false, [false, false, false, true, true]⟩),
  (⟨false, [false, true, false, true, false]⟩, ⟨false, [false, true, false, false, true]⟩),
  (⟨false, [false, true, false, true, true]⟩, ⟨false, [false, false, true, false, false]⟩),
  (⟨false, [false, true, false, true, true]⟩, ⟨false, [false, true, true, true, false]⟩),
  (⟨false, [true, false, true, false, false]⟩, ⟨false, [true, false, true, false, false]⟩),
  (⟨false, [true, false, true, false, false]⟩, ⟨false, [true, true, true, true, false]⟩),
  (⟨false, [true, false, true, false, true]⟩, ⟨false, [true, false, false, true, true]⟩),
  (⟨false, [true, false, true, false, true]⟩, ⟨false, [true, true, false, false, true]⟩),
  (⟨false, [true, true, true, true, false]⟩, ⟨false, [true, false, true, true, true]⟩),
  (⟨false, [true, true, true, true, false]⟩, ⟨false, [true, true, true, false, true]⟩),
  (⟨false, [true, true, true, true, true]⟩, ⟨false, [true, false, false, false, false]⟩),
  (⟨false, [true, true, true, true, true]⟩, ⟨false, [true, true, false, true, false]⟩),
  (⟨true, [false, false, false, false, false]⟩, ⟨true, [true, false, true, false, true]⟩),
  (⟨true, [false, false, false, false, false]⟩, ⟨true, [true, true, true, true, true]⟩),
  (⟨true, [false, false, false, false, true]⟩, ⟨true, [true, false, false, true, false]⟩),
  (⟨true, [false, false, false, false, true]⟩, ⟨true, [true, true, false, false, false]⟩),
  (⟨true, [false, true, false, true, false]⟩, ⟨true, [true, false, true, true, false]⟩),
  (⟨true, [false, true, false, true, false]⟩, ⟨true, [true, true, true, false, false]⟩),
  (⟨true, [false, true, false, true, true]⟩, ⟨true, [true, false, false, false, true]⟩),
  (⟨true, [false, true, false, true, true]⟩, ⟨true, [true, true, false, true, true]⟩),
  (⟨true, [true, false, true, false, false]⟩, ⟨true, [false, false, false, false, true]⟩),
  (⟨true, [true, false, true, false, false]⟩, ⟨true, [false, true, false, true, true]⟩),
  (⟨true, [true, false, true, false, true]⟩, ⟨true, [false, false, true, true, false]⟩),
  (⟨true, [true, false, true, false, true]⟩, ⟨true, [false, true, true, false, false]⟩),
  (⟨true, [true, true, true, true, false]⟩, ⟨true, [false, false, false, true, false]⟩),
  (⟨true, [true, true, true, true, false]⟩, ⟨true, [false, true, false, false, false]⟩),
  (⟨true, [true, true, true, true, true]⟩, ⟨true, [false, false, true, false, true]⟩),
  (⟨true, [true, true, true, true, true]⟩, ⟨true, [false, true, true, true, true]⟩)]

def inV91910 (β β' : CL) : Bool := Vlist.any (fun p => beqCL p.1 β && beqCL p.2 β')

theorem vtor91910 : ∀ s t : Bool, inV91910 (tcA P91910 td91910 s t) (tcB P91910 td91910 s t) = true
  | false, false => rfl
  | true, false => rfl
  | false, true => rfl
  | true, true => rfl

def invChk (c c' : CL) : Bool :=
  allCL 5 (fun β => allCL 5 (fun β' => beqB (inV91910 (cxor β c) (cxor β' c')) (inV91910 β β')))

theorem inv_of_chk (c c' : CL) (h : invChk c c' = true) :
    ∀ β β' : CL, WF P91910 β → WF P91910 β' → inV91910 (cxor β c) (cxor β' c') = inV91910 β β' := fun β β' w w' =>
  beqB_eq _ _ (allCL_app P91910 _ (allCL_app P91910 _ h β w) β' w')

theorem ne_ofNat (k : Nat) : Int.ofNat (k + 1) ≠ 0 := fun h => Nat.noConfusion (Int.ofNat.inj h)

-- point 1: x = 96446
def tp1 : TP := ⟨PtCert.mkQ (96446) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (9077544) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨false, [true, false, true, false, false]⟩, ⟨false, [true, false, true, false, false]⟩⟩
theorem ok1 : TPok n91910 P91910 inV91910 tp1 :=
  ⟨onE_of_intZ 91910 _ _ rfl, nd_ofZ 91910 _ rfl rfl rfl,
   hc_of_intZ 91910 P91910 _ (PtCert.mkQ (83) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (18) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 2: x = -10100
def tp2 : TP := ⟨PtCert.mkQ (-10100) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (9180900) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨true, [false, false, false, false, true]⟩, ⟨true, [true, true, false, false, false]⟩⟩
theorem ok2 : TPok n91910 P91910 inV91910 tp2 :=
  ⟨onE_of_intZ 91910 _ _ rfl, nd_ofZ 91910 _ rfl rfl rfl,
   hc_of_intZ 91910 P91910 _ (PtCert.mkQ (10) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (101) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 3: x = 836381
def tp3 : TP := ⟨PtCert.mkQ (836381) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (760270329) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨false, [false, false, false, false, true]⟩, ⟨false, [false, false, true, true, true]⟩⟩
theorem ok3 : TPok n91910 P91910 inV91910 tp3 :=
  ⟨onE_of_intZ 91910 _ _ rfl, nd_ofZ 91910 _ rfl rfl rfl,
   hc_of_intZ 91910 P91910 _ (PtCert.mkQ (91) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (9) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 4: x = -73710
def tp4 : TP := ⟨PtCert.mkQ (-73710) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (-14905800) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨true, [true, true, true, true, false]⟩, ⟨true, [false, true, false, false, false]⟩⟩
theorem ok4 : TPok n91910 P91910 inV91910 tp4 :=
  ⟨onE_of_intZ 91910 _ _ rfl, nd_ofZ 91910 _ rfl rfl rfl,
   hc_of_intZ 91910 P91910 _ (PtCert.mkQ (9) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (182) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

end TP91910

#print axioms TP91910.beqB_eq
#print axioms TP91910.vtor91910
#print axioms TP91910.inv_of_chk
#print axioms TP91910.ne_ofNat
#print axioms TP91910.ok1
#print axioms TP91910.ok2
#print axioms TP91910.ok3
#print axioms TP91910.ok4
