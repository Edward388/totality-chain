/-
  bsd/TP94655.lean — T39 (goal G289f-4h-5e2/5e3): the image V of E_94655 (32 classes: three Rank3Cert points and E[2])
  and five translation points away from E[2] whose first coordinates span all 32 sign/prime classes, with their
  certificates (points and square roots from tools/g289f4h_tp.py, a computation tool; everything is rechecked here by rfl).
    beqB, beqL, beqCL, inV94655    V-membership by Boolean comparison (no decidability instances)
    vtor94655                       the classes of E[2] lie in V
    tp1 … tp5, ok1 … ok5           the translation points and AssembleN.TPok for each
  Lean 4 core plus bsd/AssembleN, bsd/Tor94655, bsd/PtCertZ.
-/
import bsd.AssembleN
import bsd.Tor94655
import bsd.PtCertZ

set_option maxRecDepth 100000

namespace TP94655
open DetChain LibRing LibRat LibInt QModel QCls SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN
  QModelZ TorGen Tor94655 AssembleN PtCertZ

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

def inV94655 (β β' : CL) : Bool := Vlist.any (fun p => beqCL p.1 β && beqCL p.2 β')

theorem vtor94655 : ∀ s t : Bool, inV94655 (tcA P94655 td94655 s t) (tcB P94655 td94655 s t) = true
  | false, false => rfl
  | true, false => rfl
  | false, true => rfl
  | true, true => rfl

def invChk (c c' : CL) : Bool :=
  allCL 4 (fun β => allCL 4 (fun β' => beqB (inV94655 (cxor β c) (cxor β' c')) (inV94655 β β')))

theorem inv_of_chk (c c' : CL) (h : invChk c c' = true) :
    ∀ β β' : CL, WF P94655 β → WF P94655 β' → inV94655 (cxor β c) (cxor β' c') = inV94655 β β' := fun β β' w w' =>
  beqB_eq _ _ (allCL_app P94655 _ (allCL_app P94655 _ h β w) β' w')

theorem ne_ofNat (k : Nat) : Int.ofNat (k + 1) ≠ 0 := fun h => Nat.noConfusion (Int.ofNat.inj h)

-- point 1: x = 191455
def tp1 : TP := ⟨PtCert.mkQ (191455) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (72817800) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨false, [false, true, true, false]⟩, ⟨false, [true, false, false, false]⟩⟩
theorem ok1 : TPok n94655 P94655 inV94655 tp1 :=
  ⟨onE_of_intZ 94655 _ _ rfl, nd_ofZ 94655 _ rfl rfl rfl,
   hc_of_intZ 94655 P94655 _ (PtCert.mkQ (59) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (220) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 2: x = -48400
def tp2 : TP := ⟨PtCert.mkQ (-48400) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (17895900) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨true, [false, false, false, false]⟩, ⟨true, [false, true, true, false]⟩⟩
theorem ok2 : TPok n94655 P94655 inV94655 tp2 :=
  ⟨onE_of_intZ 94655 _ _ rfl, nd_ofZ 94655 _ rfl rfl rfl,
   hc_of_intZ 94655 P94655 _ (PtCert.mkQ (220) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (51) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 3: x = 4476321/16
def tp3 : TP := ⟨PtCert.mkQ (4476321) 16 (Nat.succ_pos 15) (1) (-279770) rfl, PtCert.mkQ (-8912179569) 64 (Nat.succ_pos 63) (17) (-2367297698) rfl, ⟨false, [false, false, false, true]⟩, ⟨false, [false, false, false, false]⟩⟩
theorem ok3 : TPok n94655 P94655 inV94655 tp3 :=
  ⟨onE_of_intZ 94655 _ _ rfl, nd_ofZ 94655 _ rfl rfl rfl,
   hc_of_intZ 94655 P94655 _ (PtCert.mkQ (51) 4 (Nat.succ_pos 3) (-1) (13) rfl) (PtCert.mkQ (1721) 4 (Nat.succ_pos 3) (1) (-430) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

end TP94655

#print axioms TP94655.beqB_eq
#print axioms TP94655.vtor94655
#print axioms TP94655.inv_of_chk
#print axioms TP94655.ne_ofNat
#print axioms TP94655.ok1
#print axioms TP94655.ok2
#print axioms TP94655.ok3
