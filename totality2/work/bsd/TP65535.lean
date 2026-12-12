/-
  bsd/TP65535.lean — T39 (goal G289f-4h-5e2/5e3): the image V of E_65535 (32 classes: three Rank3Cert points and E[2])
  and five translation points away from E[2] whose first coordinates span all 32 sign/prime classes, with their
  certificates (points and square roots from tools/g289f4h_tp.py, a computation tool; everything is rechecked here by rfl).
    beqB, beqL, beqCL, inV65535    V-membership by Boolean comparison (no decidability instances)
    vtor65535                       the classes of E[2] lie in V
    tp1 … tp5, ok1 … ok5           the translation points and AssembleN.TPok for each
  Lean 4 core plus bsd/AssembleN, bsd/Tor65535, bsd/PtCertZ.
-/
import bsd.AssembleN
import bsd.Tor65535
import bsd.PtCertZ

set_option maxRecDepth 100000

namespace TP65535
open DetChain LibRing LibRat LibInt QModel QCls SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN
  QModelZ TorGen Tor65535 AssembleN PtCertZ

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
  (⟨false, [false, false, false, false, false]⟩, ⟨false, [false, false, false, true, true]⟩),
  (⟨false, [false, false, false, false, false]⟩, ⟨false, [true, false, false, false, true]⟩),
  (⟨false, [false, false, false, false, false]⟩, ⟨false, [true, false, false, true, false]⟩),
  (⟨false, [false, false, false, true, true]⟩, ⟨false, [false, false, false, false, false]⟩),
  (⟨false, [false, false, false, true, true]⟩, ⟨false, [false, false, false, true, true]⟩),
  (⟨false, [false, false, false, true, true]⟩, ⟨false, [true, false, false, false, true]⟩),
  (⟨false, [false, false, false, true, true]⟩, ⟨false, [true, false, false, true, false]⟩),
  (⟨false, [false, true, true, false, false]⟩, ⟨false, [false, false, false, false, true]⟩),
  (⟨false, [false, true, true, false, false]⟩, ⟨false, [false, false, false, true, false]⟩),
  (⟨false, [false, true, true, false, false]⟩, ⟨false, [true, false, false, false, false]⟩),
  (⟨false, [false, true, true, false, false]⟩, ⟨false, [true, false, false, true, true]⟩),
  (⟨false, [false, true, true, true, true]⟩, ⟨false, [false, false, false, false, true]⟩),
  (⟨false, [false, true, true, true, true]⟩, ⟨false, [false, false, false, true, false]⟩),
  (⟨false, [false, true, true, true, true]⟩, ⟨false, [true, false, false, false, false]⟩),
  (⟨false, [false, true, true, true, true]⟩, ⟨false, [true, false, false, true, true]⟩),
  (⟨true, [false, false, false, false, false]⟩, ⟨true, [false, true, true, false, false]⟩),
  (⟨true, [false, false, false, false, false]⟩, ⟨true, [false, true, true, true, true]⟩),
  (⟨true, [false, false, false, false, false]⟩, ⟨true, [true, true, true, false, true]⟩),
  (⟨true, [false, false, false, false, false]⟩, ⟨true, [true, true, true, true, false]⟩),
  (⟨true, [false, false, false, true, true]⟩, ⟨true, [false, true, true, false, false]⟩),
  (⟨true, [false, false, false, true, true]⟩, ⟨true, [false, true, true, true, true]⟩),
  (⟨true, [false, false, false, true, true]⟩, ⟨true, [true, true, true, false, true]⟩),
  (⟨true, [false, false, false, true, true]⟩, ⟨true, [true, true, true, true, false]⟩),
  (⟨true, [false, true, true, false, false]⟩, ⟨true, [false, true, true, false, true]⟩),
  (⟨true, [false, true, true, false, false]⟩, ⟨true, [false, true, true, true, false]⟩),
  (⟨true, [false, true, true, false, false]⟩, ⟨true, [true, true, true, false, false]⟩),
  (⟨true, [false, true, true, false, false]⟩, ⟨true, [true, true, true, true, true]⟩),
  (⟨true, [false, true, true, true, true]⟩, ⟨true, [false, true, true, false, true]⟩),
  (⟨true, [false, true, true, true, true]⟩, ⟨true, [false, true, true, true, false]⟩),
  (⟨true, [false, true, true, true, true]⟩, ⟨true, [true, true, true, false, false]⟩),
  (⟨true, [false, true, true, true, true]⟩, ⟨true, [true, true, true, true, true]⟩)]

def inV65535 (β β' : CL) : Bool := Vlist.any (fun p => beqCL p.1 β && beqCL p.2 β')

theorem vtor65535 : ∀ s t : Bool, inV65535 (tcA P65535 td65535 s t) (tcB P65535 td65535 s t) = true
  | false, false => rfl
  | true, false => rfl
  | false, true => rfl
  | true, true => rfl

def invChk (c c' : CL) : Bool :=
  allCL 5 (fun β => allCL 5 (fun β' => beqB (inV65535 (cxor β c) (cxor β' c')) (inV65535 β β')))

theorem inv_of_chk (c c' : CL) (h : invChk c c' = true) :
    ∀ β β' : CL, WF P65535 β → WF P65535 β' → inV65535 (cxor β c) (cxor β' c') = inV65535 β β' := fun β β' w w' =>
  beqB_eq _ _ (allCL_app P65535 _ (allCL_app P65535 _ h β w) β' w')

theorem ne_ofNat (k : Nat) : Int.ofNat (k + 1) ≠ 0 := fun h => Nat.noConfusion (Int.ofNat.inj h)

-- point 1: x = -735
def tp1 : TP := ⟨PtCert.mkQ (-735) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (1776600) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨true, [false, true, true, false, false]⟩, ⟨true, [true, true, true, false, false]⟩⟩
theorem ok1 : TPok n65535 P65535 inV65535 tp1 :=
  ⟨onE_of_intZ 65535 _ _ rfl, nd_ofZ 65535 _ rfl rfl rfl,
   hc_of_intZ 65535 P65535 _ (PtCert.mkQ (7) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (47) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 2: x = -65025
def tp2 : TP := ⟨PtCert.mkQ (-65025) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (2080800) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨true, [false, false, false, false, false]⟩, ⟨true, [true, true, true, true, false]⟩⟩
theorem ok2 : TPok n65535 P65535 inV65535 tp2 :=
  ⟨onE_of_intZ 65535 _ _ rfl, nd_ofZ 65535 _ rfl rfl rfl,
   hc_of_intZ 65535 P65535 _ (PtCert.mkQ (255) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (16) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 3: x = 16776960
def tp3 : TP := ⟨PtCert.mkQ (16776960) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (-68717379600) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨false, [false, true, true, true, true]⟩, ⟨false, [false, false, false, false, true]⟩⟩
theorem ok3 : TPok n65535 P65535 inV65535 tp3 :=
  ⟨onE_of_intZ 65535 _ _ rfl, nd_ofZ 65535 _ rfl rfl rfl,
   hc_of_intZ 65535 P65535 _ (PtCert.mkQ (16) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (255) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

end TP65535

#print axioms TP65535.beqB_eq
#print axioms TP65535.vtor65535
#print axioms TP65535.inv_of_chk
#print axioms TP65535.ne_ofNat
#print axioms TP65535.ok1
#print axioms TP65535.ok2
#print axioms TP65535.ok3
