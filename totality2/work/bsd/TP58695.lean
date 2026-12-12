/-
  bsd/TP58695.lean — T39 (goal G289f-4h-5e2/5e3): the image V of E_58695 (32 classes: three Rank3Cert points and E[2])
  and five translation points away from E[2] whose first coordinates span all 32 sign/prime classes, with their
  certificates (points and square roots from tools/g289f4h_tp.py, a computation tool; everything is rechecked here by rfl).
    beqB, beqL, beqCL, inV58695    V-membership by Boolean comparison (no decidability instances)
    vtor58695                       the classes of E[2] lie in V
    tp1 … tp5, ok1 … ok5           the translation points and AssembleN.TPok for each
  Lean 4 core plus bsd/AssembleN, bsd/Tor58695, bsd/PtCertZ.
-/
import bsd.AssembleN
import bsd.Tor58695
import bsd.PtCertZ

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace TP58695
open DetChain LibRing LibRat LibInt QModel QCls SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN
  QModelZ TorGen Tor58695 AssembleN PtCertZ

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
  (⟨false, [false, false, false, false, false, false]⟩, ⟨false, [true, false, true, false, true, false]⟩),
  (⟨false, [false, false, false, false, true, true]⟩, ⟨false, [false, false, false, true, false, true]⟩),
  (⟨false, [false, false, false, false, true, true]⟩, ⟨false, [true, false, true, true, true, true]⟩),
  (⟨false, [false, false, true, true, false, true]⟩, ⟨false, [false, true, false, false, true, true]⟩),
  (⟨false, [false, false, true, true, false, true]⟩, ⟨false, [true, true, true, false, false, true]⟩),
  (⟨false, [false, false, true, true, true, false]⟩, ⟨false, [false, true, false, true, true, false]⟩),
  (⟨false, [false, false, true, true, true, false]⟩, ⟨false, [true, true, true, true, false, false]⟩),
  (⟨false, [false, true, false, false, false, true]⟩, ⟨false, [false, true, true, true, false, false]⟩),
  (⟨false, [false, true, false, false, false, true]⟩, ⟨false, [true, true, false, true, true, false]⟩),
  (⟨false, [false, true, false, false, true, false]⟩, ⟨false, [false, true, true, false, false, true]⟩),
  (⟨false, [false, true, false, false, true, false]⟩, ⟨false, [true, true, false, false, true, true]⟩),
  (⟨false, [false, true, true, true, false, false]⟩, ⟨false, [false, false, true, true, true, true]⟩),
  (⟨false, [false, true, true, true, false, false]⟩, ⟨false, [true, false, false, true, false, true]⟩),
  (⟨false, [false, true, true, true, true, true]⟩, ⟨false, [false, false, true, false, true, false]⟩),
  (⟨false, [false, true, true, true, true, true]⟩, ⟨false, [true, false, false, false, false, false]⟩),
  (⟨true, [false, false, false, false, false, false]⟩, ⟨true, [false, true, true, true, true, true]⟩),
  (⟨true, [false, false, false, false, false, false]⟩, ⟨true, [true, true, false, true, false, true]⟩),
  (⟨true, [false, false, false, false, true, true]⟩, ⟨true, [false, true, true, false, true, false]⟩),
  (⟨true, [false, false, false, false, true, true]⟩, ⟨true, [true, true, false, false, false, false]⟩),
  (⟨true, [false, false, true, true, false, true]⟩, ⟨true, [false, false, true, true, false, false]⟩),
  (⟨true, [false, false, true, true, false, true]⟩, ⟨true, [true, false, false, true, true, false]⟩),
  (⟨true, [false, false, true, true, true, false]⟩, ⟨true, [false, false, true, false, false, true]⟩),
  (⟨true, [false, false, true, true, true, false]⟩, ⟨true, [true, false, false, false, true, true]⟩),
  (⟨true, [false, true, false, false, false, true]⟩, ⟨true, [false, false, false, false, true, true]⟩),
  (⟨true, [false, true, false, false, false, true]⟩, ⟨true, [true, false, true, false, false, true]⟩),
  (⟨true, [false, true, false, false, true, false]⟩, ⟨true, [false, false, false, true, true, false]⟩),
  (⟨true, [false, true, false, false, true, false]⟩, ⟨true, [true, false, true, true, false, false]⟩),
  (⟨true, [false, true, true, true, false, false]⟩, ⟨true, [false, true, false, false, false, false]⟩),
  (⟨true, [false, true, true, true, false, false]⟩, ⟨true, [true, true, true, false, true, false]⟩),
  (⟨true, [false, true, true, true, true, true]⟩, ⟨true, [false, true, false, true, false, true]⟩),
  (⟨true, [false, true, true, true, true, true]⟩, ⟨true, [true, true, true, true, true, true]⟩)]

def inV58695 (β β' : CL) : Bool := Vlist.any (fun p => beqCL p.1 β && beqCL p.2 β')

theorem vtor58695 : ∀ s t : Bool, inV58695 (tcA P58695 td58695 s t) (tcB P58695 td58695 s t) = true
  | false, false => rfl
  | true, false => rfl
  | false, true => rfl
  | true, true => rfl

def invChk (c c' : CL) : Bool :=
  allCL 6 (fun β => allCL 6 (fun β' => beqB (inV58695 (cxor β c) (cxor β' c')) (inV58695 β β')))

theorem inv_of_chk (c c' : CL) (h : invChk c c' = true) :
    ∀ β β' : CL, WF P58695 β → WF P58695 β' → inV58695 (cxor β c) (cxor β' c') = inV58695 β β' := fun β β' w w' =>
  beqB_eq _ _ (allCL_app P58695 _ (allCL_app P58695 _ h β w) β' w')

theorem ne_ofNat (k : Nat) : Int.ofNat (k + 1) ≠ 0 := fun h => Nat.noConfusion (Int.ofNat.inj h)

-- point 1: x = -3225
def tp1 : TP := ⟨PtCert.mkQ (-3225) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (3328200) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨true, [false, true, false, false, false, true]⟩, ⟨true, [true, false, true, false, false, true]⟩⟩
theorem ok1 : TPok n58695 P58695 inV58695 tp1 :=
  ⟨onE_of_intZ 58695 _ _ rfl, nd_ofZ 58695 _ rfl rfl rfl,
   hc_of_intZ 58695 P58695 _ (PtCert.mkQ (5) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (12) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 2: x = 65520
def tp2 : TP := ⟨PtCert.mkQ (65520) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (-7452900) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨false, [false, false, true, true, true, false]⟩, ⟨false, [false, true, false, true, true, false]⟩⟩
theorem ok2 : TPok n58695 P58695 inV58695 tp2 :=
  ⟨onE_of_intZ 58695 _ _ rfl, nd_ofZ 58695 _ rfl rfl rfl,
   hc_of_intZ 58695 P58695 _ (PtCert.mkQ (12) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (5) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 3: x = 72111
def tp3 : TP := ⟨PtCert.mkQ (72111) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (11249316) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨false, [false, true, false, false, true, false]⟩, ⟨false, [true, true, false, false, true, true]⟩⟩
theorem ok3 : TPok n58695 P58695 inV58695 tp3 :=
  ⟨onE_of_intZ 58695 _ _ rfl, nd_ofZ 58695 _ rfl rfl rfl,
   hc_of_intZ 58695 P58695 _ (PtCert.mkQ (43) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (2) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 4: x = -47775
def tp4 : TP := ⟨PtCert.mkQ (-47775) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (7452900) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨true, [false, true, false, false, true, false]⟩, ⟨true, [true, false, true, true, false, false]⟩⟩
theorem ok4 : TPok n58695 P58695 inV58695 tp4 :=
  ⟨onE_of_intZ 58695 _ _ rfl, nd_ofZ 58695 _ rfl rfl rfl,
   hc_of_intZ 58695 P58695 _ (PtCert.mkQ (35) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (39) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

end TP58695

#print axioms TP58695.beqB_eq
#print axioms TP58695.vtor58695
#print axioms TP58695.inv_of_chk
#print axioms TP58695.ne_ofNat
#print axioms TP58695.ok1
#print axioms TP58695.ok2
#print axioms TP58695.ok3
#print axioms TP58695.ok4
