/-
  bsd/TP163590.lean — T39 (goal G289f-4h-5e2/5e3): the image V of E_163590 (32 classes: three Rank3Cert points and E[2])
  and five translation points away from E[2] whose first coordinates span all 32 sign/prime classes, with their
  certificates (points and square roots from tools/g289f4h_tp.py, a computation tool; everything is rechecked here by rfl).
    beqB, beqL, beqCL, inV163590    V-membership by Boolean comparison (no decidability instances)
    vtor163590                       the classes of E[2] lie in V
    tp1 … tp5, ok1 … ok5           the translation points and AssembleN.TPok for each
  Lean 4 core plus bsd/AssembleN, bsd/Tor163590, bsd/PtCertZ.
-/
import bsd.AssembleN
import bsd.Tor163590
import bsd.PtCertZ

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace TP163590
open DetChain LibRing LibRat LibInt QModel QCls SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN
  QModelZ TorGen Tor163590 AssembleN PtCertZ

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
  (⟨false, [false, false, false, false, true, true]⟩, ⟨false, [true, true, false, false, false, true]⟩),
  (⟨false, [false, false, true, true, false, true]⟩, ⟨false, [true, false, false, false, true, true]⟩),
  (⟨false, [false, false, true, true, true, false]⟩, ⟨false, [false, true, false, false, true, false]⟩),
  (⟨false, [false, true, false, true, false, false]⟩, ⟨false, [false, true, false, true, true, true]⟩),
  (⟨false, [false, true, false, true, true, true]⟩, ⟨false, [true, false, false, true, true, false]⟩),
  (⟨false, [false, true, true, false, false, true]⟩, ⟨false, [true, true, false, true, false, false]⟩),
  (⟨false, [false, true, true, false, true, false]⟩, ⟨false, [false, false, false, true, false, true]⟩),
  (⟨false, [true, false, false, true, false, true]⟩, ⟨false, [true, false, false, true, false, true]⟩),
  (⟨false, [true, false, false, true, true, false]⟩, ⟨false, [false, true, false, true, false, false]⟩),
  (⟨false, [true, false, true, false, false, false]⟩, ⟨false, [false, false, false, true, true, false]⟩),
  (⟨false, [true, false, true, false, true, true]⟩, ⟨false, [true, true, false, true, true, true]⟩),
  (⟨false, [true, true, false, false, false, true]⟩, ⟨false, [true, true, false, false, true, false]⟩),
  (⟨false, [true, true, false, false, true, false]⟩, ⟨false, [false, false, false, false, true, true]⟩),
  (⟨false, [true, true, true, true, false, false]⟩, ⟨false, [false, true, false, false, false, true]⟩),
  (⟨false, [true, true, true, true, true, true]⟩, ⟨false, [true, false, false, false, false, false]⟩),
  (⟨true, [false, false, false, false, false, false]⟩, ⟨true, [true, true, true, true, true, true]⟩),
  (⟨true, [false, false, false, false, true, true]⟩, ⟨true, [false, false, true, true, true, false]⟩),
  (⟨true, [false, false, true, true, false, true]⟩, ⟨true, [false, true, true, true, false, false]⟩),
  (⟨true, [false, false, true, true, true, false]⟩, ⟨true, [true, false, true, true, false, true]⟩),
  (⟨true, [false, true, false, true, false, false]⟩, ⟨true, [true, false, true, false, false, false]⟩),
  (⟨true, [false, true, false, true, true, true]⟩, ⟨true, [false, true, true, false, false, true]⟩),
  (⟨true, [false, true, true, false, false, true]⟩, ⟨true, [false, false, true, false, true, true]⟩),
  (⟨true, [false, true, true, false, true, false]⟩, ⟨true, [true, true, true, false, true, false]⟩),
  (⟨true, [true, false, false, true, false, true]⟩, ⟨true, [false, true, true, false, true, false]⟩),
  (⟨true, [true, false, false, true, true, false]⟩, ⟨true, [true, false, true, false, true, true]⟩),
  (⟨true, [true, false, true, false, false, false]⟩, ⟨true, [true, true, true, false, false, true]⟩),
  (⟨true, [true, false, true, false, true, true]⟩, ⟨true, [false, false, true, false, false, false]⟩),
  (⟨true, [true, true, false, false, false, true]⟩, ⟨true, [false, false, true, true, false, true]⟩),
  (⟨true, [true, true, false, false, true, false]⟩, ⟨true, [true, true, true, true, false, false]⟩),
  (⟨true, [true, true, true, true, false, false]⟩, ⟨true, [true, false, true, true, true, false]⟩),
  (⟨true, [true, true, true, true, true, true]⟩, ⟨true, [false, true, true, true, true, true]⟩)]

def inV163590 (β β' : CL) : Bool := Vlist.any (fun p => beqCL p.1 β && beqCL p.2 β')

theorem vtor163590 : ∀ s t : Bool, inV163590 (tcA P163590 td163590 s t) (tcB P163590 td163590 s t) = true
  | false, false => rfl
  | true, false => rfl
  | false, true => rfl
  | true, true => rfl

def invChk (c c' : CL) : Bool :=
  allCL 6 (fun β => allCL 6 (fun β' => beqB (inV163590 (cxor β c) (cxor β' c')) (inV163590 β β')))

theorem inv_of_chk (c c' : CL) (h : invChk c c' = true) :
    ∀ β β' : CL, WF P163590 β → WF P163590 β' → inV163590 (cxor β c) (cxor β' c') = inV163590 β β' := fun β β' w w' =>
  beqB_eq _ _ (allCL_app P163590 _ (allCL_app P163590 _ h β w) β' w')

theorem ne_ofNat (k : Nat) : Int.ofNat (k + 1) ≠ 0 := fun h => Nat.noConfusion (Int.ofNat.inj h)

-- point 1: x = -1140
def tp1 : TP := ⟨PtCert.mkQ (-1140) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (5523300) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨true, [false, true, true, false, true, false]⟩, ⟨true, [true, true, true, false, true, false]⟩⟩
theorem ok1 : TPok n163590 P163590 inV163590 tp1 :=
  ⟨onE_of_intZ 163590 _ _ rfl, nd_ofZ 163590 _ rfl rfl rfl,
   hc_of_intZ 163590 P163590 _ (PtCert.mkQ (2) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (17) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 2: x = 193914
def tp2 : TP := ⟨PtCert.mkQ (193914) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (45849888) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨false, [true, false, false, true, true, false]⟩, ⟨false, [false, true, false, true, false, false]⟩⟩
theorem ok2 : TPok n163590 P163590 inV163590 tp2 :=
  ⟨onE_of_intZ 163590 _ _ rfl, nd_ofZ 163590 _ rfl rfl rfl,
   hc_of_intZ 163590 P163590 _ (PtCert.mkQ (27) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (38) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 3: x = 176890
def tp3 : TP := ⟨PtCert.mkQ (176890) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (28302400) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨false, [true, false, true, false, false, false]⟩, ⟨false, [false, false, false, true, true, false]⟩⟩
theorem ok3 : TPok n163590 P163590 inV163590 tp3 :=
  ⟨onE_of_intZ 163590 _ _ rfl, nd_ofZ 163590 _ rfl rfl rfl,
   hc_of_intZ 163590 P163590 _ (PtCert.mkQ (133) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (10) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 4: x = -151290
def tp4 : TP := ⟨PtCert.mkQ (-151290) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (24206400) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨true, [true, false, true, false, false, false]⟩, ⟨true, [true, true, true, false, false, true]⟩⟩
theorem ok4 : TPok n163590 P163590 inV163590 tp4 :=
  ⟨onE_of_intZ 163590 _ _ rfl, nd_ofZ 163590 _ rfl rfl rfl,
   hc_of_intZ 163590 P163590 _ (PtCert.mkQ (123) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (16) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 5: x = 165886
def tp5 : TP := ⟨PtCert.mkQ (165886) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (-11202184) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨false, [true, false, false, true, false, true]⟩, ⟨false, [true, false, false, true, false, true]⟩⟩
theorem ok5 : TPok n163590 P163590 inV163590 tp5 :=
  ⟨onE_of_intZ 163590 _ _ rfl, nd_ofZ 163590 _ rfl rfl rfl,
   hc_of_intZ 163590 P163590 _ (PtCert.mkQ (17) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (2) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

end TP163590

#print axioms TP163590.beqB_eq
#print axioms TP163590.vtor163590
#print axioms TP163590.inv_of_chk
#print axioms TP163590.ne_ofNat
#print axioms TP163590.ok1
#print axioms TP163590.ok2
#print axioms TP163590.ok3
#print axioms TP163590.ok4
#print axioms TP163590.ok5
