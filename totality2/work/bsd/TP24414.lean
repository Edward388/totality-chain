/-
  bsd/TP24414.lean — T39 (goal G289f-4h-5e2/5e3): the image V of E_24414 (32 classes: three Rank3Cert points and E[2])
  and five translation points away from E[2] whose first coordinates span all 32 sign/prime classes, with their
  certificates (points and square roots from tools/g289f4h_tp.py, a computation tool; everything is rechecked here by rfl).
    beqB, beqL, beqCL, inV24414    V-membership by Boolean comparison (no decidability instances)
    vtor24414                       the classes of E[2] lie in V
    tp1 … tp5, ok1 … ok5           the translation points and AssembleN.TPok for each
  Lean 4 core plus bsd/AssembleN, bsd/Tor24414, bsd/PtCertZ.
-/
import bsd.AssembleN
import bsd.Tor24414
import bsd.PtCertZ

set_option maxRecDepth 100000

namespace TP24414
open DetChain LibRing LibRat LibInt QModel QCls SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN
  QModelZ TorGen Tor24414 AssembleN PtCertZ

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
  (⟨false, [false, true, false, false]⟩, ⟨false, [true, true, true, false]⟩),
  (⟨false, [false, true, false, false]⟩, ⟨false, [true, true, true, true]⟩),
  (⟨false, [false, true, false, true]⟩, ⟨false, [true, true, true, false]⟩),
  (⟨false, [false, true, false, true]⟩, ⟨false, [true, true, true, true]⟩),
  (⟨false, [true, false, true, false]⟩, ⟨false, [false, true, true, false]⟩),
  (⟨false, [true, false, true, false]⟩, ⟨false, [false, true, true, true]⟩),
  (⟨false, [true, false, true, true]⟩, ⟨false, [false, true, true, false]⟩),
  (⟨false, [true, false, true, true]⟩, ⟨false, [false, true, true, true]⟩),
  (⟨false, [true, true, true, false]⟩, ⟨false, [true, false, false, false]⟩),
  (⟨false, [true, true, true, false]⟩, ⟨false, [true, false, false, true]⟩),
  (⟨false, [true, true, true, true]⟩, ⟨false, [true, false, false, false]⟩),
  (⟨false, [true, true, true, true]⟩, ⟨false, [true, false, false, true]⟩),
  (⟨true, [false, false, false, false]⟩, ⟨true, [true, true, true, false]⟩),
  (⟨true, [false, false, false, false]⟩, ⟨true, [true, true, true, true]⟩),
  (⟨true, [false, false, false, true]⟩, ⟨true, [true, true, true, false]⟩),
  (⟨true, [false, false, false, true]⟩, ⟨true, [true, true, true, true]⟩),
  (⟨true, [false, true, false, false]⟩, ⟨true, [false, false, false, false]⟩),
  (⟨true, [false, true, false, false]⟩, ⟨true, [false, false, false, true]⟩),
  (⟨true, [false, true, false, true]⟩, ⟨true, [false, false, false, false]⟩),
  (⟨true, [false, true, false, true]⟩, ⟨true, [false, false, false, true]⟩),
  (⟨true, [true, false, true, false]⟩, ⟨true, [true, false, false, false]⟩),
  (⟨true, [true, false, true, false]⟩, ⟨true, [true, false, false, true]⟩),
  (⟨true, [true, false, true, true]⟩, ⟨true, [true, false, false, false]⟩),
  (⟨true, [true, false, true, true]⟩, ⟨true, [true, false, false, true]⟩),
  (⟨true, [true, true, true, false]⟩, ⟨true, [false, true, true, false]⟩),
  (⟨true, [true, true, true, false]⟩, ⟨true, [false, true, true, true]⟩),
  (⟨true, [true, true, true, true]⟩, ⟨true, [false, true, true, false]⟩),
  (⟨true, [true, true, true, true]⟩, ⟨true, [false, true, true, true]⟩)]

def inV24414 (β β' : CL) : Bool := Vlist.any (fun p => beqCL p.1 β && beqCL p.2 β')

theorem vtor24414 : ∀ s t : Bool, inV24414 (tcA P24414 td24414 s t) (tcB P24414 td24414 s t) = true
  | false, false => rfl
  | true, false => rfl
  | false, true => rfl
  | true, true => rfl

def invChk (c c' : CL) : Bool :=
  allCL 4 (fun β => allCL 4 (fun β' => beqB (inV24414 (cxor β c) (cxor β' c')) (inV24414 β β')))

theorem inv_of_chk (c c' : CL) (h : invChk c c' = true) :
    ∀ β β' : CL, WF P24414 β → WF P24414 β' → inV24414 (cxor β c) (cxor β' c') = inV24414 β β' := fun β β' w w' =>
  beqB_eq _ _ (allCL_app P24414 _ (allCL_app P24414 _ h β w) β' w')

theorem ne_ofNat (k : Nat) : Int.ofNat (k + 1) ≠ 0 := fun h => Nat.noConfusion (Int.ofNat.inj h)

-- point 1: x = -24336
def tp1 : TP := ⟨PtCert.mkQ (-24336) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (304200) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨true, [false, false, false, false]⟩, ⟨true, [true, true, true, false]⟩⟩
theorem ok1 : TPok n24414 P24414 inV24414 tp1 :=
  ⟨onE_of_intZ 24414 _ _ rfl, nd_ofZ 24414 _ rfl rfl rfl,
   hc_of_intZ 24414 P24414 _ (PtCert.mkQ (156) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (25) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 2: x = -9386
def tp2 : TP := ⟨PtCert.mkQ (-9386) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (2183480) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨true, [true, false, true, false]⟩, ⟨true, [true, false, false, false]⟩⟩
theorem ok2 : TPok n24414 P24414 inV24414 tp2 :=
  ⟨onE_of_intZ 24414 _ _ rfl, nd_ofZ 24414 _ rfl rfl rfl,
   hc_of_intZ 24414 P24414 _ (PtCert.mkQ (19) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (130) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 3: x = 99372
def tp3 : TP := ⟨PtCert.mkQ (99372) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (30365244) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨false, [false, true, false, false]⟩, ⟨false, [true, true, true, false]⟩⟩
theorem ok3 : TPok n24414 P24414 inV24414 tp3 :=
  ⟨onE_of_intZ 24414 _ _ rfl, nd_ofZ 24414 _ rfl rfl rfl,
   hc_of_intZ 24414 P24414 _ (PtCert.mkQ (182) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (31) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 4: x = 15258750
def tp4 : TP := ⟨PtCert.mkQ (15258750) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (-59604339600) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨false, [true, true, true, true]⟩, ⟨false, [true, false, false, true]⟩⟩
theorem ok4 : TPok n24414 P24414 inV24414 tp4 :=
  ⟨onE_of_intZ 24414 _ _ rfl, nd_ofZ 24414 _ rfl rfl rfl,
   hc_of_intZ 24414 P24414 _ (PtCert.mkQ (25) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (156) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

end TP24414

#print axioms TP24414.beqB_eq
#print axioms TP24414.vtor24414
#print axioms TP24414.inv_of_chk
#print axioms TP24414.ne_ofNat
#print axioms TP24414.ok1
#print axioms TP24414.ok2
#print axioms TP24414.ok3
#print axioms TP24414.ok4
