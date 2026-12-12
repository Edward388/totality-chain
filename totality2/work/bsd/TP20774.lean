/-
  bsd/TP20774.lean — T39 (goal G289f-4h-5e2/5e3): the image V of E_20774 (32 classes: three Rank3Cert points and E[2])
  and five translation points away from E[2] whose first coordinates span all 32 sign/prime classes, with their
  certificates (points and square roots from tools/g289f4h_tp.py, a computation tool; everything is rechecked here by rfl).
    beqB, beqL, beqCL, inV20774    V-membership by Boolean comparison (no decidability instances)
    vtor20774                       the classes of E[2] lie in V
    tp1 … tp5, ok1 … ok5           the translation points and AssembleN.TPok for each
  Lean 4 core plus bsd/AssembleN, bsd/Tor20774, bsd/PtCertZ.
-/
import bsd.AssembleN
import bsd.Tor20774
import bsd.PtCertZ

set_option maxRecDepth 100000

namespace TP20774
open DetChain LibRing LibRat LibInt QModel QCls SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN
  QModelZ TorGen Tor20774 AssembleN PtCertZ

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
  (⟨false, [false, false, false, false]⟩, ⟨false, [false, false, true, false]⟩),
  (⟨false, [false, false, true, false]⟩, ⟨false, [false, false, false, false]⟩),
  (⟨false, [false, false, true, false]⟩, ⟨false, [false, false, true, false]⟩),
  (⟨false, [false, true, false, false]⟩, ⟨false, [false, false, false, true]⟩),
  (⟨false, [false, true, false, false]⟩, ⟨false, [false, false, true, true]⟩),
  (⟨false, [false, true, true, false]⟩, ⟨false, [false, false, false, true]⟩),
  (⟨false, [false, true, true, false]⟩, ⟨false, [false, false, true, true]⟩),
  (⟨false, [true, false, false, true]⟩, ⟨false, [true, false, false, true]⟩),
  (⟨false, [true, false, false, true]⟩, ⟨false, [true, false, true, true]⟩),
  (⟨false, [true, false, true, true]⟩, ⟨false, [true, false, false, true]⟩),
  (⟨false, [true, false, true, true]⟩, ⟨false, [true, false, true, true]⟩),
  (⟨false, [true, true, false, true]⟩, ⟨false, [true, false, false, false]⟩),
  (⟨false, [true, true, false, true]⟩, ⟨false, [true, false, true, false]⟩),
  (⟨false, [true, true, true, true]⟩, ⟨false, [true, false, false, false]⟩),
  (⟨false, [true, true, true, true]⟩, ⟨false, [true, false, true, false]⟩),
  (⟨true, [false, false, false, false]⟩, ⟨true, [true, true, false, true]⟩),
  (⟨true, [false, false, false, false]⟩, ⟨true, [true, true, true, true]⟩),
  (⟨true, [false, false, true, false]⟩, ⟨true, [true, true, false, true]⟩),
  (⟨true, [false, false, true, false]⟩, ⟨true, [true, true, true, true]⟩),
  (⟨true, [false, true, false, false]⟩, ⟨true, [true, true, false, false]⟩),
  (⟨true, [false, true, false, false]⟩, ⟨true, [true, true, true, false]⟩),
  (⟨true, [false, true, true, false]⟩, ⟨true, [true, true, false, false]⟩),
  (⟨true, [false, true, true, false]⟩, ⟨true, [true, true, true, false]⟩),
  (⟨true, [true, false, false, true]⟩, ⟨true, [false, true, false, false]⟩),
  (⟨true, [true, false, false, true]⟩, ⟨true, [false, true, true, false]⟩),
  (⟨true, [true, false, true, true]⟩, ⟨true, [false, true, false, false]⟩),
  (⟨true, [true, false, true, true]⟩, ⟨true, [false, true, true, false]⟩),
  (⟨true, [true, true, false, true]⟩, ⟨true, [false, true, false, true]⟩),
  (⟨true, [true, true, false, true]⟩, ⟨true, [false, true, true, true]⟩),
  (⟨true, [true, true, true, true]⟩, ⟨true, [false, true, false, true]⟩),
  (⟨true, [true, true, true, true]⟩, ⟨true, [false, true, true, true]⟩)]

def inV20774 (β β' : CL) : Bool := Vlist.any (fun p => beqCL p.1 β && beqCL p.2 β')

theorem vtor20774 : ∀ s t : Bool, inV20774 (tcA P20774 td20774 s t) (tcB P20774 td20774 s t) = true
  | false, false => rfl
  | true, false => rfl
  | false, true => rfl
  | true, true => rfl

def invChk (c c' : CL) : Bool :=
  allCL 4 (fun β => allCL 4 (fun β' => beqB (inV20774 (cxor β c) (cxor β' c')) (inV20774 β β')))

theorem inv_of_chk (c c' : CL) (h : invChk c c' = true) :
    ∀ β β' : CL, WF P20774 β → WF P20774 β' → inV20774 (cxor β c) (cxor β' c') = inV20774 β β' := fun β β' w w' =>
  beqB_eq _ _ (allCL_app P20774 _ (allCL_app P20774 _ h β w) β' w')

theorem ne_ofNat (k : Nat) : Int.ofNat (k + 1) ≠ 0 := fun h => Nat.noConfusion (Int.ofNat.inj h)

-- point 1: x = -4212
def tp1 : TP := ⟨PtCert.mkQ (-4212) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (1320228) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨true, [false, true, false, false]⟩, ⟨true, [true, true, false, false]⟩⟩
theorem ok1 : TPok n20774 P20774 inV20774 tp1 :=
  ⟨onE_of_intZ 20774 _ _ rfl, nd_ofZ 20774 _ rfl rfl rfl,
   hc_of_intZ 20774 P20774 _ (PtCert.mkQ (18) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (31) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 2: x = 28717
def tp2 : TP := ⟨PtCert.mkQ (28717) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (3359889) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨false, [false, true, false, false]⟩, ⟨false, [false, false, false, true]⟩⟩
theorem ok2 : TPok n20774 P20774 inV20774 tp2 :=
  ⟨onE_of_intZ 20774 _ _ rfl, nd_ofZ 20774 _ rfl rfl rfl,
   hc_of_intZ 20774 P20774 _ (PtCert.mkQ (47) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (13) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 3: x = 129438
def tp3 : TP := ⟨PtCert.mkQ (129438) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (-45964872) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨false, [true, false, true, true]⟩, ⟨false, [true, false, false, true]⟩⟩
theorem ok3 : TPok n20774 P20774 inV20774 tp3 :=
  ⟨onE_of_intZ 20774 _ _ rfl, nd_ofZ 20774 _ rfl rfl rfl,
   hc_of_intZ 20774 P20774 _ (PtCert.mkQ (9) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (34) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 4: x = 194633/4
def tp4 : TP := ⟨PtCert.mkQ (194633) 4 (Nat.succ_pos 3) (1) (-48658) rfl, PtCert.mkQ (77647653) 8 (Nat.succ_pos 7) (-3) (29117870) rfl, ⟨false, [false, false, true, false]⟩, ⟨false, [false, false, true, false]⟩⟩
theorem ok4 : TPok n20774 P20774 inV20774 tp4 :=
  ⟨onE_of_intZ 20774 _ _ rfl, nd_ofZ 20774 _ rfl rfl rfl,
   hc_of_intZ 20774 P20774 _ (PtCert.mkQ (107) 2 (Nat.succ_pos 1) (1) (-53) rfl) (PtCert.mkQ (81) 2 (Nat.succ_pos 1) (1) (-40) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

end TP20774

#print axioms TP20774.beqB_eq
#print axioms TP20774.vtor20774
#print axioms TP20774.inv_of_chk
#print axioms TP20774.ne_ofNat
#print axioms TP20774.ok1
#print axioms TP20774.ok2
#print axioms TP20774.ok3
#print axioms TP20774.ok4
