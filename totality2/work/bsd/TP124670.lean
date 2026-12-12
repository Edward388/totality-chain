/-
  bsd/TP124670.lean — T39 (goal G289f-4h-5e2/5e3): the image V of E_124670 (32 classes: three Rank3Cert points and E[2])
  and five translation points away from E[2] whose first coordinates span all 32 sign/prime classes, with their
  certificates (points and square roots from tools/g289f4h_tp.py, a computation tool; everything is rechecked here by rfl).
    beqB, beqL, beqCL, inV124670    V-membership by Boolean comparison (no decidability instances)
    vtor124670                       the classes of E[2] lie in V
    tp1 … tp5, ok1 … ok5           the translation points and AssembleN.TPok for each
  Lean 4 core plus bsd/AssembleN, bsd/Tor124670, bsd/PtCertZ.
-/
import bsd.AssembleN
import bsd.Tor124670
import bsd.PtCertZ

set_option maxRecDepth 100000

namespace TP124670
open DetChain LibRing LibRat LibInt QModel QCls SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN
  QModelZ TorGen Tor124670 AssembleN PtCertZ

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
  (⟨false, [false, false, false, false, false]⟩, ⟨false, [false, true, false, true, true]⟩),
  (⟨false, [false, false, true, false, true]⟩, ⟨false, [true, false, false, false, true]⟩),
  (⟨false, [false, false, true, false, true]⟩, ⟨false, [true, true, false, true, false]⟩),
  (⟨false, [false, true, false, true, true]⟩, ⟨false, [false, false, false, false, true]⟩),
  (⟨false, [false, true, false, true, true]⟩, ⟨false, [false, true, false, true, false]⟩),
  (⟨false, [false, true, true, true, false]⟩, ⟨false, [true, false, false, false, false]⟩),
  (⟨false, [false, true, true, true, false]⟩, ⟨false, [true, true, false, true, true]⟩),
  (⟨false, [true, false, false, false, true]⟩, ⟨false, [false, false, false, false, false]⟩),
  (⟨false, [true, false, false, false, true]⟩, ⟨false, [false, true, false, true, true]⟩),
  (⟨false, [true, false, true, false, false]⟩, ⟨false, [true, false, false, false, true]⟩),
  (⟨false, [true, false, true, false, false]⟩, ⟨false, [true, true, false, true, false]⟩),
  (⟨false, [true, true, false, true, false]⟩, ⟨false, [false, false, false, false, true]⟩),
  (⟨false, [true, true, false, true, false]⟩, ⟨false, [false, true, false, true, false]⟩),
  (⟨false, [true, true, true, true, true]⟩, ⟨false, [true, false, false, false, false]⟩),
  (⟨false, [true, true, true, true, true]⟩, ⟨false, [true, true, false, true, true]⟩),
  (⟨true, [false, false, false, false, false]⟩, ⟨true, [true, false, true, false, false]⟩),
  (⟨true, [false, false, false, false, false]⟩, ⟨true, [true, true, true, true, true]⟩),
  (⟨true, [false, false, true, false, true]⟩, ⟨true, [false, false, true, false, true]⟩),
  (⟨true, [false, false, true, false, true]⟩, ⟨true, [false, true, true, true, false]⟩),
  (⟨true, [false, true, false, true, true]⟩, ⟨true, [true, false, true, false, true]⟩),
  (⟨true, [false, true, false, true, true]⟩, ⟨true, [true, true, true, true, false]⟩),
  (⟨true, [false, true, true, true, false]⟩, ⟨true, [false, false, true, false, false]⟩),
  (⟨true, [false, true, true, true, false]⟩, ⟨true, [false, true, true, true, true]⟩),
  (⟨true, [true, false, false, false, true]⟩, ⟨true, [true, false, true, false, false]⟩),
  (⟨true, [true, false, false, false, true]⟩, ⟨true, [true, true, true, true, true]⟩),
  (⟨true, [true, false, true, false, false]⟩, ⟨true, [false, false, true, false, true]⟩),
  (⟨true, [true, false, true, false, false]⟩, ⟨true, [false, true, true, true, false]⟩),
  (⟨true, [true, true, false, true, false]⟩, ⟨true, [true, false, true, false, true]⟩),
  (⟨true, [true, true, false, true, false]⟩, ⟨true, [true, true, true, true, false]⟩),
  (⟨true, [true, true, true, true, true]⟩, ⟨true, [false, false, true, false, false]⟩),
  (⟨true, [true, true, true, true, true]⟩, ⟨true, [false, true, true, true, true]⟩)]

def inV124670 (β β' : CL) : Bool := Vlist.any (fun p => beqCL p.1 β && beqCL p.2 β')

theorem vtor124670 : ∀ s t : Bool, inV124670 (tcA P124670 td124670 s t) (tcB P124670 td124670 s t) = true
  | false, false => rfl
  | true, false => rfl
  | false, true => rfl
  | true, true => rfl

def invChk (c c' : CL) : Bool :=
  allCL 5 (fun β => allCL 5 (fun β' => beqB (inV124670 (cxor β c) (cxor β' c')) (inV124670 β β')))

theorem inv_of_chk (c c' : CL) (h : invChk c c' = true) :
    ∀ β β' : CL, WF P124670 β → WF P124670 β' → inV124670 (cxor β c) (cxor β' c') = inV124670 β β' := fun β β' w w' =>
  beqB_eq _ _ (allCL_app P124670 _ (allCL_app P124670 _ h β w) β' w')

theorem ne_ofNat (k : Nat) : Int.ofNat (k + 1) ≠ 0 := fun h => Nat.noConfusion (Int.ofNat.inj h)

-- point 1: x = -6370
def tp1 : TP := ⟨PtCert.mkQ (-6370) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (9937200) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨true, [true, true, false, true, false]⟩, ⟨true, [true, true, true, true, false]⟩⟩
theorem ok1 : TPok n124670 P124670 inV124670 tp1 :=
  ⟨onE_of_intZ 124670 _ _ rfl, nd_ofZ 124670 _ rfl rfl rfl,
   hc_of_intZ 124670 P124670 _ (PtCert.mkQ (7) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (12) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 2: x = 532350
def tp2 : TP := ⟨PtCert.mkQ (532350) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (377613600) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨false, [true, false, true, false, false]⟩, ⟨false, [true, true, false, true, false]⟩⟩
theorem ok2 : TPok n124670 P124670 inV124670 tp2 :=
  ⟨onE_of_intZ 124670 _ _ rfl, nd_ofZ 124670 _ rfl rfl rfl,
   hc_of_intZ 124670 P124670 _ (PtCert.mkQ (195) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (56) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 3: x = 138096
def tp3 : TP := ⟨PtCert.mkQ (138096) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (-22072344) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨false, [false, false, true, false, true]⟩, ⟨false, [true, false, false, false, true]⟩⟩
theorem ok3 : TPok n124670 P124670 inV124670 tp3 :=
  ⟨onE_of_intZ 124670 _ _ rfl, nd_ofZ 124670 _ rfl rfl rfl,
   hc_of_intZ 124670 P124670 _ (PtCert.mkQ (12) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (7) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 4: x = 2439970
def tp4 : TP := ⟨PtCert.mkQ (2439970) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (3806353200) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨false, [true, true, false, true, false]⟩, ⟨false, [false, false, false, false, true]⟩⟩
theorem ok4 : TPok n124670 P124670 inV124670 tp4 :=
  ⟨onE_of_intZ 124670 _ _ rfl, nd_ofZ 124670 _ rfl rfl rfl,
   hc_of_intZ 124670 P124670 _ (PtCert.mkQ (137) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (130) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

end TP124670

#print axioms TP124670.beqB_eq
#print axioms TP124670.vtor124670
#print axioms TP124670.inv_of_chk
#print axioms TP124670.ne_ofNat
#print axioms TP124670.ok1
#print axioms TP124670.ok2
#print axioms TP124670.ok3
#print axioms TP124670.ok4
