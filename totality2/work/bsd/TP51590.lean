/-
  bsd/TP51590.lean — T39 (goal G289f-4h-5e2/5e3): the image V of E_51590 (32 classes: three Rank3Cert points and E[2])
  and five translation points away from E[2] whose first coordinates span all 32 sign/prime classes, with their
  certificates (points and square roots from tools/g289f4h_tp.py, a computation tool; everything is rechecked here by rfl).
    beqB, beqL, beqCL, inV51590    V-membership by Boolean comparison (no decidability instances)
    vtor51590                       the classes of E[2] lie in V
    tp1 … tp5, ok1 … ok5           the translation points and AssembleN.TPok for each
  Lean 4 core plus bsd/AssembleN, bsd/Tor51590, bsd/PtCertZ.
-/
import bsd.AssembleN
import bsd.Tor51590
import bsd.PtCertZ

set_option maxRecDepth 100000

namespace TP51590
open DetChain LibRing LibRat LibInt QModel QCls SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN
  QModelZ TorGen Tor51590 AssembleN PtCertZ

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
  (⟨false, [false, false, false, true, false]⟩, ⟨false, [true, false, false, false, true]⟩),
  (⟨false, [false, false, true, false, true]⟩, ⟨false, [false, false, true, true, true]⟩),
  (⟨false, [false, false, true, true, true]⟩, ⟨false, [true, false, true, true, false]⟩),
  (⟨false, [false, true, false, false, true]⟩, ⟨false, [true, false, true, false, true]⟩),
  (⟨false, [false, true, false, true, true]⟩, ⟨false, [false, false, true, false, false]⟩),
  (⟨false, [false, true, true, false, false]⟩, ⟨false, [true, false, false, true, false]⟩),
  (⟨false, [false, true, true, true, false]⟩, ⟨false, [false, false, false, true, true]⟩),
  (⟨false, [true, false, false, false, true]⟩, ⟨false, [true, false, false, true, true]⟩),
  (⟨false, [true, false, false, true, true]⟩, ⟨false, [false, false, false, true, false]⟩),
  (⟨false, [true, false, true, false, false]⟩, ⟨false, [true, false, true, false, false]⟩),
  (⟨false, [true, false, true, true, false]⟩, ⟨false, [false, false, true, false, true]⟩),
  (⟨false, [true, true, false, false, false]⟩, ⟨false, [false, false, true, true, false]⟩),
  (⟨false, [true, true, false, true, false]⟩, ⟨false, [true, false, true, true, true]⟩),
  (⟨false, [true, true, true, false, true]⟩, ⟨false, [false, false, false, false, true]⟩),
  (⟨false, [true, true, true, true, true]⟩, ⟨false, [true, false, false, false, false]⟩),
  (⟨true, [false, false, false, false, false]⟩, ⟨true, [true, true, true, true, true]⟩),
  (⟨true, [false, false, false, true, false]⟩, ⟨true, [false, true, true, true, false]⟩),
  (⟨true, [false, false, true, false, true]⟩, ⟨true, [true, true, false, false, false]⟩),
  (⟨true, [false, false, true, true, true]⟩, ⟨true, [false, true, false, false, true]⟩),
  (⟨true, [false, true, false, false, true]⟩, ⟨true, [false, true, false, true, false]⟩),
  (⟨true, [false, true, false, true, true]⟩, ⟨true, [true, true, false, true, true]⟩),
  (⟨true, [false, true, true, false, false]⟩, ⟨true, [false, true, true, false, true]⟩),
  (⟨true, [false, true, true, true, false]⟩, ⟨true, [true, true, true, false, false]⟩),
  (⟨true, [true, false, false, false, true]⟩, ⟨true, [false, true, true, false, false]⟩),
  (⟨true, [true, false, false, true, true]⟩, ⟨true, [true, true, true, false, true]⟩),
  (⟨true, [true, false, true, false, false]⟩, ⟨true, [false, true, false, true, true]⟩),
  (⟨true, [true, false, true, true, false]⟩, ⟨true, [true, true, false, true, false]⟩),
  (⟨true, [true, true, false, false, false]⟩, ⟨true, [true, true, false, false, true]⟩),
  (⟨true, [true, true, false, true, false]⟩, ⟨true, [false, true, false, false, false]⟩),
  (⟨true, [true, true, true, false, true]⟩, ⟨true, [true, true, true, true, false]⟩),
  (⟨true, [true, true, true, true, true]⟩, ⟨true, [false, true, true, true, true]⟩)]

def inV51590 (β β' : CL) : Bool := Vlist.any (fun p => beqCL p.1 β && beqCL p.2 β')

theorem vtor51590 : ∀ s t : Bool, inV51590 (tcA P51590 td51590 s t) (tcB P51590 td51590 s t) = true
  | false, false => rfl
  | true, false => rfl
  | false, true => rfl
  | true, true => rfl

def invChk (c c' : CL) : Bool :=
  allCL 5 (fun β => allCL 5 (fun β' => beqB (inV51590 (cxor β c) (cxor β' c')) (inV51590 β β')))

theorem inv_of_chk (c c' : CL) (h : invChk c c' = true) :
    ∀ β β' : CL, WF P51590 β → WF P51590 β' → inV51590 (cxor β c) (cxor β' c') = inV51590 β β' := fun β β' w w' =>
  beqB_eq _ _ (allCL_app P51590 _ (allCL_app P51590 _ h β w) β' w')

theorem ne_ofNat (k : Nat) : Int.ofNat (k + 1) ≠ 0 := fun h => Nat.noConfusion (Int.ofNat.inj h)

-- point 1: x = 52094
def tp1 : TP := ⟨PtCert.mkQ (52094) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (1649928) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨false, [true, false, true, false, false]⟩, ⟨false, [true, false, true, false, false]⟩⟩
theorem ok1 : TPok n51590 P51590 inV51590 tp1 :=
  ⟨onE_of_intZ 51590 _ _ rfl, nd_ofZ 51590 _ rfl rfl rfl,
   hc_of_intZ 51590 P51590 _ (PtCert.mkQ (61) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (6) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 2: x = 59290
def tp2 : TP := ⟨PtCert.mkQ (59290) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (7114800) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨false, [true, true, false, false, false]⟩, ⟨false, [false, false, true, true, false]⟩⟩
theorem ok2 : TPok n51590 P51590 inV51590 tp2 :=
  ⟨onE_of_intZ 51590 _ _ rfl, nd_ofZ 51590 _ rfl rfl rfl,
   hc_of_intZ 51590 P51590 _ (PtCert.mkQ (77) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (10) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 3: x = -13475
def tp3 : TP := ⟨PtCert.mkQ (-13475) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (5780775) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨true, [false, false, false, true, false]⟩, ⟨true, [false, true, true, true, false]⟩⟩
theorem ok3 : TPok n51590 P51590 inV51590 tp3 :=
  ⟨onE_of_intZ 51590 _ _ rfl, nd_ofZ 51590 _ rfl rfl rfl,
   hc_of_intZ 51590 P51590 _ (PtCert.mkQ (35) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (13) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 4: x = -44890
def tp4 : TP := ⟨PtCert.mkQ (-44890) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (5386800) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨true, [true, true, false, false, false]⟩, ⟨true, [true, true, false, false, true]⟩⟩
theorem ok4 : TPok n51590 P51590 inV51590 tp4 :=
  ⟨onE_of_intZ 51590 _ _ rfl, nd_ofZ 51590 _ rfl rfl rfl,
   hc_of_intZ 51590 P51590 _ (PtCert.mkQ (67) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (12) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 5: x = 262640
def tp5 : TP := ⟨PtCert.mkQ (262640) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (131976600) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨false, [false, true, false, false, true]⟩, ⟨false, [true, false, true, false, true]⟩⟩
theorem ok5 : TPok n51590 P51590 inV51590 tp5 :=
  ⟨onE_of_intZ 51590 _ _ rfl, nd_ofZ 51590 _ rfl rfl rfl,
   hc_of_intZ 51590 P51590 _ (PtCert.mkQ (28) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (15) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

end TP51590

#print axioms TP51590.beqB_eq
#print axioms TP51590.vtor51590
#print axioms TP51590.inv_of_chk
#print axioms TP51590.ne_ofNat
#print axioms TP51590.ok1
#print axioms TP51590.ok2
#print axioms TP51590.ok3
#print axioms TP51590.ok4
#print axioms TP51590.ok5
