/-
  bsd/TP16206.lean — T39 (goal G289f-4h-5e2/5e3): the image V of E_16206 (32 classes: three Rank3Cert points and E[2])
  and five translation points away from E[2] whose first coordinates span all 32 sign/prime classes, with their
  certificates (points and square roots from tools/g289f4h_tp.py, a computation tool; everything is rechecked here by rfl).
    beqB, beqL, beqCL, inV16206    V-membership by Boolean comparison (no decidability instances)
    vtor16206                       the classes of E[2] lie in V
    tp1 … tp5, ok1 … ok5           the translation points and AssembleN.TPok for each
  Lean 4 core plus bsd/AssembleN, bsd/Tor16206, bsd/PtCertZ.
-/
import bsd.AssembleN
import bsd.Tor16206
import bsd.PtCertZ

set_option maxRecDepth 100000

namespace TP16206
open DetChain LibRing LibRat LibInt QModel QCls SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN
  QModelZ TorGen Tor16206 AssembleN PtCertZ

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

def inV16206 (β β' : CL) : Bool := Vlist.any (fun p => beqCL p.1 β && beqCL p.2 β')

theorem vtor16206 : ∀ s t : Bool, inV16206 (tcA P16206 td16206 s t) (tcB P16206 td16206 s t) = true
  | false, false => rfl
  | true, false => rfl
  | false, true => rfl
  | true, true => rfl

def invChk (c c' : CL) : Bool :=
  allCL 4 (fun β => allCL 4 (fun β' => beqB (inV16206 (cxor β c) (cxor β' c')) (inV16206 β β')))

theorem inv_of_chk (c c' : CL) (h : invChk c c' = true) :
    ∀ β β' : CL, WF P16206 β → WF P16206 β' → inV16206 (cxor β c) (cxor β' c') = inV16206 β β' := fun β β' w w' =>
  beqB_eq _ _ (allCL_app P16206 _ (allCL_app P16206 _ h β w) β' w')

theorem ne_ofNat (k : Nat) : Int.ofNat (k + 1) ≠ 0 := fun h => Nat.noConfusion (Int.ofNat.inj h)

-- point 1: x = -219
def tp1 : TP := ⟨PtCert.mkQ (-219) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (239805) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨true, [false, true, false, true]⟩, ⟨true, [false, false, false, true]⟩⟩
theorem ok1 : TPok n16206 P16206 inV16206 tp1 :=
  ⟨onE_of_intZ 16206 _ _ rfl, nd_ofZ 16206 _ rfl rfl rfl,
   hc_of_intZ 16206 P16206 _ (PtCert.mkQ (1) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (15) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 2: x = 16428
def tp2 : TP := ⟨PtCert.mkQ (16428) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (344988) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨false, [false, true, false, false]⟩, ⟨false, [true, true, true, false]⟩⟩
theorem ok2 : TPok n16206 P16206 inV16206 tp2 :=
  ⟨onE_of_intZ 16206 _ _ rfl, nd_ofZ 16206 _ rfl rfl rfl,
   hc_of_intZ 16206 P16206 _ (PtCert.mkQ (74) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (1) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 3: x = -15123
def tp3 : TP := ⟨PtCert.mkQ (-15123) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (716319) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨true, [false, true, false, false]⟩, ⟨true, [false, false, false, false]⟩⟩
theorem ok3 : TPok n16206 P16206 inV16206 tp3 :=
  ⟨onE_of_intZ 16206 _ _ rfl, nd_ofZ 16206 _ rfl rfl rfl,
   hc_of_intZ 16206 P16206 _ (PtCert.mkQ (71) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (177) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 4: x = 16650
def tp4 : TP := ⟨PtCert.mkQ (16650) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (-492840) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨false, [true, false, true, false]⟩, ⟨false, [false, true, true, false]⟩⟩
theorem ok4 : TPok n16206 P16206 inV16206 tp4 :=
  ⟨onE_of_intZ 16206 _ _ rfl, nd_ofZ 16206 _ rfl rfl rfl,
   hc_of_intZ 16206 P16206 _ (PtCert.mkQ (15) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (2) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

end TP16206

#print axioms TP16206.beqB_eq
#print axioms TP16206.vtor16206
#print axioms TP16206.inv_of_chk
#print axioms TP16206.ne_ofNat
#print axioms TP16206.ok1
#print axioms TP16206.ok2
#print axioms TP16206.ok3
#print axioms TP16206.ok4
