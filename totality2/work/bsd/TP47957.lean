/-
  bsd/TP47957.lean — T39 (goal G289f-4h-5e2/5e3): the image V of E_47957 (32 classes: three Rank3Cert points and E[2])
  and five translation points away from E[2] whose first coordinates span all 32 sign/prime classes, with their
  certificates (points and square roots from tools/g289f4h_tp.py, a computation tool; everything is rechecked here by rfl).
    beqB, beqL, beqCL, inV47957    V-membership by Boolean comparison (no decidability instances)
    vtor47957                       the classes of E[2] lie in V
    tp1 … tp5, ok1 … ok5           the translation points and AssembleN.TPok for each
  Lean 4 core plus bsd/AssembleN, bsd/Tor47957, bsd/PtCertZ.
-/
import bsd.AssembleN
import bsd.Tor47957
import bsd.PtCertZ

set_option maxRecDepth 100000

namespace TP47957
open DetChain LibRing LibRat LibInt QModel QCls SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN
  QModelZ TorGen Tor47957 AssembleN PtCertZ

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
  (⟨false, [false, false, false, false, false]⟩, ⟨false, [false, false, true, true, false]⟩),
  (⟨false, [false, false, false, true, false]⟩, ⟨false, [false, true, false, true, true]⟩),
  (⟨false, [false, false, false, true, false]⟩, ⟨false, [false, true, true, false, true]⟩),
  (⟨false, [false, false, true, false, false]⟩, ⟨false, [true, true, false, true, true]⟩),
  (⟨false, [false, false, true, false, false]⟩, ⟨false, [true, true, true, false, true]⟩),
  (⟨false, [false, false, true, true, false]⟩, ⟨false, [true, false, false, false, false]⟩),
  (⟨false, [false, false, true, true, false]⟩, ⟨false, [true, false, true, true, false]⟩),
  (⟨false, [false, true, false, false, true]⟩, ⟨false, [false, false, false, false, false]⟩),
  (⟨false, [false, true, false, false, true]⟩, ⟨false, [false, false, true, true, false]⟩),
  (⟨false, [false, true, false, true, true]⟩, ⟨false, [false, true, false, true, true]⟩),
  (⟨false, [false, true, false, true, true]⟩, ⟨false, [false, true, true, false, true]⟩),
  (⟨false, [false, true, true, false, true]⟩, ⟨false, [true, true, false, true, true]⟩),
  (⟨false, [false, true, true, false, true]⟩, ⟨false, [true, true, true, false, true]⟩),
  (⟨false, [false, true, true, true, true]⟩, ⟨false, [true, false, false, false, false]⟩),
  (⟨false, [false, true, true, true, true]⟩, ⟨false, [true, false, true, true, false]⟩),
  (⟨true, [false, false, false, false, false]⟩, ⟨true, [false, true, false, false, true]⟩),
  (⟨true, [false, false, false, false, false]⟩, ⟨true, [false, true, true, true, true]⟩),
  (⟨true, [false, false, false, true, false]⟩, ⟨true, [false, false, false, true, false]⟩),
  (⟨true, [false, false, false, true, false]⟩, ⟨true, [false, false, true, false, false]⟩),
  (⟨true, [false, false, true, false, false]⟩, ⟨true, [true, false, false, true, false]⟩),
  (⟨true, [false, false, true, false, false]⟩, ⟨true, [true, false, true, false, false]⟩),
  (⟨true, [false, false, true, true, false]⟩, ⟨true, [true, true, false, false, true]⟩),
  (⟨true, [false, false, true, true, false]⟩, ⟨true, [true, true, true, true, true]⟩),
  (⟨true, [false, true, false, false, true]⟩, ⟨true, [false, true, false, false, true]⟩),
  (⟨true, [false, true, false, false, true]⟩, ⟨true, [false, true, true, true, true]⟩),
  (⟨true, [false, true, false, true, true]⟩, ⟨true, [false, false, false, true, false]⟩),
  (⟨true, [false, true, false, true, true]⟩, ⟨true, [false, false, true, false, false]⟩),
  (⟨true, [false, true, true, false, true]⟩, ⟨true, [true, false, false, true, false]⟩),
  (⟨true, [false, true, true, false, true]⟩, ⟨true, [true, false, true, false, false]⟩),
  (⟨true, [false, true, true, true, true]⟩, ⟨true, [true, true, false, false, true]⟩),
  (⟨true, [false, true, true, true, true]⟩, ⟨true, [true, true, true, true, true]⟩)]

def inV47957 (β β' : CL) : Bool := Vlist.any (fun p => beqCL p.1 β && beqCL p.2 β')

theorem vtor47957 : ∀ s t : Bool, inV47957 (tcA P47957 td47957 s t) (tcB P47957 td47957 s t) = true
  | false, false => rfl
  | true, false => rfl
  | false, true => rfl
  | true, true => rfl

def invChk (c c' : CL) : Bool :=
  allCL 5 (fun β => allCL 5 (fun β' => beqB (inV47957 (cxor β c) (cxor β' c')) (inV47957 β β')))

theorem inv_of_chk (c c' : CL) (h : invChk c c' = true) :
    ∀ β β' : CL, WF P47957 β → WF P47957 β' → inV47957 (cxor β c) (cxor β' c') = inV47957 β β' := fun β β' w w' =>
  beqB_eq _ _ (allCL_app P47957 _ (allCL_app P47957 _ h β w) β' w')

theorem ne_ofNat (k : Nat) : Int.ofNat (k + 1) ≠ 0 := fun h => Nat.noConfusion (Int.ofNat.inj h)

-- point 1: x = -868
def tp1 : TP := ⟨PtCert.mkQ (-868) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (1412670) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨true, [false, true, false, false, true]⟩, ⟨true, [false, true, false, false, true]⟩⟩
theorem ok1 : TPok n47957 P47957 inV47957 tp1 :=
  ⟨onE_of_intZ 47957 _ _ rfl, nd_ofZ 47957 _ rfl rfl rfl,
   hc_of_intZ 47957 P47957 _ (PtCert.mkQ (2) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (15) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 2: x = -3757
def tp2 : TP := ⟨PtCert.mkQ (-3757) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (2930460) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨true, [false, false, true, false, false]⟩, ⟨true, [true, false, false, true, false]⟩⟩
theorem ok2 : TPok n47957 P47957 inV47957 tp2 :=
  ⟨onE_of_intZ 47957 _ _ rfl, nd_ofZ 47957 _ rfl rfl rfl,
   hc_of_intZ 47957 P47957 _ (PtCert.mkQ (17) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (39) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 3: x = 49725
def tp3 : TP := ⟨PtCert.mkQ (49725) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (-2930460) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨false, [false, false, true, true, false]⟩, ⟨false, [true, false, true, true, false]⟩⟩
theorem ok3 : TPok n47957 P47957 inV47957 tp3 :=
  ⟨onE_of_intZ 47957 _ _ rfl, nd_ofZ 47957 _ rfl rfl rfl,
   hc_of_intZ 47957 P47957 _ (PtCert.mkQ (15) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (2) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 4: x = 612157
def tp4 : TP := ⟨PtCert.mkQ (612157) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (477482460) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨false, [false, false, true, false, false]⟩, ⟨false, [true, true, true, false, true]⟩⟩
theorem ok4 : TPok n47957 P47957 inV47957 tp4 :=
  ⟨onE_of_intZ 47957 _ _ rfl, nd_ofZ 47957 _ rfl rfl rfl,
   hc_of_intZ 47957 P47957 _ (PtCert.mkQ (217) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (10) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

end TP47957

#print axioms TP47957.beqB_eq
#print axioms TP47957.vtor47957
#print axioms TP47957.inv_of_chk
#print axioms TP47957.ne_ofNat
#print axioms TP47957.ok1
#print axioms TP47957.ok2
#print axioms TP47957.ok3
#print axioms TP47957.ok4
