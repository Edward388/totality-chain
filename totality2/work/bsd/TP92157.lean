/-
  bsd/TP92157.lean — T39 (goal G289f-4h-5e2/5e3): the image V of E_92157 (32 classes: three Rank3Cert points and E[2])
  and five translation points away from E[2] whose first coordinates span all 32 sign/prime classes, with their
  certificates (points and square roots from tools/g289f4h_tp.py, a computation tool; everything is rechecked here by rfl).
    beqB, beqL, beqCL, inV92157    V-membership by Boolean comparison (no decidability instances)
    vtor92157                       the classes of E[2] lie in V
    tp1 … tp5, ok1 … ok5           the translation points and AssembleN.TPok for each
  Lean 4 core plus bsd/AssembleN, bsd/Tor92157, bsd/PtCertZ.
-/
import bsd.AssembleN
import bsd.Tor92157
import bsd.PtCertZ

set_option maxRecDepth 100000

namespace TP92157
open DetChain LibRing LibRat LibInt QModel QCls SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN
  QModelZ TorGen Tor92157 AssembleN PtCertZ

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
  (⟨false, [false, false, false, false, false]⟩, ⟨false, [false, false, true, false, false]⟩),
  (⟨false, [false, false, false, true, false]⟩, ⟨false, [false, true, false, false, true]⟩),
  (⟨false, [false, false, false, true, false]⟩, ⟨false, [false, true, true, false, true]⟩),
  (⟨false, [false, false, true, false, false]⟩, ⟨false, [true, false, false, true, false]⟩),
  (⟨false, [false, false, true, false, false]⟩, ⟨false, [true, false, true, true, false]⟩),
  (⟨false, [false, false, true, true, false]⟩, ⟨false, [true, true, false, true, true]⟩),
  (⟨false, [false, false, true, true, false]⟩, ⟨false, [true, true, true, true, true]⟩),
  (⟨false, [false, true, false, false, true]⟩, ⟨false, [false, true, false, true, true]⟩),
  (⟨false, [false, true, false, false, true]⟩, ⟨false, [false, true, true, true, true]⟩),
  (⟨false, [false, true, false, true, true]⟩, ⟨false, [false, false, false, true, false]⟩),
  (⟨false, [false, true, false, true, true]⟩, ⟨false, [false, false, true, true, false]⟩),
  (⟨false, [false, true, true, false, true]⟩, ⟨false, [true, true, false, false, true]⟩),
  (⟨false, [false, true, true, false, true]⟩, ⟨false, [true, true, true, false, true]⟩),
  (⟨false, [false, true, true, true, true]⟩, ⟨false, [true, false, false, false, false]⟩),
  (⟨false, [false, true, true, true, true]⟩, ⟨false, [true, false, true, false, false]⟩),
  (⟨true, [false, false, false, false, false]⟩, ⟨true, [false, true, false, true, true]⟩),
  (⟨true, [false, false, false, false, false]⟩, ⟨true, [false, true, true, true, true]⟩),
  (⟨true, [false, false, false, true, false]⟩, ⟨true, [false, false, false, true, false]⟩),
  (⟨true, [false, false, false, true, false]⟩, ⟨true, [false, false, true, true, false]⟩),
  (⟨true, [false, false, true, false, false]⟩, ⟨true, [true, true, false, false, true]⟩),
  (⟨true, [false, false, true, false, false]⟩, ⟨true, [true, true, true, false, true]⟩),
  (⟨true, [false, false, true, true, false]⟩, ⟨true, [true, false, false, false, false]⟩),
  (⟨true, [false, false, true, true, false]⟩, ⟨true, [true, false, true, false, false]⟩),
  (⟨true, [false, true, false, false, true]⟩, ⟨true, [false, false, false, false, false]⟩),
  (⟨true, [false, true, false, false, true]⟩, ⟨true, [false, false, true, false, false]⟩),
  (⟨true, [false, true, false, true, true]⟩, ⟨true, [false, true, false, false, true]⟩),
  (⟨true, [false, true, false, true, true]⟩, ⟨true, [false, true, true, false, true]⟩),
  (⟨true, [false, true, true, false, true]⟩, ⟨true, [true, false, false, true, false]⟩),
  (⟨true, [false, true, true, false, true]⟩, ⟨true, [true, false, true, true, false]⟩),
  (⟨true, [false, true, true, true, true]⟩, ⟨true, [true, true, false, true, true]⟩),
  (⟨true, [false, true, true, true, true]⟩, ⟨true, [true, true, true, true, true]⟩)]

def inV92157 (β β' : CL) : Bool := Vlist.any (fun p => beqCL p.1 β && beqCL p.2 β')

theorem vtor92157 : ∀ s t : Bool, inV92157 (tcA P92157 td92157 s t) (tcB P92157 td92157 s t) = true
  | false, false => rfl
  | true, false => rfl
  | false, true => rfl
  | true, true => rfl

def invChk (c c' : CL) : Bool :=
  allCL 5 (fun β => allCL 5 (fun β' => beqB (inV92157 (cxor β c) (cxor β' c')) (inV92157 β β')))

theorem inv_of_chk (c c' : CL) (h : invChk c c' = true) :
    ∀ β β' : CL, WF P92157 β → WF P92157 β' → inV92157 (cxor β c) (cxor β' c') = inV92157 β β' := fun β β' w w' =>
  beqB_eq _ _ (allCL_app P92157 _ (allCL_app P92157 _ h β w) β' w')

theorem ne_ofNat (k : Nat) : Int.ofNat (k + 1) ≠ 0 := fun h => Nat.noConfusion (Int.ofNat.inj h)

-- point 1: x = -5525
def tp1 : TP := ⟨PtCert.mkQ (-5525) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (6837740) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨true, [false, false, true, true, false]⟩, ⟨true, [true, false, false, false, false]⟩⟩
theorem ok1 : TPok n92157 P92157 inV92157 tp1 :=
  ⟨onE_of_intZ 92157 _ _ rfl, nd_ofZ 92157 _ rfl rfl rfl,
   hc_of_intZ 92157 P92157 _ (PtCert.mkQ (5) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (221) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 2: x = 184093
def tp2 : TP := ⟨PtCert.mkQ (184093) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (68377400) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨false, [false, false, true, false, false]⟩, ⟨false, [true, false, false, true, false]⟩⟩
theorem ok2 : TPok n92157 P92157 inV92157 tp2 :=
  ⟨onE_of_intZ 92157 _ _ rfl, nd_ofZ 92157 _ rfl rfl rfl,
   hc_of_intZ 92157 P92157 _ (PtCert.mkQ (119) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (52) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 3: x = -81732
def tp3 : TP := ⟨PtCert.mkQ (-81732) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (-12172230) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨true, [false, true, false, false, true]⟩, ⟨true, [false, false, false, false, false]⟩⟩
theorem ok3 : TPok n92157 P92157 inV92157 tp3 :=
  ⟨onE_of_intZ 92157 _ _ rfl, nd_ofZ 92157 _ rfl rfl rfl,
   hc_of_intZ 92157 P92157 _ (PtCert.mkQ (14) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (417) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 4: x = -2260557/49
def tp4 : TP := ⟨PtCert.mkQ (-2260557) 49 (Nat.succ_pos 48) (-11) (507472) rfl, PtCert.mkQ (5877448200) 343 (Nat.succ_pos 342) (-69) (1182343807) rfl, ⟨true, [false, false, true, false, false]⟩, ⟨true, [true, true, true, false, true]⟩⟩
theorem ok4 : TPok n92157 P92157 inV92157 tp4 :=
  ⟨onE_of_intZ 92157 _ _ rfl, nd_ofZ 92157 _ rfl rfl rfl,
   hc_of_intZ 92157 P92157 _ (PtCert.mkQ (417) 7 (Nat.succ_pos 6) (2) (-119) rfl) (PtCert.mkQ (25) 7 (Nat.succ_pos 6) (2) (-7) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

end TP92157

#print axioms TP92157.beqB_eq
#print axioms TP92157.vtor92157
#print axioms TP92157.inv_of_chk
#print axioms TP92157.ne_ofNat
#print axioms TP92157.ok1
#print axioms TP92157.ok2
#print axioms TP92157.ok3
#print axioms TP92157.ok4
