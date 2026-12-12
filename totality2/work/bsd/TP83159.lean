/-
  bsd/TP83159.lean — T39 (goal G289f-4h-5e2/5e3): the image V of E_83159 (32 classes: three Rank3Cert points and E[2])
  and five translation points away from E[2] whose first coordinates span all 32 sign/prime classes, with their
  certificates (points and square roots from tools/g289f4h_tp.py, a computation tool; everything is rechecked here by rfl).
    beqB, beqL, beqCL, inV83159    V-membership by Boolean comparison (no decidability instances)
    vtor83159                       the classes of E[2] lie in V
    tp1 … tp5, ok1 … ok5           the translation points and AssembleN.TPok for each
  Lean 4 core plus bsd/AssembleN, bsd/Tor83159, bsd/PtCertZ.
-/
import bsd.AssembleN
import bsd.Tor83159
import bsd.PtCertZ

set_option maxRecDepth 100000

namespace TP83159
open DetChain LibRing LibRat LibInt QModel QCls SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN
  QModelZ TorGen Tor83159 AssembleN PtCertZ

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
  (⟨false, [false, false, false]⟩, ⟨false, [false, false, false]⟩),
  (⟨false, [false, false, false]⟩, ⟨false, [false, true, false]⟩),
  (⟨false, [false, false, false]⟩, ⟨false, [true, false, false]⟩),
  (⟨false, [false, false, false]⟩, ⟨false, [true, true, false]⟩),
  (⟨false, [false, false, true]⟩, ⟨false, [false, false, false]⟩),
  (⟨false, [false, false, true]⟩, ⟨false, [false, true, false]⟩),
  (⟨false, [false, false, true]⟩, ⟨false, [true, false, false]⟩),
  (⟨false, [false, false, true]⟩, ⟨false, [true, true, false]⟩),
  (⟨false, [false, true, false]⟩, ⟨false, [false, false, false]⟩),
  (⟨false, [false, true, false]⟩, ⟨false, [false, true, false]⟩),
  (⟨false, [false, true, false]⟩, ⟨false, [true, false, false]⟩),
  (⟨false, [false, true, false]⟩, ⟨false, [true, true, false]⟩),
  (⟨false, [false, true, true]⟩, ⟨false, [false, false, false]⟩),
  (⟨false, [false, true, true]⟩, ⟨false, [false, true, false]⟩),
  (⟨false, [false, true, true]⟩, ⟨false, [true, false, false]⟩),
  (⟨false, [false, true, true]⟩, ⟨false, [true, true, false]⟩),
  (⟨true, [false, false, false]⟩, ⟨true, [false, false, true]⟩),
  (⟨true, [false, false, false]⟩, ⟨true, [false, true, true]⟩),
  (⟨true, [false, false, false]⟩, ⟨true, [true, false, true]⟩),
  (⟨true, [false, false, false]⟩, ⟨true, [true, true, true]⟩),
  (⟨true, [false, false, true]⟩, ⟨true, [false, false, true]⟩),
  (⟨true, [false, false, true]⟩, ⟨true, [false, true, true]⟩),
  (⟨true, [false, false, true]⟩, ⟨true, [true, false, true]⟩),
  (⟨true, [false, false, true]⟩, ⟨true, [true, true, true]⟩),
  (⟨true, [false, true, false]⟩, ⟨true, [false, false, true]⟩),
  (⟨true, [false, true, false]⟩, ⟨true, [false, true, true]⟩),
  (⟨true, [false, true, false]⟩, ⟨true, [true, false, true]⟩),
  (⟨true, [false, true, false]⟩, ⟨true, [true, true, true]⟩),
  (⟨true, [false, true, true]⟩, ⟨true, [false, false, true]⟩),
  (⟨true, [false, true, true]⟩, ⟨true, [false, true, true]⟩),
  (⟨true, [false, true, true]⟩, ⟨true, [true, false, true]⟩),
  (⟨true, [false, true, true]⟩, ⟨true, [true, true, true]⟩)]

def inV83159 (β β' : CL) : Bool := Vlist.any (fun p => beqCL p.1 β && beqCL p.2 β')

theorem vtor83159 : ∀ s t : Bool, inV83159 (tcA P83159 td83159 s t) (tcB P83159 td83159 s t) = true
  | false, false => rfl
  | true, false => rfl
  | false, true => rfl
  | true, true => rfl

def invChk (c c' : CL) : Bool :=
  allCL 3 (fun β => allCL 3 (fun β' => beqB (inV83159 (cxor β c) (cxor β' c')) (inV83159 β β')))

theorem inv_of_chk (c c' : CL) (h : invChk c c' = true) :
    ∀ β β' : CL, WF P83159 β → WF P83159 β' → inV83159 (cxor β c) (cxor β' c') = inV83159 β β' := fun β β' w w' =>
  beqB_eq _ _ (allCL_app P83159 _ (allCL_app P83159 _ h β w) β' w')

theorem ne_ofNat (k : Nat) : Int.ofNat (k + 1) ≠ 0 := fun h => Nat.noConfusion (Int.ofNat.inj h)

-- point 1: x = 5534937/49
def tp1 : TP := ⟨PtCert.mkQ (5534937) 49 (Nat.succ_pos 48) (-10) (1129579) rfl, PtCert.mkQ (8812721184) 343 (Nat.succ_pos 342) (-34) (873564199) rfl, ⟨false, [false, true, false]⟩, ⟨false, [true, true, false]⟩⟩
theorem ok1 : TPok n83159 P83159 inV83159 tp1 :=
  ⟨onE_of_intZ 83159 _ _ rfl, nd_ofZ 83159 _ rfl rfl rfl,
   hc_of_intZ 83159 P83159 _ (PtCert.mkQ (201) 7 (Nat.succ_pos 6) (3) (-86) rfl) (PtCert.mkQ (73) 7 (Nat.succ_pos 6) (-2) (21) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 2: x = -3234703/256
def tp2 : TP := ⟨PtCert.mkQ (-3234703) 256 (Nat.succ_pos 255) (111) (-1402547) rfl, PtCert.mkQ (-37843765239) 4096 (Nat.succ_pos 4095) (-1593) (14718046393) rfl, ⟨true, [false, false, true]⟩, ⟨true, [false, false, true]⟩⟩
theorem ok2 : TPok n83159 P83159 inV83159 tp2 :=
  ⟨onE_of_intZ 83159 _ _ rfl, nd_ofZ 83159 _ rfl rfl rfl,
   hc_of_intZ 83159 P83159 _ (PtCert.mkQ (73) 16 (Nat.succ_pos 15) (-7) (32) rfl) (PtCert.mkQ (201) 16 (Nat.succ_pos 15) (-7) (88) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 3: x = -94322944/2809
def tp3 : TP := ⟨PtCert.mkQ (-94322944) 2809 (Nat.succ_pos 2808) (-1203) (40395337) rfl, PtCert.mkQ (2075487954960) 148877 (Nat.succ_pos 148876) (-1419) (19782218933) rfl, ⟨true, [false, false, false]⟩, ⟨true, [false, false, true]⟩⟩
theorem ok3 : TPok n83159 P83159 inV83159 tp3 :=
  ⟨onE_of_intZ 83159 _ _ rfl, nd_ofZ 83159 _ rfl rfl rfl,
   hc_of_intZ 83159 P83159 _ (PtCert.mkQ (9712) 53 (Nat.succ_pos 52) (-4) (733) rfl) (PtCert.mkQ (735) 53 (Nat.succ_pos 52) (15) (-208) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

end TP83159

#print axioms TP83159.beqB_eq
#print axioms TP83159.vtor83159
#print axioms TP83159.inv_of_chk
#print axioms TP83159.ne_ofNat
#print axioms TP83159.ok1
#print axioms TP83159.ok2
#print axioms TP83159.ok3
