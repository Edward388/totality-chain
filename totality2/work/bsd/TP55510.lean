/-
  bsd/TP55510.lean — T39 (goal G289f-4h-5e2/5e3): the image V of E_55510 (32 classes: three Rank3Cert points and E[2])
  and five translation points away from E[2] whose first coordinates span all 32 sign/prime classes, with their
  certificates (points and square roots from tools/g289f4h_tp.py, a computation tool; everything is rechecked here by rfl).
    beqB, beqL, beqCL, inV55510    V-membership by Boolean comparison (no decidability instances)
    vtor55510                       the classes of E[2] lie in V
    tp1 … tp5, ok1 … ok5           the translation points and AssembleN.TPok for each
  Lean 4 core plus bsd/AssembleN, bsd/Tor55510, bsd/PtCertZ.
-/
import bsd.AssembleN
import bsd.Tor55510
import bsd.PtCertZ

set_option maxRecDepth 100000

namespace TP55510
open DetChain LibRing LibRat LibInt QModel QCls SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN
  QModelZ TorGen Tor55510 AssembleN PtCertZ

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
  (⟨false, [false, false, false, false, false]⟩, ⟨false, [false, true, false, true, false]⟩),
  (⟨false, [false, false, false, false, true]⟩, ⟨false, [false, false, true, true, true]⟩),
  (⟨false, [false, false, false, false, true]⟩, ⟨false, [false, true, true, false, true]⟩),
  (⟨false, [false, true, false, true, false]⟩, ⟨false, [false, false, false, true, true]⟩),
  (⟨false, [false, true, false, true, false]⟩, ⟨false, [false, true, false, false, true]⟩),
  (⟨false, [false, true, false, true, true]⟩, ⟨false, [false, false, true, false, false]⟩),
  (⟨false, [false, true, false, true, true]⟩, ⟨false, [false, true, true, true, false]⟩),
  (⟨false, [true, false, true, false, false]⟩, ⟨false, [true, false, true, false, false]⟩),
  (⟨false, [true, false, true, false, false]⟩, ⟨false, [true, true, true, true, false]⟩),
  (⟨false, [true, false, true, false, true]⟩, ⟨false, [true, false, false, true, true]⟩),
  (⟨false, [true, false, true, false, true]⟩, ⟨false, [true, true, false, false, true]⟩),
  (⟨false, [true, true, true, true, false]⟩, ⟨false, [true, false, true, true, true]⟩),
  (⟨false, [true, true, true, true, false]⟩, ⟨false, [true, true, true, false, true]⟩),
  (⟨false, [true, true, true, true, true]⟩, ⟨false, [true, false, false, false, false]⟩),
  (⟨false, [true, true, true, true, true]⟩, ⟨false, [true, true, false, true, false]⟩),
  (⟨true, [false, false, false, false, false]⟩, ⟨true, [true, false, true, false, true]⟩),
  (⟨true, [false, false, false, false, false]⟩, ⟨true, [true, true, true, true, true]⟩),
  (⟨true, [false, false, false, false, true]⟩, ⟨true, [true, false, false, true, false]⟩),
  (⟨true, [false, false, false, false, true]⟩, ⟨true, [true, true, false, false, false]⟩),
  (⟨true, [false, true, false, true, false]⟩, ⟨true, [true, false, true, true, false]⟩),
  (⟨true, [false, true, false, true, false]⟩, ⟨true, [true, true, true, false, false]⟩),
  (⟨true, [false, true, false, true, true]⟩, ⟨true, [true, false, false, false, true]⟩),
  (⟨true, [false, true, false, true, true]⟩, ⟨true, [true, true, false, true, true]⟩),
  (⟨true, [true, false, true, false, false]⟩, ⟨true, [false, false, false, false, true]⟩),
  (⟨true, [true, false, true, false, false]⟩, ⟨true, [false, true, false, true, true]⟩),
  (⟨true, [true, false, true, false, true]⟩, ⟨true, [false, false, true, true, false]⟩),
  (⟨true, [true, false, true, false, true]⟩, ⟨true, [false, true, true, false, false]⟩),
  (⟨true, [true, true, true, true, false]⟩, ⟨true, [false, false, false, true, false]⟩),
  (⟨true, [true, true, true, true, false]⟩, ⟨true, [false, true, false, false, false]⟩),
  (⟨true, [true, true, true, true, true]⟩, ⟨true, [false, false, true, false, true]⟩),
  (⟨true, [true, true, true, true, true]⟩, ⟨true, [false, true, true, true, true]⟩)]

def inV55510 (β β' : CL) : Bool := Vlist.any (fun p => beqCL p.1 β && beqCL p.2 β')

theorem vtor55510 : ∀ s t : Bool, inV55510 (tcA P55510 td55510 s t) (tcB P55510 td55510 s t) = true
  | false, false => rfl
  | true, false => rfl
  | false, true => rfl
  | true, true => rfl

def invChk (c c' : CL) : Bool :=
  allCL 5 (fun β => allCL 5 (fun β' => beqB (inV55510 (cxor β c) (cxor β' c')) (inV55510 β β')))

theorem inv_of_chk (c c' : CL) (h : invChk c c' = true) :
    ∀ β β' : CL, WF P55510 β → WF P55510 β' → inV55510 (cxor β c) (cxor β' c') = inV55510 β β' := fun β β' w w' =>
  beqB_eq _ _ (allCL_app P55510 _ (allCL_app P55510 _ h β w) β' w')

theorem ne_ofNat (k : Nat) : Int.ofNat (k + 1) ≠ 0 := fun h => Nat.noConfusion (Int.ofNat.inj h)

-- point 1: x = 59150
def tp1 : TP := ⟨PtCert.mkQ (59150) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (4968600) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨false, [true, false, true, false, false]⟩, ⟨false, [true, true, true, true, false]⟩⟩
theorem ok1 : TPok n55510 P55510 inV55510 tp1 :=
  ⟨onE_of_intZ 55510 _ _ rfl, nd_ofZ 55510 _ rfl rfl rfl,
   hc_of_intZ 55510 P55510 _ (PtCert.mkQ (65) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (2) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 2: x = 74725
def tp2 : TP := ⟨PtCert.mkQ (74725) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (13674675) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨false, [false, false, false, false, true]⟩, ⟨false, [false, true, true, false, true]⟩⟩
theorem ok2 : TPok n55510 P55510 inV55510 tp2 :=
  ⟨onE_of_intZ 55510 _ _ rfl, nd_ofZ 55510 _ rfl rfl rfl,
   hc_of_intZ 55510 P55510 _ (PtCert.mkQ (35) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (3) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 3: x = -41236
def tp3 : TP := ⟨PtCert.mkQ (-41236) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (7546188) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨true, [false, false, false, false, true]⟩, ⟨true, [true, false, false, true, false]⟩⟩
theorem ok3 : TPok n55510 P55510 inV55510 tp3 :=
  ⟨onE_of_intZ 55510 _ _ rfl, nd_ofZ 55510 _ rfl rfl rfl,
   hc_of_intZ 55510 P55510 _ (PtCert.mkQ (26) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (61) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 4: x = -8190
def tp4 : TP := ⟨PtCert.mkQ (-8190) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (-4968600) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨true, [true, true, true, true, false]⟩, ⟨true, [false, false, false, true, false]⟩⟩
theorem ok4 : TPok n55510 P55510 inV55510 tp4 :=
  ⟨onE_of_intZ 55510 _ _ rfl, nd_ofZ 55510 _ rfl rfl rfl,
   hc_of_intZ 55510 P55510 _ (PtCert.mkQ (3) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (70) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

end TP55510

#print axioms TP55510.beqB_eq
#print axioms TP55510.vtor55510
#print axioms TP55510.inv_of_chk
#print axioms TP55510.ne_ofNat
#print axioms TP55510.ok1
#print axioms TP55510.ok2
#print axioms TP55510.ok3
#print axioms TP55510.ok4
