/-
  bsd/TP150990.lean — T39 (goal G289f-4h-5e2/5e3): the image V of E_150990 (32 classes: three Rank3Cert points and E[2])
  and five translation points away from E[2] whose first coordinates span all 32 sign/prime classes, with their
  certificates (points and square roots from tools/g289f4h_tp.py, a computation tool; everything is rechecked here by rfl).
    beqB, beqL, beqCL, inV150990    V-membership by Boolean comparison (no decidability instances)
    vtor150990                       the classes of E[2] lie in V
    tp1 … tp5, ok1 … ok5           the translation points and AssembleN.TPok for each
  Lean 4 core plus bsd/AssembleN, bsd/Tor150990, bsd/PtCertZ.
-/
import bsd.AssembleN
import bsd.Tor150990
import bsd.PtCertZ

set_option maxRecDepth 100000

namespace TP150990
open DetChain LibRing LibRat LibInt QModel QCls SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN
  QModelZ TorGen Tor150990 AssembleN PtCertZ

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
  (⟨false, [false, false, false, false, true]⟩, ⟨false, [true, true, true, true, false]⟩),
  (⟨false, [false, false, true, true, false]⟩, ⟨false, [true, true, true, false, false]⟩),
  (⟨false, [false, false, true, true, true]⟩, ⟨false, [false, false, false, true, false]⟩),
  (⟨false, [false, true, false, true, false]⟩, ⟨false, [false, true, true, false, false]⟩),
  (⟨false, [false, true, false, true, true]⟩, ⟨false, [true, false, false, true, false]⟩),
  (⟨false, [false, true, true, false, false]⟩, ⟨false, [true, false, false, false, false]⟩),
  (⟨false, [false, true, true, false, true]⟩, ⟨false, [false, true, true, true, false]⟩),
  (⟨false, [true, false, false, true, false]⟩, ⟨false, [true, true, true, true, false]⟩),
  (⟨false, [true, false, false, true, true]⟩, ⟨false, [false, false, false, false, false]⟩),
  (⟨false, [true, false, true, false, false]⟩, ⟨false, [false, false, false, true, false]⟩),
  (⟨false, [true, false, true, false, true]⟩, ⟨false, [true, true, true, false, false]⟩),
  (⟨false, [true, true, false, false, false]⟩, ⟨false, [true, false, false, true, false]⟩),
  (⟨false, [true, true, false, false, true]⟩, ⟨false, [false, true, true, false, false]⟩),
  (⟨false, [true, true, true, true, false]⟩, ⟨false, [false, true, true, true, false]⟩),
  (⟨false, [true, true, true, true, true]⟩, ⟨false, [true, false, false, false, false]⟩),
  (⟨true, [false, false, false, false, false]⟩, ⟨true, [true, true, true, true, true]⟩),
  (⟨true, [false, false, false, false, true]⟩, ⟨true, [false, false, false, false, true]⟩),
  (⟨true, [false, false, true, true, false]⟩, ⟨true, [false, false, false, true, true]⟩),
  (⟨true, [false, false, true, true, true]⟩, ⟨true, [true, true, true, false, true]⟩),
  (⟨true, [false, true, false, true, false]⟩, ⟨true, [true, false, false, true, true]⟩),
  (⟨true, [false, true, false, true, true]⟩, ⟨true, [false, true, true, false, true]⟩),
  (⟨true, [false, true, true, false, false]⟩, ⟨true, [false, true, true, true, true]⟩),
  (⟨true, [false, true, true, false, true]⟩, ⟨true, [true, false, false, false, true]⟩),
  (⟨true, [true, false, false, true, false]⟩, ⟨true, [false, false, false, false, true]⟩),
  (⟨true, [true, false, false, true, true]⟩, ⟨true, [true, true, true, true, true]⟩),
  (⟨true, [true, false, true, false, false]⟩, ⟨true, [true, true, true, false, true]⟩),
  (⟨true, [true, false, true, false, true]⟩, ⟨true, [false, false, false, true, true]⟩),
  (⟨true, [true, true, false, false, false]⟩, ⟨true, [false, true, true, false, true]⟩),
  (⟨true, [true, true, false, false, true]⟩, ⟨true, [true, false, false, true, true]⟩),
  (⟨true, [true, true, true, true, false]⟩, ⟨true, [true, false, false, false, true]⟩),
  (⟨true, [true, true, true, true, true]⟩, ⟨true, [false, true, true, true, true]⟩)]

def inV150990 (β β' : CL) : Bool := Vlist.any (fun p => beqCL p.1 β && beqCL p.2 β')

theorem vtor150990 : ∀ s t : Bool, inV150990 (tcA P150990 td150990 s t) (tcB P150990 td150990 s t) = true
  | false, false => rfl
  | true, false => rfl
  | false, true => rfl
  | true, true => rfl

def invChk (c c' : CL) : Bool :=
  allCL 5 (fun β => allCL 5 (fun β' => beqB (inV150990 (cxor β c) (cxor β' c')) (inV150990 β β')))

theorem inv_of_chk (c c' : CL) (h : invChk c c' = true) :
    ∀ β β' : CL, WF P150990 β → WF P150990 β' → inV150990 (cxor β c) (cxor β' c') = inV150990 β β' := fun β β' w w' =>
  beqB_eq _ _ (allCL_app P150990 _ (allCL_app P150990 _ h β w) β' w')

theorem ne_ofNat (k : Nat) : Int.ofNat (k + 1) ≠ 0 := fun h => Nat.noConfusion (Int.ofNat.inj h)

-- point 1: x = 152460
def tp1 : TP := ⟨PtCert.mkQ (152460) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (8246700) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨false, [false, false, true, true, false]⟩, ⟨false, [true, true, true, false, false]⟩⟩
theorem ok1 : TPok n150990 P150990 inV150990 tp1 :=
  ⟨onE_of_intZ 150990 _ _ rfl, nd_ofZ 150990 _ rfl rfl rfl,
   hc_of_intZ 150990 P150990 _ (PtCert.mkQ (66) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (7) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 2: x = 151725
def tp2 : TP := ⟨PtCert.mkQ (151725) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (5810175) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨false, [false, true, false, true, false]⟩, ⟨false, [false, true, true, false, false]⟩⟩
theorem ok2 : TPok n150990 P150990 inV150990 tp2 :=
  ⟨onE_of_intZ 150990 _ _ rfl, nd_ofZ 150990 _ rfl rfl rfl,
   hc_of_intZ 150990 P150990 _ (PtCert.mkQ (85) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (7) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 3: x = 823690
def tp3 : TP := ⟨PtCert.mkQ (823690) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (734892200) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨false, [true, false, true, false, false]⟩, ⟨false, [false, false, false, true, false]⟩⟩
theorem ok3 : TPok n150990 P150990 inV150990 tp3 :=
  ⟨onE_of_intZ 150990 _ _ rfl, nd_ofZ 150990 _ rfl rfl rfl,
   hc_of_intZ 150990 P150990 _ (PtCert.mkQ (287) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (310) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 4: x = -86999/4
def tp4 : TP := ⟨PtCert.mkQ (-86999) 4 (Nat.succ_pos 3) (-1) (21750) rfl, PtCert.mkQ (176283701) 8 (Nat.succ_pos 7) (-3) (66106388) rfl, ⟨true, [false, false, false, false, true]⟩, ⟨true, [false, false, false, false, true]⟩⟩
theorem ok4 : TPok n150990 P150990 inV150990 tp4 :=
  ⟨onE_of_intZ 150990 _ _ rfl, nd_ofZ 150990 _ rfl rfl rfl,
   hc_of_intZ 150990 P150990 _ (PtCert.mkQ (11) 2 (Nat.succ_pos 1) (1) (-5) rfl) (PtCert.mkQ (31) 2 (Nat.succ_pos 1) (1) (-15) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 5: x = 31168650
def tp5 : TP := ⟨PtCert.mkQ (31168650) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (-174009072600) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨false, [true, true, false, false, true]⟩, ⟨false, [false, true, true, false, false]⟩⟩
theorem ok5 : TPok n150990 P150990 inV150990 tp5 :=
  ⟨onE_of_intZ 150990 _ _ rfl, nd_ofZ 150990 _ rfl rfl rfl,
   hc_of_intZ 150990 P150990 _ (PtCert.mkQ (85) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (1438) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

end TP150990

#print axioms TP150990.beqB_eq
#print axioms TP150990.vtor150990
#print axioms TP150990.inv_of_chk
#print axioms TP150990.ne_ofNat
#print axioms TP150990.ok1
#print axioms TP150990.ok2
#print axioms TP150990.ok3
#print axioms TP150990.ok4
#print axioms TP150990.ok5
