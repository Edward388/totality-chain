/-
  bsd/TP120414.lean — T39 (goal G289f-4h-5e2/5e3): the image V of E_120414 (32 classes: three Rank3Cert points and E[2])
  and five translation points away from E[2] whose first coordinates span all 32 sign/prime classes, with their
  certificates (points and square roots from tools/g289f4h_tp.py, a computation tool; everything is rechecked here by rfl).
    beqB, beqL, beqCL, inV120414    V-membership by Boolean comparison (no decidability instances)
    vtor120414                       the classes of E[2] lie in V
    tp1 … tp5, ok1 … ok5           the translation points and AssembleN.TPok for each
  Lean 4 core plus bsd/AssembleN, bsd/Tor120414, bsd/PtCertZ.
-/
import bsd.AssembleN
import bsd.Tor120414
import bsd.PtCertZ

set_option maxRecDepth 100000

namespace TP120414
open DetChain LibRing LibRat LibInt QModel QCls SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN
  QModelZ TorGen Tor120414 AssembleN PtCertZ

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
  (⟨false, [false, false, false, false, true]⟩, ⟨false, [false, false, true, false, false]⟩),
  (⟨false, [false, false, false, true, false]⟩, ⟨false, [true, true, true, false, true]⟩),
  (⟨false, [false, false, false, true, true]⟩, ⟨false, [true, true, false, false, true]⟩),
  (⟨false, [false, true, false, false, false]⟩, ⟨false, [true, false, true, false, false]⟩),
  (⟨false, [false, true, false, false, true]⟩, ⟨false, [true, false, false, false, false]⟩),
  (⟨false, [false, true, false, true, false]⟩, ⟨false, [false, true, false, false, true]⟩),
  (⟨false, [false, true, false, true, true]⟩, ⟨false, [false, true, true, false, true]⟩),
  (⟨false, [true, false, true, false, false]⟩, ⟨false, [true, true, true, false, true]⟩),
  (⟨false, [true, false, true, false, true]⟩, ⟨false, [true, true, false, false, true]⟩),
  (⟨false, [true, false, true, true, false]⟩, ⟨false, [false, false, false, false, false]⟩),
  (⟨false, [true, false, true, true, true]⟩, ⟨false, [false, false, true, false, false]⟩),
  (⟨false, [true, true, true, false, false]⟩, ⟨false, [false, true, false, false, true]⟩),
  (⟨false, [true, true, true, false, true]⟩, ⟨false, [false, true, true, false, true]⟩),
  (⟨false, [true, true, true, true, false]⟩, ⟨false, [true, false, true, false, false]⟩),
  (⟨false, [true, true, true, true, true]⟩, ⟨false, [true, false, false, false, false]⟩),
  (⟨true, [false, false, false, false, false]⟩, ⟨true, [true, true, true, true, true]⟩),
  (⟨true, [false, false, false, false, true]⟩, ⟨true, [true, true, false, true, true]⟩),
  (⟨true, [false, false, false, true, false]⟩, ⟨true, [false, false, false, true, false]⟩),
  (⟨true, [false, false, false, true, true]⟩, ⟨true, [false, false, true, true, false]⟩),
  (⟨true, [false, true, false, false, false]⟩, ⟨true, [false, true, false, true, true]⟩),
  (⟨true, [false, true, false, false, true]⟩, ⟨true, [false, true, true, true, true]⟩),
  (⟨true, [false, true, false, true, false]⟩, ⟨true, [true, false, true, true, false]⟩),
  (⟨true, [false, true, false, true, true]⟩, ⟨true, [true, false, false, true, false]⟩),
  (⟨true, [true, false, true, false, false]⟩, ⟨true, [false, false, false, true, false]⟩),
  (⟨true, [true, false, true, false, true]⟩, ⟨true, [false, false, true, true, false]⟩),
  (⟨true, [true, false, true, true, false]⟩, ⟨true, [true, true, true, true, true]⟩),
  (⟨true, [true, false, true, true, true]⟩, ⟨true, [true, true, false, true, true]⟩),
  (⟨true, [true, true, true, false, false]⟩, ⟨true, [true, false, true, true, false]⟩),
  (⟨true, [true, true, true, false, true]⟩, ⟨true, [true, false, false, true, false]⟩),
  (⟨true, [true, true, true, true, false]⟩, ⟨true, [false, true, false, true, true]⟩),
  (⟨true, [true, true, true, true, true]⟩, ⟨true, [false, true, true, true, true]⟩)]

def inV120414 (β β' : CL) : Bool := Vlist.any (fun p => beqCL p.1 β && beqCL p.2 β')

theorem vtor120414 : ∀ s t : Bool, inV120414 (tcA P120414 td120414 s t) (tcB P120414 td120414 s t) = true
  | false, false => rfl
  | true, false => rfl
  | false, true => rfl
  | true, true => rfl

def invChk (c c' : CL) : Bool :=
  allCL 5 (fun β => allCL 5 (fun β' => beqB (inV120414 (cxor β c) (cxor β' c')) (inV120414 β β')))

theorem inv_of_chk (c c' : CL) (h : invChk c c' = true) :
    ∀ β β' : CL, WF P120414 β → WF P120414 β' → inV120414 (cxor β c) (cxor β' c') = inV120414 β β' := fun β β' w w' =>
  beqB_eq _ _ (allCL_app P120414 _ (allCL_app P120414 _ h β w) β' w')

theorem ne_ofNat (k : Nat) : Int.ofNat (k + 1) ≠ 0 := fun h => Nat.noConfusion (Int.ofNat.inj h)

-- point 1: x = 146461
def tp1 : TP := ⟨PtCert.mkQ (146461) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (31907575) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨false, [false, false, false, false, true]⟩, ⟨false, [false, false, true, false, false]⟩⟩
theorem ok1 : TPok n120414 P120414 inV120414 tp1 :=
  ⟨onE_of_intZ 120414 _ _ rfl, nd_ofZ 120414 _ rfl rfl rfl,
   hc_of_intZ 120414 P120414 _ (PtCert.mkQ (49) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (61) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 2: x = 156282
def tp2 : TP := ⟨PtCert.mkQ (156282) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (39383064) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨false, [true, true, true, false, false]⟩, ⟨false, [false, true, false, false, true]⟩⟩
theorem ok2 : TPok n120414 P120414 inV120414 tp2 :=
  ⟨onE_of_intZ 120414 _ _ rfl, nd_ofZ 120414 _ rfl rfl rfl,
   hc_of_intZ 120414 P120414 _ (PtCert.mkQ (61) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (14) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 3: x = -92778
def tp3 : TP := ⟨PtCert.mkQ (-92778) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (23380056) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨true, [true, true, true, false, false]⟩, ⟨true, [true, false, true, true, false]⟩⟩
theorem ok3 : TPok n120414 P120414 inV120414 tp3 :=
  ⟨onE_of_intZ 120414 _ _ rfl, nd_ofZ 120414 _ rfl rfl rfl,
   hc_of_intZ 120414 P120414 _ (PtCert.mkQ (47) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (18) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 4: x = 212268
def tp4 : TP := ⟨PtCert.mkQ (212268) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (80538948) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨false, [false, true, false, false, false]⟩, ⟨false, [true, false, true, false, false]⟩⟩
theorem ok4 : TPok n120414 P120414 inV120414 tp4 :=
  ⟨onE_of_intZ 120414 _ _ rfl, nd_ofZ 120414 _ rfl rfl rfl,
   hc_of_intZ 120414 P120414 _ (PtCert.mkQ (266) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (81) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 5: x = 553378
def tp5 : TP := ⟨PtCert.mkQ (553378) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (401790592) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨false, [true, false, true, true, false]⟩, ⟨false, [false, false, false, false, false]⟩⟩
theorem ok5 : TPok n120414 P120414 inV120414 tp5 :=
  ⟨onE_of_intZ 120414 _ _ rfl, nd_ofZ 120414 _ rfl rfl rfl,
   hc_of_intZ 120414 P120414 _ (PtCert.mkQ (29) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (658) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

end TP120414

#print axioms TP120414.beqB_eq
#print axioms TP120414.vtor120414
#print axioms TP120414.inv_of_chk
#print axioms TP120414.ne_ofNat
#print axioms TP120414.ok1
#print axioms TP120414.ok2
#print axioms TP120414.ok3
#print axioms TP120414.ok4
#print axioms TP120414.ok5
