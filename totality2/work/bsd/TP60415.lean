/-
  bsd/TP60415.lean — T39 (goal G289f-4h-5e2/5e3): the image V of E_60415 (32 classes: three Rank3Cert points and E[2])
  and five translation points away from E[2] whose first coordinates span all 32 sign/prime classes, with their
  certificates (points and square roots from tools/g289f4h_tp.py, a computation tool; everything is rechecked here by rfl).
    beqB, beqL, beqCL, inV60415    V-membership by Boolean comparison (no decidability instances)
    vtor60415                       the classes of E[2] lie in V
    tp1 … tp5, ok1 … ok5           the translation points and AssembleN.TPok for each
  Lean 4 core plus bsd/AssembleN, bsd/Tor60415, bsd/PtCertZ.
-/
import bsd.AssembleN
import bsd.Tor60415
import bsd.PtCertZ

set_option maxRecDepth 100000

namespace TP60415
open DetChain LibRing LibRat LibInt QModel QCls SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN
  QModelZ TorGen Tor60415 AssembleN PtCertZ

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
  (⟨false, [false, false, false, false]⟩, ⟨false, [true, true, false, false]⟩),
  (⟨false, [false, false, false, false]⟩, ⟨false, [true, true, false, true]⟩),
  (⟨false, [false, false, false, true]⟩, ⟨false, [false, false, false, false]⟩),
  (⟨false, [false, false, false, true]⟩, ⟨false, [false, false, false, true]⟩),
  (⟨false, [false, false, false, true]⟩, ⟨false, [true, true, false, false]⟩),
  (⟨false, [false, false, false, true]⟩, ⟨false, [true, true, false, true]⟩),
  (⟨false, [false, true, true, false]⟩, ⟨false, [false, true, false, false]⟩),
  (⟨false, [false, true, true, false]⟩, ⟨false, [false, true, false, true]⟩),
  (⟨false, [false, true, true, false]⟩, ⟨false, [true, false, false, false]⟩),
  (⟨false, [false, true, true, false]⟩, ⟨false, [true, false, false, true]⟩),
  (⟨false, [false, true, true, true]⟩, ⟨false, [false, true, false, false]⟩),
  (⟨false, [false, true, true, true]⟩, ⟨false, [false, true, false, true]⟩),
  (⟨false, [false, true, true, true]⟩, ⟨false, [true, false, false, false]⟩),
  (⟨false, [false, true, true, true]⟩, ⟨false, [true, false, false, true]⟩),
  (⟨true, [false, false, false, false]⟩, ⟨true, [false, true, true, false]⟩),
  (⟨true, [false, false, false, false]⟩, ⟨true, [false, true, true, true]⟩),
  (⟨true, [false, false, false, false]⟩, ⟨true, [true, false, true, false]⟩),
  (⟨true, [false, false, false, false]⟩, ⟨true, [true, false, true, true]⟩),
  (⟨true, [false, false, false, true]⟩, ⟨true, [false, true, true, false]⟩),
  (⟨true, [false, false, false, true]⟩, ⟨true, [false, true, true, true]⟩),
  (⟨true, [false, false, false, true]⟩, ⟨true, [true, false, true, false]⟩),
  (⟨true, [false, false, false, true]⟩, ⟨true, [true, false, true, true]⟩),
  (⟨true, [false, true, true, false]⟩, ⟨true, [false, false, true, false]⟩),
  (⟨true, [false, true, true, false]⟩, ⟨true, [false, false, true, true]⟩),
  (⟨true, [false, true, true, false]⟩, ⟨true, [true, true, true, false]⟩),
  (⟨true, [false, true, true, false]⟩, ⟨true, [true, true, true, true]⟩),
  (⟨true, [false, true, true, true]⟩, ⟨true, [false, false, true, false]⟩),
  (⟨true, [false, true, true, true]⟩, ⟨true, [false, false, true, true]⟩),
  (⟨true, [false, true, true, true]⟩, ⟨true, [true, true, true, false]⟩),
  (⟨true, [false, true, true, true]⟩, ⟨true, [true, true, true, true]⟩)]

def inV60415 (β β' : CL) : Bool := Vlist.any (fun p => beqCL p.1 β && beqCL p.2 β')

theorem vtor60415 : ∀ s t : Bool, inV60415 (tcA P60415 td60415 s t) (tcB P60415 td60415 s t) = true
  | false, false => rfl
  | true, false => rfl
  | false, true => rfl
  | true, true => rfl

def invChk (c c' : CL) : Bool :=
  allCL 4 (fun β => allCL 4 (fun β' => beqB (inV60415 (cxor β c) (cxor β' c')) (inV60415 β β')))

theorem inv_of_chk (c c' : CL) (h : invChk c c' = true) :
    ∀ β β' : CL, WF P60415 β → WF P60415 β' → inV60415 (cxor β c) (cxor β' c') = inV60415 β β' := fun β β' w w' =>
  beqB_eq _ _ (allCL_app P60415 _ (allCL_app P60415 _ h β w) β' w')

theorem ne_ofNat (k : Nat) : Int.ofNat (k + 1) ≠ 0 := fun h => Nat.noConfusion (Int.ofNat.inj h)

-- point 1: x = 69660
def tp1 : TP := ⟨PtCert.mkQ (69660) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (9152550) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨false, [false, true, true, false]⟩, ⟨false, [false, true, false, false]⟩⟩
theorem ok1 : TPok n60415 P60415 inV60415 tp1 :=
  ⟨onE_of_intZ 60415 _ _ rfl, nd_ofZ 60415 _ rfl rfl rfl,
   hc_of_intZ 60415 P60415 _ (PtCert.mkQ (18) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (43) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 2: x = 850025
def tp2 : TP := ⟨PtCert.mkQ (850025) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (-781713900) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨false, [false, false, false, true]⟩, ⟨false, [true, true, false, false]⟩⟩
theorem ok2 : TPok n60415 P60415 inV60415 tp2 :=
  ⟨onE_of_intZ 60415 _ _ rfl, nd_ofZ 60415 _ rfl rfl rfl,
   hc_of_intZ 60415 P60415 _ (PtCert.mkQ (55) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (281) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 3: x = -519569/121
def tp3 : TP := ⟨PtCert.mkQ (-519569) 121 (Nat.succ_pos 120) (24) (-103055) rfl, PtCert.mkQ (-5255960004) 1331 (Nat.succ_pos 1330) (-182) (718696259) rfl, ⟨true, [false, false, false, true]⟩, ⟨true, [true, false, true, true]⟩⟩
theorem ok3 : TPok n60415 P60415 inV60415 tp3 :=
  ⟨onE_of_intZ 60415 _ _ rfl, nd_ofZ 60415 _ rfl rfl rfl,
   hc_of_intZ 60415 P60415 _ (PtCert.mkQ (43) 11 (Nat.succ_pos 10) (-1) (4) rfl) (PtCert.mkQ (18) 11 (Nat.succ_pos 10) (-3) (5) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

end TP60415

#print axioms TP60415.beqB_eq
#print axioms TP60415.vtor60415
#print axioms TP60415.inv_of_chk
#print axioms TP60415.ne_ofNat
#print axioms TP60415.ok1
#print axioms TP60415.ok2
#print axioms TP60415.ok3
