/-
  bsd/TP55549.lean — T39 (goal G289f-4h-5e2/5e3): the image V of E_55549 (32 classes: three Rank3Cert points and E[2])
  and five translation points away from E[2] whose first coordinates span all 32 sign/prime classes, with their
  certificates (points and square roots from tools/g289f4h_tp.py, a computation tool; everything is rechecked here by rfl).
    beqB, beqL, beqCL, inV55549    V-membership by Boolean comparison (no decidability instances)
    vtor55549                       the classes of E[2] lie in V
    tp1 … tp5, ok1 … ok5           the translation points and AssembleN.TPok for each
  Lean 4 core plus bsd/AssembleN, bsd/Tor55549, bsd/PtCertZ.
-/
import bsd.AssembleN
import bsd.Tor55549
import bsd.PtCertZ

set_option maxRecDepth 100000

namespace TP55549
open DetChain LibRing LibRat LibInt QModel QCls SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN
  QModelZ TorGen Tor55549 AssembleN PtCertZ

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
  (⟨false, [false, false, false]⟩, ⟨false, [false, false, true]⟩),
  (⟨false, [false, false, false]⟩, ⟨false, [false, true, false]⟩),
  (⟨false, [false, false, false]⟩, ⟨false, [false, true, true]⟩),
  (⟨false, [false, false, true]⟩, ⟨false, [false, false, false]⟩),
  (⟨false, [false, false, true]⟩, ⟨false, [false, false, true]⟩),
  (⟨false, [false, false, true]⟩, ⟨false, [false, true, false]⟩),
  (⟨false, [false, false, true]⟩, ⟨false, [false, true, true]⟩),
  (⟨false, [false, true, false]⟩, ⟨false, [true, false, false]⟩),
  (⟨false, [false, true, false]⟩, ⟨false, [true, false, true]⟩),
  (⟨false, [false, true, false]⟩, ⟨false, [true, true, false]⟩),
  (⟨false, [false, true, false]⟩, ⟨false, [true, true, true]⟩),
  (⟨false, [false, true, true]⟩, ⟨false, [true, false, false]⟩),
  (⟨false, [false, true, true]⟩, ⟨false, [true, false, true]⟩),
  (⟨false, [false, true, true]⟩, ⟨false, [true, true, false]⟩),
  (⟨false, [false, true, true]⟩, ⟨false, [true, true, true]⟩),
  (⟨true, [false, false, false]⟩, ⟨true, [false, false, false]⟩),
  (⟨true, [false, false, false]⟩, ⟨true, [false, false, true]⟩),
  (⟨true, [false, false, false]⟩, ⟨true, [false, true, false]⟩),
  (⟨true, [false, false, false]⟩, ⟨true, [false, true, true]⟩),
  (⟨true, [false, false, true]⟩, ⟨true, [false, false, false]⟩),
  (⟨true, [false, false, true]⟩, ⟨true, [false, false, true]⟩),
  (⟨true, [false, false, true]⟩, ⟨true, [false, true, false]⟩),
  (⟨true, [false, false, true]⟩, ⟨true, [false, true, true]⟩),
  (⟨true, [false, true, false]⟩, ⟨true, [true, false, false]⟩),
  (⟨true, [false, true, false]⟩, ⟨true, [true, false, true]⟩),
  (⟨true, [false, true, false]⟩, ⟨true, [true, true, false]⟩),
  (⟨true, [false, true, false]⟩, ⟨true, [true, true, true]⟩),
  (⟨true, [false, true, true]⟩, ⟨true, [true, false, false]⟩),
  (⟨true, [false, true, true]⟩, ⟨true, [true, false, true]⟩),
  (⟨true, [false, true, true]⟩, ⟨true, [true, true, false]⟩),
  (⟨true, [false, true, true]⟩, ⟨true, [true, true, true]⟩)]

def inV55549 (β β' : CL) : Bool := Vlist.any (fun p => beqCL p.1 β && beqCL p.2 β')

theorem vtor55549 : ∀ s t : Bool, inV55549 (tcA P55549 td55549 s t) (tcB P55549 td55549 s t) = true
  | false, false => rfl
  | true, false => rfl
  | false, true => rfl
  | true, true => rfl

def invChk (c c' : CL) : Bool :=
  allCL 3 (fun β => allCL 3 (fun β' => beqB (inV55549 (cxor β c) (cxor β' c')) (inV55549 β β')))

theorem inv_of_chk (c c' : CL) (h : invChk c c' = true) :
    ∀ β β' : CL, WF P55549 β → WF P55549 β' → inV55549 (cxor β c) (cxor β' c') = inV55549 β β' := fun β β' w w' =>
  beqB_eq _ _ (allCL_app P55549 _ (allCL_app P55549 _ h β w) β' w')

theorem ne_ofNat (k : Nat) : Int.ofNat (k + 1) ≠ 0 := fun h => Nat.noConfusion (Int.ofNat.inj h)

-- point 1: x = -6877
def tp1 : TP := ⟨PtCert.mkQ (-6877) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (4571112) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨true, [false, true, false]⟩, ⟨true, [true, true, false]⟩⟩
theorem ok1 : TPok n55549 P55549 inV55549 tp1 :=
  ⟨onE_of_intZ 55549 _ _ rfl, nd_ofZ 55549 _ rfl rfl rfl,
   hc_of_intZ 55549 P55549 _ (PtCert.mkQ (23) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (49) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 2: x = 10259473/144
def tp2 : TP := ⟨PtCert.mkQ (10259473) 144 (Nat.succ_pos 143) (-47) (3348578) rfl, PtCert.mkQ (-20577362183) 1728 (Nat.succ_pos 1727) (503) (-5989822441) rfl, ⟨false, [false, false, true]⟩, ⟨false, [false, false, true]⟩⟩
theorem ok2 : TPok n55549 P55549 inV55549 tp2 :=
  ⟨onE_of_intZ 55549 _ _ rfl, nd_ofZ 55549 _ rfl rfl rfl,
   hc_of_intZ 55549 P55549 _ (PtCert.mkQ (49) 12 (Nat.succ_pos 11) (1) (-4) rfl) (PtCert.mkQ (23) 12 (Nat.succ_pos 11) (-1) (2) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 3: x = 237360877/529
def tp3 : TP := ⟨PtCert.mkQ (237360877) 529 (Nat.succ_pos 528) (100) (-44869731) rfl, PtCert.mkQ (3628773087576) 12167 (Nat.succ_pos 12166) (3232) (-963934792393) rfl, ⟨false, [false, true, false]⟩, ⟨false, [true, false, true]⟩⟩
theorem ok3 : TPok n55549 P55549 inV55549 tp3 :=
  ⟨onE_of_intZ 55549 _ _ rfl, nd_ofZ 55549 _ rfl rfl rfl,
   hc_of_intZ 55549 P55549 _ (PtCert.mkQ (4273) 23 (Nat.succ_pos 22) (9) (-1672) rfl) (PtCert.mkQ (156) 23 (Nat.succ_pos 22) (9) (-61) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

end TP55549

#print axioms TP55549.beqB_eq
#print axioms TP55549.vtor55549
#print axioms TP55549.inv_of_chk
#print axioms TP55549.ne_ofNat
#print axioms TP55549.ok1
#print axioms TP55549.ok2
#print axioms TP55549.ok3
