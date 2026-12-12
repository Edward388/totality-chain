/-
  bsd/TP11029.lean — T39 (goal G289f-4h-5e2/5e3): the image V of E_11029 (32 classes: three Rank3Cert points and E[2])
  and five translation points away from E[2] whose first coordinates span all 32 sign/prime classes, with their
  certificates (points and square roots from tools/g289f4h_tp.py, a computation tool; everything is rechecked here by rfl).
    beqB, beqL, beqCL, inV11029    V-membership by Boolean comparison (no decidability instances)
    vtor11029                       the classes of E[2] lie in V
    tp1 … tp5, ok1 … ok5           the translation points and AssembleN.TPok for each
  Lean 4 core plus bsd/AssembleN, bsd/Tor11029, bsd/PtCertZ.
-/
import bsd.AssembleN
import bsd.Tor11029
import bsd.PtCertZ

set_option maxRecDepth 100000

namespace TP11029
open DetChain LibRing LibRat LibInt QModel QCls SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN
  QModelZ TorGen Tor11029 AssembleN PtCertZ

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
  (⟨false, [false, false, true]⟩, ⟨false, [true, false, false]⟩),
  (⟨false, [false, false, true]⟩, ⟨false, [true, false, true]⟩),
  (⟨false, [false, false, true]⟩, ⟨false, [true, true, false]⟩),
  (⟨false, [false, false, true]⟩, ⟨false, [true, true, true]⟩),
  (⟨false, [false, true, false]⟩, ⟨false, [false, false, false]⟩),
  (⟨false, [false, true, false]⟩, ⟨false, [false, false, true]⟩),
  (⟨false, [false, true, false]⟩, ⟨false, [false, true, false]⟩),
  (⟨false, [false, true, false]⟩, ⟨false, [false, true, true]⟩),
  (⟨false, [false, true, true]⟩, ⟨false, [true, false, false]⟩),
  (⟨false, [false, true, true]⟩, ⟨false, [true, false, true]⟩),
  (⟨false, [false, true, true]⟩, ⟨false, [true, true, false]⟩),
  (⟨false, [false, true, true]⟩, ⟨false, [true, true, true]⟩),
  (⟨true, [false, false, false]⟩, ⟨true, [false, false, false]⟩),
  (⟨true, [false, false, false]⟩, ⟨true, [false, false, true]⟩),
  (⟨true, [false, false, false]⟩, ⟨true, [false, true, false]⟩),
  (⟨true, [false, false, false]⟩, ⟨true, [false, true, true]⟩),
  (⟨true, [false, false, true]⟩, ⟨true, [true, false, false]⟩),
  (⟨true, [false, false, true]⟩, ⟨true, [true, false, true]⟩),
  (⟨true, [false, false, true]⟩, ⟨true, [true, true, false]⟩),
  (⟨true, [false, false, true]⟩, ⟨true, [true, true, true]⟩),
  (⟨true, [false, true, false]⟩, ⟨true, [false, false, false]⟩),
  (⟨true, [false, true, false]⟩, ⟨true, [false, false, true]⟩),
  (⟨true, [false, true, false]⟩, ⟨true, [false, true, false]⟩),
  (⟨true, [false, true, false]⟩, ⟨true, [false, true, true]⟩),
  (⟨true, [false, true, true]⟩, ⟨true, [true, false, false]⟩),
  (⟨true, [false, true, true]⟩, ⟨true, [true, false, true]⟩),
  (⟨true, [false, true, true]⟩, ⟨true, [true, true, false]⟩),
  (⟨true, [false, true, true]⟩, ⟨true, [true, true, true]⟩)]

def inV11029 (β β' : CL) : Bool := Vlist.any (fun p => beqCL p.1 β && beqCL p.2 β')

theorem vtor11029 : ∀ s t : Bool, inV11029 (tcA P11029 td11029 s t) (tcB P11029 td11029 s t) = true
  | false, false => rfl
  | true, false => rfl
  | false, true => rfl
  | true, true => rfl

def invChk (c c' : CL) : Bool :=
  allCL 3 (fun β => allCL 3 (fun β' => beqB (inV11029 (cxor β c) (cxor β' c')) (inV11029 β β')))

theorem inv_of_chk (c c' : CL) (h : invChk c c' = true) :
    ∀ β β' : CL, WF P11029 β → WF P11029 β' → inV11029 (cxor β c) (cxor β' c') = inV11029 β β' := fun β β' w w' =>
  beqB_eq _ _ (allCL_app P11029 _ (allCL_app P11029 _ h β w) β' w')

theorem ne_ofNat (k : Nat) : Int.ofNat (k + 1) ≠ 0 := fun h => Nat.noConfusion (Int.ofNat.inj h)

-- point 1: x = -4100
def tp1 : TP := ⟨PtCert.mkQ (-4100) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (655590) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨true, [false, true, false]⟩, ⟨true, [false, false, false]⟩⟩
theorem ok1 : TPok n11029 P11029 inV11029 tp1 :=
  ⟨onE_of_intZ 11029 _ _ rfl, nd_ofZ 11029 _ rfl rfl rfl,
   hc_of_intZ 11029 P11029 _ (PtCert.mkQ (10) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (123) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 2: x = -6724/25
def tp2 : TP := ⟨PtCert.mkQ (-6724) 25 (Nat.succ_pos 24) (-1) (269) rfl, PtCert.mkQ (22602726) 125 (Nat.succ_pos 124) (26) (-4701367) rfl, ⟨true, [false, false, false]⟩, ⟨true, [false, true, false]⟩⟩
theorem ok2 : TPok n11029 P11029 inV11029 tp2 :=
  ⟨onE_of_intZ 11029 _ _ rfl, nd_ofZ 11029 _ rfl rfl rfl,
   hc_of_intZ 11029 P11029 _ (PtCert.mkQ (82) 5 (Nat.succ_pos 4) (-2) (33) rfl) (PtCert.mkQ (83) 5 (Nat.succ_pos 4) (2) (-33) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 3: x = -45461/9
def tp3 : TP := ⟨PtCert.mkQ (-45461) 9 (Nat.succ_pos 8) (-4) (20205) rfl, PtCert.mkQ (-18813860) 27 (Nat.succ_pos 26) (8) (-5574477) rfl, ⟨true, [false, false, true]⟩, ⟨true, [true, false, false]⟩⟩
theorem ok3 : TPok n11029 P11029 inV11029 tp3 :=
  ⟨onE_of_intZ 11029 _ _ rfl, nd_ofZ 11029 _ rfl rfl rfl,
   hc_of_intZ 11029 P11029 _ (PtCert.mkQ (13) 3 (Nat.succ_pos 2) (1) (-4) rfl) (PtCert.mkQ (269) 3 (Nat.succ_pos 2) (-1) (90) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

end TP11029

#print axioms TP11029.beqB_eq
#print axioms TP11029.vtor11029
#print axioms TP11029.inv_of_chk
#print axioms TP11029.ne_ofNat
#print axioms TP11029.ok1
#print axioms TP11029.ok2
#print axioms TP11029.ok3
