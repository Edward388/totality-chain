/-
  bsd/TP176470.lean — T39 (goal G289f-4h-5e2/5e3): the image V of E_176470 (32 classes: three Rank3Cert points and E[2])
  and five translation points away from E[2] whose first coordinates span all 32 sign/prime classes, with their
  certificates (points and square roots from tools/g289f4h_tp.py, a computation tool; everything is rechecked here by rfl).
    beqB, beqL, beqCL, inV176470    V-membership by Boolean comparison (no decidability instances)
    vtor176470                       the classes of E[2] lie in V
    tp1 … tp5, ok1 … ok5           the translation points and AssembleN.TPok for each
  Lean 4 core plus bsd/AssembleN, bsd/Tor176470, bsd/PtCertZ.
-/
import bsd.AssembleN
import bsd.Tor176470
import bsd.PtCertZ

set_option maxRecDepth 100000

namespace TP176470
open DetChain LibRing LibRat LibInt QModel QCls SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN
  QModelZ TorGen Tor176470 AssembleN PtCertZ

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
  (⟨false, [false, true, false, false]⟩, ⟨false, [false, false, true, false]⟩),
  (⟨false, [false, true, false, false]⟩, ⟨false, [false, false, true, true]⟩),
  (⟨false, [false, true, false, true]⟩, ⟨false, [false, false, true, false]⟩),
  (⟨false, [false, true, false, true]⟩, ⟨false, [false, false, true, true]⟩),
  (⟨false, [true, false, true, false]⟩, ⟨false, [true, false, true, false]⟩),
  (⟨false, [true, false, true, false]⟩, ⟨false, [true, false, true, true]⟩),
  (⟨false, [true, false, true, true]⟩, ⟨false, [true, false, true, false]⟩),
  (⟨false, [true, false, true, true]⟩, ⟨false, [true, false, true, true]⟩),
  (⟨false, [true, true, true, false]⟩, ⟨false, [true, false, false, false]⟩),
  (⟨false, [true, true, true, false]⟩, ⟨false, [true, false, false, true]⟩),
  (⟨false, [true, true, true, true]⟩, ⟨false, [true, false, false, false]⟩),
  (⟨false, [true, true, true, true]⟩, ⟨false, [true, false, false, true]⟩),
  (⟨true, [false, false, false, false]⟩, ⟨true, [true, true, true, false]⟩),
  (⟨true, [false, false, false, false]⟩, ⟨true, [true, true, true, true]⟩),
  (⟨true, [false, false, false, true]⟩, ⟨true, [true, true, true, false]⟩),
  (⟨true, [false, false, false, true]⟩, ⟨true, [true, true, true, true]⟩),
  (⟨true, [false, true, false, false]⟩, ⟨true, [true, true, false, false]⟩),
  (⟨true, [false, true, false, false]⟩, ⟨true, [true, true, false, true]⟩),
  (⟨true, [false, true, false, true]⟩, ⟨true, [true, true, false, false]⟩),
  (⟨true, [false, true, false, true]⟩, ⟨true, [true, true, false, true]⟩),
  (⟨true, [true, false, true, false]⟩, ⟨true, [false, true, false, false]⟩),
  (⟨true, [true, false, true, false]⟩, ⟨true, [false, true, false, true]⟩),
  (⟨true, [true, false, true, true]⟩, ⟨true, [false, true, false, false]⟩),
  (⟨true, [true, false, true, true]⟩, ⟨true, [false, true, false, true]⟩),
  (⟨true, [true, true, true, false]⟩, ⟨true, [false, true, true, false]⟩),
  (⟨true, [true, true, true, false]⟩, ⟨true, [false, true, true, true]⟩),
  (⟨true, [true, true, true, true]⟩, ⟨true, [false, true, true, false]⟩),
  (⟨true, [true, true, true, true]⟩, ⟨true, [false, true, true, true]⟩)]

def inV176470 (β β' : CL) : Bool := Vlist.any (fun p => beqCL p.1 β && beqCL p.2 β')

theorem vtor176470 : ∀ s t : Bool, inV176470 (tcA P176470 td176470 s t) (tcB P176470 td176470 s t) = true
  | false, false => rfl
  | true, false => rfl
  | false, true => rfl
  | true, true => rfl

def invChk (c c' : CL) : Bool :=
  allCL 4 (fun β => allCL 4 (fun β' => beqB (inV176470 (cxor β c) (cxor β' c')) (inV176470 β β')))

theorem inv_of_chk (c c' : CL) (h : invChk c c' = true) :
    ∀ β β' : CL, WF P176470 β → WF P176470 β' → inV176470 (cxor β c) (cxor β' c') = inV176470 β β' := fun β β' w w' =>
  beqB_eq _ _ (allCL_app P176470 _ (allCL_app P176470 _ h β w) β' w')

theorem ne_ofNat (k : Nat) : Int.ofNat (k + 1) ≠ 0 := fun h => Nat.noConfusion (Int.ofNat.inj h)

-- point 1: x = -176400
def tp1 : TP := ⟨PtCert.mkQ (-176400) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (2087400) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨true, [false, false, false, false]⟩, ⟨true, [true, true, true, false]⟩⟩
theorem ok1 : TPok n176470 P176470 inV176470 tp1 :=
  ⟨onE_of_intZ 176470 _ _ rfl, nd_ofZ 176470 _ rfl rfl rfl,
   hc_of_intZ 176470 P176470 _ (PtCert.mkQ (420) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (71) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 2: x = -158420
def tp2 : TP := ⟨PtCert.mkQ (-158420) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (-30945300) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨true, [false, true, false, false]⟩, ⟨true, [true, true, false, false]⟩⟩
theorem ok2 : TPok n176470 P176470 inV176470 tp2 :=
  ⟨onE_of_intZ 176470 _ _ rfl, nd_ofZ 176470 _ rfl rfl rfl,
   hc_of_intZ 176470 P176470 _ (PtCert.mkQ (178) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (183) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 3: x = 889585270
def tp3 : TP := ⟨PtCert.mkQ (889585270) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (-26532695086800) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨false, [true, true, true, true]⟩, ⟨false, [true, false, false, true]⟩⟩
theorem ok3 : TPok n176470 P176470 inV176470 tp3 :=
  ⟨onE_of_intZ 176470 _ _ rfl, nd_ofZ 176470 _ rfl rfl rfl,
   hc_of_intZ 176470 P176470 _ (PtCert.mkQ (71) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (420) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 4: x = -13037150/81
def tp4 : TP := ⟨PtCert.mkQ (-13037150) 81 (Nat.succ_pos 80) (32) (-5150479) rfl, PtCert.mkQ (21162874600) 729 (Nat.succ_pos 728) (100) (-2903000631) rfl, ⟨true, [true, false, true, false]⟩, ⟨true, [false, true, false, false]⟩⟩
theorem ok4 : TPok n176470 P176470 inV176470 tp4 :=
  ⟨onE_of_intZ 176470 _ _ rfl, nd_ofZ 176470 _ rfl rfl rfl,
   hc_of_intZ 176470 P176470 _ (PtCert.mkQ (965) 9 (Nat.succ_pos 8) (-4) (429) rfl) (PtCert.mkQ (2338) 9 (Nat.succ_pos 8) (4) (-1039) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

end TP176470

#print axioms TP176470.beqB_eq
#print axioms TP176470.vtor176470
#print axioms TP176470.inv_of_chk
#print axioms TP176470.ne_ofNat
#print axioms TP176470.ok1
#print axioms TP176470.ok2
#print axioms TP176470.ok3
#print axioms TP176470.ok4
