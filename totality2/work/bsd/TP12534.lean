/-
  bsd/TP12534.lean — T39 (goal G289f-4h-5e2/5e3): the image V of E_12534 (32 classes: three Rank3Cert points and E[2])
  and five translation points away from E[2] whose first coordinates span all 32 sign/prime classes, with their
  certificates (points and square roots from tools/g289f4h_tp.py, a computation tool; everything is rechecked here by rfl).
    beqB, beqL, beqCL, inV12534    V-membership by Boolean comparison (no decidability instances)
    vtor12534                       the classes of E[2] lie in V
    tp1 … tp5, ok1 … ok5           the translation points and AssembleN.TPok for each
  Lean 4 core plus bsd/AssembleN, bsd/Tor12534, bsd/PtCertZ.
-/
import bsd.AssembleN
import bsd.Tor12534
import bsd.PtCertZ

set_option maxRecDepth 100000

namespace TP12534
open DetChain LibRing LibRat LibInt QModel QCls SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN
  QModelZ TorGen Tor12534 AssembleN PtCertZ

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
  (⟨false, [false, false, true]⟩, ⟨false, [false, false, false]⟩),
  (⟨false, [false, false, true]⟩, ⟨false, [false, false, true]⟩),
  (⟨false, [false, true, false]⟩, ⟨false, [true, true, false]⟩),
  (⟨false, [false, true, false]⟩, ⟨false, [true, true, true]⟩),
  (⟨false, [false, true, true]⟩, ⟨false, [true, true, false]⟩),
  (⟨false, [false, true, true]⟩, ⟨false, [true, true, true]⟩),
  (⟨false, [true, false, false]⟩, ⟨false, [false, true, false]⟩),
  (⟨false, [true, false, false]⟩, ⟨false, [false, true, true]⟩),
  (⟨false, [true, false, true]⟩, ⟨false, [false, true, false]⟩),
  (⟨false, [true, false, true]⟩, ⟨false, [false, true, true]⟩),
  (⟨false, [true, true, false]⟩, ⟨false, [true, false, false]⟩),
  (⟨false, [true, true, false]⟩, ⟨false, [true, false, true]⟩),
  (⟨false, [true, true, true]⟩, ⟨false, [true, false, false]⟩),
  (⟨false, [true, true, true]⟩, ⟨false, [true, false, true]⟩),
  (⟨true, [false, false, false]⟩, ⟨true, [true, true, false]⟩),
  (⟨true, [false, false, false]⟩, ⟨true, [true, true, true]⟩),
  (⟨true, [false, false, true]⟩, ⟨true, [true, true, false]⟩),
  (⟨true, [false, false, true]⟩, ⟨true, [true, true, true]⟩),
  (⟨true, [false, true, false]⟩, ⟨true, [false, false, false]⟩),
  (⟨true, [false, true, false]⟩, ⟨true, [false, false, true]⟩),
  (⟨true, [false, true, true]⟩, ⟨true, [false, false, false]⟩),
  (⟨true, [false, true, true]⟩, ⟨true, [false, false, true]⟩),
  (⟨true, [true, false, false]⟩, ⟨true, [true, false, false]⟩),
  (⟨true, [true, false, false]⟩, ⟨true, [true, false, true]⟩),
  (⟨true, [true, false, true]⟩, ⟨true, [true, false, false]⟩),
  (⟨true, [true, false, true]⟩, ⟨true, [true, false, true]⟩),
  (⟨true, [true, true, false]⟩, ⟨true, [false, true, false]⟩),
  (⟨true, [true, true, false]⟩, ⟨true, [false, true, true]⟩),
  (⟨true, [true, true, true]⟩, ⟨true, [false, true, false]⟩),
  (⟨true, [true, true, true]⟩, ⟨true, [false, true, true]⟩)]

def inV12534 (β β' : CL) : Bool := Vlist.any (fun p => beqCL p.1 β && beqCL p.2 β')

theorem vtor12534 : ∀ s t : Bool, inV12534 (tcA P12534 td12534 s t) (tcB P12534 td12534 s t) = true
  | false, false => rfl
  | true, false => rfl
  | false, true => rfl
  | true, true => rfl

def invChk (c c' : CL) : Bool :=
  allCL 3 (fun β => allCL 3 (fun β' => beqB (inV12534 (cxor β c) (cxor β' c')) (inV12534 β β')))

theorem inv_of_chk (c c' : CL) (h : invChk c c' = true) :
    ∀ β β' : CL, WF P12534 β → WF P12534 β' → inV12534 (cxor β c) (cxor β' c') = inV12534 β β' := fun β β' w w' =>
  beqB_eq _ _ (allCL_app P12534 _ (allCL_app P12534 _ h β w) β' w')

theorem ne_ofNat (k : Nat) : Int.ofNat (k + 1) ≠ 0 := fun h => Nat.noConfusion (Int.ofNat.inj h)

-- point 1: x = -2166
def tp1 : TP := ⟨PtCert.mkQ (-2166) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (574560) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨true, [true, true, false]⟩, ⟨true, [false, true, false]⟩⟩
theorem ok1 : TPok n12534 P12534 inV12534 tp1 :=
  ⟨onE_of_intZ 12534 _ _ rfl, nd_ofZ 12534 _ rfl rfl rfl,
   hc_of_intZ 12534 P12534 _ (PtCert.mkQ (19) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (70) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 2: x = -4107
def tp2 : TP := ⟨PtCert.mkQ (-4107) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (758907) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨true, [false, true, false]⟩, ⟨true, [false, false, false]⟩⟩
theorem ok2 : TPok n12534 P12534 inV12534 tp2 :=
  ⟨onE_of_intZ 12534 _ _ rfl, nd_ofZ 12534 _ rfl rfl rfl,
   hc_of_intZ 12534 P12534 _ (PtCert.mkQ (37) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (129) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 3: x = 41334
def tp3 : TP := ⟨PtCert.mkQ (41334) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (8007840) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨false, [true, true, false]⟩, ⟨false, [true, false, false]⟩⟩
theorem ok3 : TPok n12534 P12534 inV12534 tp3 :=
  ⟨onE_of_intZ 12534 _ _ rfl, nd_ofZ 12534 _ rfl rfl rfl,
   hc_of_intZ 12534 P12534 _ (PtCert.mkQ (83) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (120) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 4: x = 2559025/144
def tp4 : TP := ⟨PtCert.mkQ (2559025) 144 (Nat.succ_pos 143) (1) (-17771) rfl, PtCert.mkQ (-2902007465) 1728 (Nat.succ_pos 1727) (-487) (817869002) rfl, ⟨false, [false, false, true]⟩, ⟨false, [false, false, true]⟩⟩
theorem ok4 : TPok n12534 P12534 inV12534 tp4 :=
  ⟨onE_of_intZ 12534 _ _ rfl, nd_ofZ 12534 _ rfl rfl rfl,
   hc_of_intZ 12534 P12534 _ (PtCert.mkQ (35) 12 (Nat.succ_pos 11) (-1) (3) rfl) (PtCert.mkQ (19) 12 (Nat.succ_pos 11) (-5) (8) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

end TP12534

#print axioms TP12534.beqB_eq
#print axioms TP12534.vtor12534
#print axioms TP12534.inv_of_chk
#print axioms TP12534.ne_ofNat
#print axioms TP12534.ok1
#print axioms TP12534.ok2
#print axioms TP12534.ok3
#print axioms TP12534.ok4
