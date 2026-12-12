/-
  bsd/TP12270.lean — T39 (goal G289f-4h-5e2/5e3): the image V of E_12270 (32 classes: three Rank3Cert points and E[2])
  and five translation points away from E[2] whose first coordinates span all 32 sign/prime classes, with their
  certificates (points and square roots from tools/g289f4h_tp.py, a computation tool; everything is rechecked here by rfl).
    beqB, beqL, beqCL, inV12270    V-membership by Boolean comparison (no decidability instances)
    vtor12270                       the classes of E[2] lie in V
    tp1 … tp5, ok1 … ok5           the translation points and AssembleN.TPok for each
  Lean 4 core plus bsd/AssembleN, bsd/Tor12270, bsd/PtCertZ.
-/
import bsd.AssembleN
import bsd.Tor12270
import bsd.PtCertZ

set_option maxRecDepth 100000

namespace TP12270
open DetChain LibRing LibRat LibInt QModel QCls SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN
  QModelZ TorGen Tor12270 AssembleN PtCertZ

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
  (⟨false, [false, false, true, false]⟩, ⟨false, [false, true, true, false]⟩),
  (⟨false, [false, false, true, false]⟩, ⟨false, [false, true, true, true]⟩),
  (⟨false, [false, false, true, true]⟩, ⟨false, [false, true, true, false]⟩),
  (⟨false, [false, false, true, true]⟩, ⟨false, [false, true, true, true]⟩),
  (⟨false, [true, true, false, false]⟩, ⟨false, [true, true, true, false]⟩),
  (⟨false, [true, true, false, false]⟩, ⟨false, [true, true, true, true]⟩),
  (⟨false, [true, true, false, true]⟩, ⟨false, [true, true, true, false]⟩),
  (⟨false, [true, true, false, true]⟩, ⟨false, [true, true, true, true]⟩),
  (⟨false, [true, true, true, false]⟩, ⟨false, [true, false, false, false]⟩),
  (⟨false, [true, true, true, false]⟩, ⟨false, [true, false, false, true]⟩),
  (⟨false, [true, true, true, true]⟩, ⟨false, [true, false, false, false]⟩),
  (⟨false, [true, true, true, true]⟩, ⟨false, [true, false, false, true]⟩),
  (⟨true, [false, false, false, false]⟩, ⟨true, [true, true, true, false]⟩),
  (⟨true, [false, false, false, false]⟩, ⟨true, [true, true, true, true]⟩),
  (⟨true, [false, false, false, true]⟩, ⟨true, [true, true, true, false]⟩),
  (⟨true, [false, false, false, true]⟩, ⟨true, [true, true, true, true]⟩),
  (⟨true, [false, false, true, false]⟩, ⟨true, [true, false, false, false]⟩),
  (⟨true, [false, false, true, false]⟩, ⟨true, [true, false, false, true]⟩),
  (⟨true, [false, false, true, true]⟩, ⟨true, [true, false, false, false]⟩),
  (⟨true, [false, false, true, true]⟩, ⟨true, [true, false, false, true]⟩),
  (⟨true, [true, true, false, false]⟩, ⟨true, [false, false, false, false]⟩),
  (⟨true, [true, true, false, false]⟩, ⟨true, [false, false, false, true]⟩),
  (⟨true, [true, true, false, true]⟩, ⟨true, [false, false, false, false]⟩),
  (⟨true, [true, true, false, true]⟩, ⟨true, [false, false, false, true]⟩),
  (⟨true, [true, true, true, false]⟩, ⟨true, [false, true, true, false]⟩),
  (⟨true, [true, true, true, false]⟩, ⟨true, [false, true, true, true]⟩),
  (⟨true, [true, true, true, true]⟩, ⟨true, [false, true, true, false]⟩),
  (⟨true, [true, true, true, true]⟩, ⟨true, [false, true, true, true]⟩)]

def inV12270 (β β' : CL) : Bool := Vlist.any (fun p => beqCL p.1 β && beqCL p.2 β')

theorem vtor12270 : ∀ s t : Bool, inV12270 (tcA P12270 td12270 s t) (tcB P12270 td12270 s t) = true
  | false, false => rfl
  | true, false => rfl
  | false, true => rfl
  | true, true => rfl

def invChk (c c' : CL) : Bool :=
  allCL 4 (fun β => allCL 4 (fun β' => beqB (inV12270 (cxor β c) (cxor β' c')) (inV12270 β β')))

theorem inv_of_chk (c c' : CL) (h : invChk c c' = true) :
    ∀ β β' : CL, WF P12270 β → WF P12270 β' → inV12270 (cxor β c) (cxor β' c') = inV12270 β β' := fun β β' w w' =>
  beqB_eq _ _ (allCL_app P12270 _ (allCL_app P12270 _ h β w) β' w')

theorem ne_ofNat (k : Nat) : Int.ofNat (k + 1) ≠ 0 := fun h => Nat.noConfusion (Int.ofNat.inj h)

-- point 1: x = -5070
def tp1 : TP := ⟨PtCert.mkQ (-5070) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (795600) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨true, [true, true, true, false]⟩, ⟨true, [false, true, true, false]⟩⟩
theorem ok1 : TPok n12270 P12270 inV12270 tp1 :=
  ⟨onE_of_intZ 12270 _ _ rfl, nd_ofZ 12270 _ rfl rfl rfl,
   hc_of_intZ 12270 P12270 _ (PtCert.mkQ (13) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (34) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 2: x = -3600
def tp2 : TP := ⟨PtCert.mkQ (-3600) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (703800) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨true, [false, false, false, false]⟩, ⟨true, [true, true, true, false]⟩⟩
theorem ok2 : TPok n12270 P12270 inV12270 tp2 :=
  ⟨onE_of_intZ 12270 _ _ rfl, nd_ofZ 12270 _ rfl rfl rfl,
   hc_of_intZ 12270 P12270 _ (PtCert.mkQ (60) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (23) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 3: x = 18150
def tp3 : TP := ⟨PtCert.mkQ (18150) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (1801800) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨false, [true, true, false, false]⟩, ⟨false, [true, true, true, false]⟩⟩
theorem ok3 : TPok n12270 P12270 inV12270 tp3 :=
  ⟨onE_of_intZ 12270 _ _ rfl, nd_ofZ 12270 _ rfl rfl rfl,
   hc_of_intZ 12270 P12270 _ (PtCert.mkQ (55) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (14) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 4: x = 118201/4
def tp4 : TP := ⟨PtCert.mkQ (118201) 4 (Nat.succ_pos 3) (1) (-29550) rfl, PtCert.mkQ (-36969101) 8 (Nat.succ_pos 7) (-3) (13863413) rfl, ⟨false, [false, false, false, true]⟩, ⟨false, [false, false, false, true]⟩⟩
theorem ok4 : TPok n12270 P12270 inV12270 tp4 :=
  ⟨onE_of_intZ 12270 _ _ rfl, nd_ofZ 12270 _ rfl rfl rfl,
   hc_of_intZ 12270 P12270 _ (PtCert.mkQ (17) 2 (Nat.succ_pos 1) (1) (-8) rfl) (PtCert.mkQ (13) 2 (Nat.succ_pos 1) (1) (-6) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

end TP12270

#print axioms TP12270.beqB_eq
#print axioms TP12270.vtor12270
#print axioms TP12270.inv_of_chk
#print axioms TP12270.ne_ofNat
#print axioms TP12270.ok1
#print axioms TP12270.ok2
#print axioms TP12270.ok3
#print axioms TP12270.ok4
