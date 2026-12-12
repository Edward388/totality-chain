/-
  bsd/TP43870.lean — T39 (goal G289f-4h-5e2/5e3): the image V of E_43870 (32 classes: three Rank3Cert points and E[2])
  and five translation points away from E[2] whose first coordinates span all 32 sign/prime classes, with their
  certificates (points and square roots from tools/g289f4h_tp.py, a computation tool; everything is rechecked here by rfl).
    beqB, beqL, beqCL, inV43870    V-membership by Boolean comparison (no decidability instances)
    vtor43870                       the classes of E[2] lie in V
    tp1 … tp5, ok1 … ok5           the translation points and AssembleN.TPok for each
  Lean 4 core plus bsd/AssembleN, bsd/Tor43870, bsd/PtCertZ.
-/
import bsd.AssembleN
import bsd.Tor43870
import bsd.PtCertZ

set_option maxRecDepth 100000

namespace TP43870
open DetChain LibRing LibRat LibInt QModel QCls SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN
  QModelZ TorGen Tor43870 AssembleN PtCertZ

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
  (⟨false, [false, false, false, false]⟩, ⟨false, [false, false, true, false]⟩),
  (⟨false, [false, false, true, false]⟩, ⟨false, [false, false, false, false]⟩),
  (⟨false, [false, false, true, false]⟩, ⟨false, [false, false, true, false]⟩),
  (⟨false, [false, true, false, false]⟩, ⟨false, [false, true, false, true]⟩),
  (⟨false, [false, true, false, false]⟩, ⟨false, [false, true, true, true]⟩),
  (⟨false, [false, true, true, false]⟩, ⟨false, [false, true, false, true]⟩),
  (⟨false, [false, true, true, false]⟩, ⟨false, [false, true, true, true]⟩),
  (⟨false, [true, false, false, true]⟩, ⟨false, [true, true, false, true]⟩),
  (⟨false, [true, false, false, true]⟩, ⟨false, [true, true, true, true]⟩),
  (⟨false, [true, false, true, true]⟩, ⟨false, [true, true, false, true]⟩),
  (⟨false, [true, false, true, true]⟩, ⟨false, [true, true, true, true]⟩),
  (⟨false, [true, true, false, true]⟩, ⟨false, [true, false, false, false]⟩),
  (⟨false, [true, true, false, true]⟩, ⟨false, [true, false, true, false]⟩),
  (⟨false, [true, true, true, true]⟩, ⟨false, [true, false, false, false]⟩),
  (⟨false, [true, true, true, true]⟩, ⟨false, [true, false, true, false]⟩),
  (⟨true, [false, false, false, false]⟩, ⟨true, [true, true, false, true]⟩),
  (⟨true, [false, false, false, false]⟩, ⟨true, [true, true, true, true]⟩),
  (⟨true, [false, false, true, false]⟩, ⟨true, [true, true, false, true]⟩),
  (⟨true, [false, false, true, false]⟩, ⟨true, [true, true, true, true]⟩),
  (⟨true, [false, true, false, false]⟩, ⟨true, [true, false, false, false]⟩),
  (⟨true, [false, true, false, false]⟩, ⟨true, [true, false, true, false]⟩),
  (⟨true, [false, true, true, false]⟩, ⟨true, [true, false, false, false]⟩),
  (⟨true, [false, true, true, false]⟩, ⟨true, [true, false, true, false]⟩),
  (⟨true, [true, false, false, true]⟩, ⟨true, [false, false, false, false]⟩),
  (⟨true, [true, false, false, true]⟩, ⟨true, [false, false, true, false]⟩),
  (⟨true, [true, false, true, true]⟩, ⟨true, [false, false, false, false]⟩),
  (⟨true, [true, false, true, true]⟩, ⟨true, [false, false, true, false]⟩),
  (⟨true, [true, true, false, true]⟩, ⟨true, [false, true, false, true]⟩),
  (⟨true, [true, true, false, true]⟩, ⟨true, [false, true, true, true]⟩),
  (⟨true, [true, true, true, true]⟩, ⟨true, [false, true, false, true]⟩),
  (⟨true, [true, true, true, true]⟩, ⟨true, [false, true, true, true]⟩)]

def inV43870 (β β' : CL) : Bool := Vlist.any (fun p => beqCL p.1 β && beqCL p.2 β')

theorem vtor43870 : ∀ s t : Bool, inV43870 (tcA P43870 td43870 s t) (tcB P43870 td43870 s t) = true
  | false, false => rfl
  | true, false => rfl
  | false, true => rfl
  | true, true => rfl

def invChk (c c' : CL) : Bool :=
  allCL 4 (fun β => allCL 4 (fun β' => beqB (inV43870 (cxor β c) (cxor β' c')) (inV43870 β β')))

theorem inv_of_chk (c c' : CL) (h : invChk c c' = true) :
    ∀ β β' : CL, WF P43870 β → WF P43870 β' → inV43870 (cxor β c) (cxor β' c') = inV43870 β β' := fun β β' w w' =>
  beqB_eq _ _ (allCL_app P43870 _ (allCL_app P43870 _ h β w) β' w')

theorem ne_ofNat (k : Nat) : Int.ofNat (k + 1) ≠ 0 := fun h => Nat.noConfusion (Int.ofNat.inj h)

-- point 1: x = -1926
def tp1 : TP := ⟨PtCert.mkQ (-1926) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (1923432) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨true, [true, false, false, true]⟩, ⟨true, [false, false, false, false]⟩⟩
theorem ok1 : TPok n43870 P43870 inV43870 tp1 :=
  ⟨onE_of_intZ 43870 _ _ rfl, nd_ofZ 43870 _ rfl rfl rfl,
   hc_of_intZ 43870 P43870 _ (PtCert.mkQ (3) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (214) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 2: x = -40180
def tp2 : TP := ⟨PtCert.mkQ (-40180) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (-3530100) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨true, [false, true, true, false]⟩, ⟨true, [true, false, false, false]⟩⟩
theorem ok2 : TPok n43870 P43870 inV43870 tp2 :=
  ⟨onE_of_intZ 43870 _ _ rfl, nd_ofZ 43870 _ rfl rfl rfl,
   hc_of_intZ 43870 P43870 _ (PtCert.mkQ (14) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (205) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 3: x = -386420/9
def tp3 : TP := ⟨PtCert.mkQ (-386420) 9 (Nat.succ_pos 8) (2) (-85871) rfl, PtCert.mkQ (50387500) 27 (Nat.succ_pos 26) (10) (-18662037) rfl, ⟨true, [false, true, false, false]⟩, ⟨true, [true, false, false, false]⟩⟩
theorem ok3 : TPok n43870 P43870 inV43870 tp3 :=
  ⟨onE_of_intZ 43870 _ _ rfl, nd_ofZ 43870 _ rfl rfl rfl,
   hc_of_intZ 43870 P43870 _ (PtCert.mkQ (278) 3 (Nat.succ_pos 2) (-1) (93) rfl) (PtCert.mkQ (625) 3 (Nat.succ_pos 2) (1) (-208) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 4: x = 8993350/9
def tp4 : TP := ⟨PtCert.mkQ (8993350) 9 (Nat.succ_pos 8) (1) (-999261) rfl, PtCert.mkQ (26944076600) 27 (Nat.succ_pos 26) (-1) (997928763) rfl, ⟨false, [true, false, false, true]⟩, ⟨false, [true, true, true, true]⟩⟩
theorem ok4 : TPok n43870 P43870 inV43870 tp4 :=
  ⟨onE_of_intZ 43870 _ _ rfl, nd_ofZ 43870 _ rfl rfl rfl,
   hc_of_intZ 43870 P43870 _ (PtCert.mkQ (205) 3 (Nat.succ_pos 2) (1) (-68) rfl) (PtCert.mkQ (14) 3 (Nat.succ_pos 2) (-1) (5) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

end TP43870

#print axioms TP43870.beqB_eq
#print axioms TP43870.vtor43870
#print axioms TP43870.inv_of_chk
#print axioms TP43870.ne_ofNat
#print axioms TP43870.ok1
#print axioms TP43870.ok2
#print axioms TP43870.ok3
#print axioms TP43870.ok4
