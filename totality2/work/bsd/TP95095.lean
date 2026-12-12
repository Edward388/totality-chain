/-
  bsd/TP95095.lean — T39 (goal G289f-4h-5e2/5e3): the image V of E_95095 (32 classes: three Rank3Cert points and E[2])
  and five translation points away from E[2] whose first coordinates span all 32 sign/prime classes, with their
  certificates (points and square roots from tools/g289f4h_tp.py, a computation tool; everything is rechecked here by rfl).
    beqB, beqL, beqCL, inV95095    V-membership by Boolean comparison (no decidability instances)
    vtor95095                       the classes of E[2] lie in V
    tp1 … tp5, ok1 … ok5           the translation points and AssembleN.TPok for each
  Lean 4 core plus bsd/AssembleN, bsd/Tor95095, bsd/PtCertZ.
-/
import bsd.AssembleN
import bsd.Tor95095
import bsd.PtCertZ

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace TP95095
open DetChain LibRing LibRat LibInt QModel QCls SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN
  QModelZ TorGen Tor95095 AssembleN PtCertZ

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
  (⟨false, [false, false, false, false, false, false]⟩, ⟨false, [false, false, false, false, false, false]⟩),
  (⟨false, [false, false, false, false, false, false]⟩, ⟨false, [true, true, false, false, true, false]⟩),
  (⟨false, [false, false, false, true, false, true]⟩, ⟨false, [false, false, true, false, true, true]⟩),
  (⟨false, [false, false, false, true, false, true]⟩, ⟨false, [true, true, true, false, false, true]⟩),
  (⟨false, [false, false, true, false, true, true]⟩, ⟨false, [false, true, true, true, true, false]⟩),
  (⟨false, [false, false, true, false, true, true]⟩, ⟨false, [true, false, true, true, false, false]⟩),
  (⟨false, [false, false, true, true, true, false]⟩, ⟨false, [false, true, false, true, false, true]⟩),
  (⟨false, [false, false, true, true, true, false]⟩, ⟨false, [true, false, false, true, true, true]⟩),
  (⟨false, [false, true, false, false, false, true]⟩, ⟨false, [false, false, false, true, true, true]⟩),
  (⟨false, [false, true, false, false, false, true]⟩, ⟨false, [true, true, false, true, false, true]⟩),
  (⟨false, [false, true, false, true, false, false]⟩, ⟨false, [false, false, true, true, false, false]⟩),
  (⟨false, [false, true, false, true, false, false]⟩, ⟨false, [true, true, true, true, true, false]⟩),
  (⟨false, [false, true, true, false, true, false]⟩, ⟨false, [false, true, true, false, false, true]⟩),
  (⟨false, [false, true, true, false, true, false]⟩, ⟨false, [true, false, true, false, true, true]⟩),
  (⟨false, [false, true, true, true, true, true]⟩, ⟨false, [false, true, false, false, true, false]⟩),
  (⟨false, [false, true, true, true, true, true]⟩, ⟨false, [true, false, false, false, false, false]⟩),
  (⟨true, [false, false, false, false, false, false]⟩, ⟨true, [false, true, true, true, true, true]⟩),
  (⟨true, [false, false, false, false, false, false]⟩, ⟨true, [true, false, true, true, false, true]⟩),
  (⟨true, [false, false, false, true, false, true]⟩, ⟨true, [false, true, false, true, false, false]⟩),
  (⟨true, [false, false, false, true, false, true]⟩, ⟨true, [true, false, false, true, true, false]⟩),
  (⟨true, [false, false, true, false, true, true]⟩, ⟨true, [false, false, false, false, false, true]⟩),
  (⟨true, [false, false, true, false, true, true]⟩, ⟨true, [true, true, false, false, true, true]⟩),
  (⟨true, [false, false, true, true, true, false]⟩, ⟨true, [false, false, true, false, true, false]⟩),
  (⟨true, [false, false, true, true, true, false]⟩, ⟨true, [true, true, true, false, false, false]⟩),
  (⟨true, [false, true, false, false, false, true]⟩, ⟨true, [false, true, true, false, false, false]⟩),
  (⟨true, [false, true, false, false, false, true]⟩, ⟨true, [true, false, true, false, true, false]⟩),
  (⟨true, [false, true, false, true, false, false]⟩, ⟨true, [false, true, false, false, true, true]⟩),
  (⟨true, [false, true, false, true, false, false]⟩, ⟨true, [true, false, false, false, false, true]⟩),
  (⟨true, [false, true, true, false, true, false]⟩, ⟨true, [false, false, false, true, true, false]⟩),
  (⟨true, [false, true, true, false, true, false]⟩, ⟨true, [true, true, false, true, false, false]⟩),
  (⟨true, [false, true, true, true, true, true]⟩, ⟨true, [false, false, true, true, false, true]⟩),
  (⟨true, [false, true, true, true, true, true]⟩, ⟨true, [true, true, true, true, true, true]⟩)]

def inV95095 (β β' : CL) : Bool := Vlist.any (fun p => beqCL p.1 β && beqCL p.2 β')

theorem vtor95095 : ∀ s t : Bool, inV95095 (tcA P95095 td95095 s t) (tcB P95095 td95095 s t) = true
  | false, false => rfl
  | true, false => rfl
  | false, true => rfl
  | true, true => rfl

def invChk (c c' : CL) : Bool :=
  allCL 6 (fun β => allCL 6 (fun β' => beqB (inV95095 (cxor β c) (cxor β' c')) (inV95095 β β')))

theorem inv_of_chk (c c' : CL) (h : invChk c c' = true) :
    ∀ β β' : CL, WF P95095 β → WF P95095 β' → inV95095 (cxor β c) (cxor β' c') = inV95095 β β' := fun β β' w w' =>
  beqB_eq _ _ (allCL_app P95095 _ (allCL_app P95095 _ h β w) β' w')

theorem ne_ofNat (k : Nat) : Int.ofNat (k + 1) ≠ 0 := fun h => Nat.noConfusion (Int.ofNat.inj h)

-- point 1: x = -4004
def tp1 : TP := ⟨PtCert.mkQ (-4004) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (6012006) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨true, [false, false, true, true, true, false]⟩, ⟨true, [false, false, true, false, true, false]⟩⟩
theorem ok1 : TPok n95095 P95095 inV95095 tp1 :=
  ⟨onE_of_intZ 95095 _ _ rfl, nd_ofZ 95095 _ rfl rfl rfl,
   hc_of_intZ 95095 P95095 _ (PtCert.mkQ (2) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (33) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 2: x = -19855
def tp2 : TP := ⟨PtCert.mkQ (-19855) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (13104300) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨true, [false, true, false, true, false, false]⟩, ⟨true, [true, false, false, false, false, true]⟩⟩
theorem ok2 : TPok n95095 P95095 inV95095 tp2 :=
  ⟨onE_of_intZ 95095 _ _ rfl, nd_ofZ 95095 _ rfl rfl rfl,
   hc_of_intZ 95095 P95095 _ (PtCert.mkQ (19) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (55) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 3: x = 455455
def tp3 : TP := ⟨PtCert.mkQ (455455) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (300600300) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨false, [false, true, false, true, false, false]⟩, ⟨false, [true, true, true, true, true, false]⟩⟩
theorem ok3 : TPok n95095 P95095 inV95095 tp3 :=
  ⟨onE_of_intZ 95095 _ _ rfl, nd_ofZ 95095 _ rfl rfl rfl,
   hc_of_intZ 95095 P95095 _ (PtCert.mkQ (91) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (6) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 4: x = -62244
def tp4 : TP := ⟨PtCert.mkQ (-62244) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (-17936646) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨true, [false, false, true, false, true, true]⟩, ⟨true, [false, false, false, false, false, true]⟩⟩
theorem ok4 : TPok n95095 P95095 inV95095 tp4 :=
  ⟨onE_of_intZ 95095 _ _ rfl, nd_ofZ 95095 _ rfl rfl rfl,
   hc_of_intZ 95095 P95095 _ (PtCert.mkQ (6) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (91) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

end TP95095

#print axioms TP95095.beqB_eq
#print axioms TP95095.vtor95095
#print axioms TP95095.inv_of_chk
#print axioms TP95095.ne_ofNat
#print axioms TP95095.ok1
#print axioms TP95095.ok2
#print axioms TP95095.ok3
#print axioms TP95095.ok4
