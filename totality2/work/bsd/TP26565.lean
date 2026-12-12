/-
  bsd/TP26565.lean — T39 (goal G289f-4h-5e2/5e3): the image V of E_26565 (32 classes: three Rank3Cert points and E[2])
  and five translation points away from E[2] whose first coordinates span all 32 sign/prime classes, with their
  certificates (points and square roots from tools/g289f4h_tp.py, a computation tool; everything is rechecked here by rfl).
    beqB, beqL, beqCL, inV26565    V-membership by Boolean comparison (no decidability instances)
    vtor26565                       the classes of E[2] lie in V
    tp1 … tp5, ok1 … ok5           the translation points and AssembleN.TPok for each
  Lean 4 core plus bsd/AssembleN, bsd/Tor26565, bsd/PtCertZ.
-/
import bsd.AssembleN
import bsd.Tor26565
import bsd.PtCertZ

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace TP26565
open DetChain LibRing LibRat LibInt QModel QCls SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN
  QModelZ TorGen Tor26565 AssembleN PtCertZ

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
  (⟨false, [false, false, false, false, true, false]⟩, ⟨false, [true, true, true, false, true, true]⟩),
  (⟨false, [false, false, false, true, false, true]⟩, ⟨false, [false, true, true, false, true, false]⟩),
  (⟨false, [false, false, false, true, true, true]⟩, ⟨false, [true, false, false, false, false, true]⟩),
  (⟨false, [false, false, true, false, false, true]⟩, ⟨false, [true, false, true, true, false, false]⟩),
  (⟨false, [false, false, true, false, true, true]⟩, ⟨false, [false, true, false, true, true, true]⟩),
  (⟨false, [false, false, true, true, false, false]⟩, ⟨false, [true, true, false, true, true, false]⟩),
  (⟨false, [false, false, true, true, true, false]⟩, ⟨false, [false, false, true, true, false, true]⟩),
  (⟨false, [false, true, false, false, false, true]⟩, ⟨false, [true, false, true, true, false, true]⟩),
  (⟨false, [false, true, false, false, true, true]⟩, ⟨false, [false, true, false, true, true, false]⟩),
  (⟨false, [false, true, false, true, false, false]⟩, ⟨false, [true, true, false, true, true, true]⟩),
  (⟨false, [false, true, false, true, true, false]⟩, ⟨false, [false, false, true, true, false, false]⟩),
  (⟨false, [false, true, true, false, false, false]⟩, ⟨false, [false, false, false, false, false, true]⟩),
  (⟨false, [false, true, true, false, true, false]⟩, ⟨false, [true, true, true, false, true, false]⟩),
  (⟨false, [false, true, true, true, false, true]⟩, ⟨false, [false, true, true, false, true, true]⟩),
  (⟨false, [false, true, true, true, true, true]⟩, ⟨false, [true, false, false, false, false, false]⟩),
  (⟨true, [false, false, false, false, false, false]⟩, ⟨true, [false, true, true, true, true, true]⟩),
  (⟨true, [false, false, false, false, true, false]⟩, ⟨true, [true, false, false, true, false, false]⟩),
  (⟨true, [false, false, false, true, false, true]⟩, ⟨true, [false, false, false, true, false, true]⟩),
  (⟨true, [false, false, false, true, true, true]⟩, ⟨true, [true, true, true, true, true, false]⟩),
  (⟨true, [false, false, true, false, false, true]⟩, ⟨true, [true, true, false, false, true, true]⟩),
  (⟨true, [false, false, true, false, true, true]⟩, ⟨true, [false, false, true, false, false, false]⟩),
  (⟨true, [false, false, true, true, false, false]⟩, ⟨true, [true, false, true, false, false, true]⟩),
  (⟨true, [false, false, true, true, true, false]⟩, ⟨true, [false, true, false, false, true, false]⟩),
  (⟨true, [false, true, false, false, false, true]⟩, ⟨true, [true, true, false, false, true, false]⟩),
  (⟨true, [false, true, false, false, true, true]⟩, ⟨true, [false, false, true, false, false, true]⟩),
  (⟨true, [false, true, false, true, false, false]⟩, ⟨true, [true, false, true, false, false, false]⟩),
  (⟨true, [false, true, false, true, true, false]⟩, ⟨true, [false, true, false, false, true, true]⟩),
  (⟨true, [false, true, true, false, false, false]⟩, ⟨true, [false, true, true, true, true, false]⟩),
  (⟨true, [false, true, true, false, true, false]⟩, ⟨true, [true, false, false, true, false, true]⟩),
  (⟨true, [false, true, true, true, false, true]⟩, ⟨true, [false, false, false, true, false, false]⟩),
  (⟨true, [false, true, true, true, true, true]⟩, ⟨true, [true, true, true, true, true, true]⟩)]

def inV26565 (β β' : CL) : Bool := Vlist.any (fun p => beqCL p.1 β && beqCL p.2 β')

theorem vtor26565 : ∀ s t : Bool, inV26565 (tcA P26565 td26565 s t) (tcB P26565 td26565 s t) = true
  | false, false => rfl
  | true, false => rfl
  | false, true => rfl
  | true, true => rfl

def invChk (c c' : CL) : Bool :=
  allCL 6 (fun β => allCL 6 (fun β' => beqB (inV26565 (cxor β c) (cxor β' c')) (inV26565 β β')))

theorem inv_of_chk (c c' : CL) (h : invChk c c' = true) :
    ∀ β β' : CL, WF P26565 β → WF P26565 β' → inV26565 (cxor β c) (cxor β' c') = inV26565 β β' := fun β β' w w' =>
  beqB_eq _ _ (allCL_app P26565 _ (allCL_app P26565 _ h β w) β' w')

theorem ne_ofNat (k : Nat) : Int.ofNat (k + 1) ≠ 0 := fun h => Nat.noConfusion (Int.ofNat.inj h)

-- point 1: x = -644
def tp1 : TP := ⟨PtCert.mkQ (-644) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (673946) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨true, [false, false, false, true, false, true]⟩, ⟨true, [false, false, false, true, false, true]⟩⟩
theorem ok1 : TPok n26565 P26565 inV26565 tp1 :=
  ⟨onE_of_intZ 26565 _ _ rfl, nd_ofZ 26565 _ rfl rfl rfl,
   hc_of_intZ 26565 P26565 _ (PtCert.mkQ (2) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (13) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 2: x = -539
def tp2 : TP := ⟨PtCert.mkQ (-539) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (616616) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨true, [false, false, false, false, true, false]⟩, ⟨true, [true, false, false, true, false, false]⟩⟩
theorem ok2 : TPok n26565 P26565 inV26565 tp2 :=
  ⟨onE_of_intZ 26565 _ _ rfl, nd_ofZ 26565 _ rfl rfl rfl,
   hc_of_intZ 26565 P26565 _ (PtCert.mkQ (7) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (44) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 3: x = 38115
def tp3 : TP := ⟨PtCert.mkQ (38115) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (5336100) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨false, [false, false, true, true, false, false]⟩, ⟨false, [true, true, false, true, true, false]⟩⟩
theorem ok3 : TPok n26565 P26565 inV26565 tp3 :=
  ⟨onE_of_intZ 26565 _ _ rfl, nd_ofZ 26565 _ rfl rfl rfl,
   hc_of_intZ 26565 P26565 _ (PtCert.mkQ (33) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (5) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 4: x = -18515
def tp4 : TP := ⟨PtCert.mkQ (-18515) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (2592100) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨true, [false, false, true, true, false, false]⟩, ⟨true, [true, false, true, false, false, true]⟩⟩
theorem ok4 : TPok n26565 P26565 inV26565 tp4 :=
  ⟨onE_of_intZ 26565 _ _ rfl, nd_ofZ 26565 _ rfl rfl rfl,
   hc_of_intZ 26565 P26565 _ (PtCert.mkQ (23) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (14) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 5: x = 27885
def tp5 : TP := ⟨PtCert.mkQ (27885) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (-1415700) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨false, [false, true, true, false, true, false]⟩, ⟨false, [true, true, true, false, true, false]⟩⟩
theorem ok5 : TPok n26565 P26565 inV26565 tp5 :=
  ⟨onE_of_intZ 26565 _ _ rfl, nd_ofZ 26565 _ rfl rfl rfl,
   hc_of_intZ 26565 P26565 _ (PtCert.mkQ (13) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (2) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

end TP26565

#print axioms TP26565.beqB_eq
#print axioms TP26565.vtor26565
#print axioms TP26565.inv_of_chk
#print axioms TP26565.ne_ofNat
#print axioms TP26565.ok1
#print axioms TP26565.ok2
#print axioms TP26565.ok3
#print axioms TP26565.ok4
#print axioms TP26565.ok5
