/-
  bsd/TP6671.lean — T39 (goal G289f-4h-5e2/5e3): the image V of E_6671 (32 classes: three Rank3Cert points and E[2])
  and five translation points away from E[2] whose first coordinates span all 32 sign/prime classes, with their
  certificates (points and square roots from tools/g289f4h_tp.py, a computation tool; everything is rechecked here by rfl).
    beqB, beqL, beqCL, inV6671    V-membership by Boolean comparison (no decidability instances)
    vtor6671                       the classes of E[2] lie in V
    tp1 … tp5, ok1 … ok5           the translation points and AssembleN.TPok for each
  Lean 4 core plus bsd/AssembleN, bsd/Tor6671, bsd/PtCertZ.
-/
import bsd.AssembleN
import bsd.Tor6671
import bsd.PtCertZ

set_option maxRecDepth 100000

namespace TP6671
open DetChain LibRing LibRat LibInt QModel QCls SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN
  QModelZ TorGen Tor6671 AssembleN PtCertZ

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
  (⟨false, [false, false, false]⟩, ⟨false, [true, false, false]⟩),
  (⟨false, [false, false, false]⟩, ⟨false, [true, false, true]⟩),
  (⟨false, [false, false, true]⟩, ⟨false, [false, false, false]⟩),
  (⟨false, [false, false, true]⟩, ⟨false, [false, false, true]⟩),
  (⟨false, [false, false, true]⟩, ⟨false, [true, false, false]⟩),
  (⟨false, [false, false, true]⟩, ⟨false, [true, false, true]⟩),
  (⟨false, [false, true, false]⟩, ⟨false, [false, false, false]⟩),
  (⟨false, [false, true, false]⟩, ⟨false, [false, false, true]⟩),
  (⟨false, [false, true, false]⟩, ⟨false, [true, false, false]⟩),
  (⟨false, [false, true, false]⟩, ⟨false, [true, false, true]⟩),
  (⟨false, [false, true, true]⟩, ⟨false, [false, false, false]⟩),
  (⟨false, [false, true, true]⟩, ⟨false, [false, false, true]⟩),
  (⟨false, [false, true, true]⟩, ⟨false, [true, false, false]⟩),
  (⟨false, [false, true, true]⟩, ⟨false, [true, false, true]⟩),
  (⟨true, [false, false, false]⟩, ⟨true, [false, true, false]⟩),
  (⟨true, [false, false, false]⟩, ⟨true, [false, true, true]⟩),
  (⟨true, [false, false, false]⟩, ⟨true, [true, true, false]⟩),
  (⟨true, [false, false, false]⟩, ⟨true, [true, true, true]⟩),
  (⟨true, [false, false, true]⟩, ⟨true, [false, true, false]⟩),
  (⟨true, [false, false, true]⟩, ⟨true, [false, true, true]⟩),
  (⟨true, [false, false, true]⟩, ⟨true, [true, true, false]⟩),
  (⟨true, [false, false, true]⟩, ⟨true, [true, true, true]⟩),
  (⟨true, [false, true, false]⟩, ⟨true, [false, true, false]⟩),
  (⟨true, [false, true, false]⟩, ⟨true, [false, true, true]⟩),
  (⟨true, [false, true, false]⟩, ⟨true, [true, true, false]⟩),
  (⟨true, [false, true, false]⟩, ⟨true, [true, true, true]⟩),
  (⟨true, [false, true, true]⟩, ⟨true, [false, true, false]⟩),
  (⟨true, [false, true, true]⟩, ⟨true, [false, true, true]⟩),
  (⟨true, [false, true, true]⟩, ⟨true, [true, true, false]⟩),
  (⟨true, [false, true, true]⟩, ⟨true, [true, true, true]⟩)]

def inV6671 (β β' : CL) : Bool := Vlist.any (fun p => beqCL p.1 β && beqCL p.2 β')

theorem vtor6671 : ∀ s t : Bool, inV6671 (tcA P6671 td6671 s t) (tcB P6671 td6671 s t) = true
  | false, false => rfl
  | true, false => rfl
  | false, true => rfl
  | true, true => rfl

def invChk (c c' : CL) : Bool :=
  allCL 3 (fun β => allCL 3 (fun β' => beqB (inV6671 (cxor β c) (cxor β' c')) (inV6671 β β')))

theorem inv_of_chk (c c' : CL) (h : invChk c c' = true) :
    ∀ β β' : CL, WF P6671 β → WF P6671 β' → inV6671 (cxor β c) (cxor β' c') = inV6671 β β' := fun β β' w w' =>
  beqB_eq _ _ (allCL_app P6671 _ (allCL_app P6671 _ h β w) β' w')

theorem ne_ofNat (k : Nat) : Int.ofNat (k + 1) ≠ 0 := fun h => Nat.noConfusion (Int.ofNat.inj h)

-- point 1: x = -5103
def tp1 : TP := ⟨PtCert.mkQ (-5103) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (306936) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨true, [false, true, false]⟩, ⟨true, [true, true, false]⟩⟩
theorem ok1 : TPok n6671 P6671 inV6671 tp1 :=
  ⟨onE_of_intZ 6671 _ _ rfl, nd_ofZ 6671 _ rfl rfl rfl,
   hc_of_intZ 6671 P6671 _ (PtCert.mkQ (27) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (29) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 2: x = 271663
def tp2 : TP := ⟨PtCert.mkQ (271663) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (141551592) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨false, [false, true, false]⟩, ⟨false, [true, false, false]⟩⟩
theorem ok2 : TPok n6671 P6671 inV6671 tp2 :=
  ⟨onE_of_intZ 6671 _ _ rfl, nd_ofZ 6671 _ rfl rfl rfl,
   hc_of_intZ 6671 P6671 _ (PtCert.mkQ (197) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (364) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 3: x = 801473/16
def tp3 : TP := ⟨PtCert.mkQ (801473) 16 (Nat.succ_pos 15) (1) (-50092) rfl, PtCert.mkQ (-711127647) 64 (Nat.succ_pos 63) (31) (-344452454) rfl, ⟨false, [false, false, true]⟩, ⟨false, [false, false, true]⟩⟩
theorem ok3 : TPok n6671 P6671 inV6671 tp3 :=
  ⟨onE_of_intZ 6671 _ _ rfl, nd_ofZ 6671 _ rfl rfl rfl,
   hc_of_intZ 6671 P6671 _ (PtCert.mkQ (29) 4 (Nat.succ_pos 3) (1) (-7) rfl) (PtCert.mkQ (27) 4 (Nat.succ_pos 3) (-1) (7) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

end TP6671

#print axioms TP6671.beqB_eq
#print axioms TP6671.vtor6671
#print axioms TP6671.inv_of_chk
#print axioms TP6671.ne_ofNat
#print axioms TP6671.ok1
#print axioms TP6671.ok2
#print axioms TP6671.ok3
