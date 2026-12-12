/-
  bsd/TP129935.lean — T39 (goal G289f-4h-5e2/5e3): the image V of E_129935 (32 classes: three Rank3Cert points and E[2])
  and five translation points away from E[2] whose first coordinates span all 32 sign/prime classes, with their
  certificates (points and square roots from tools/g289f4h_tp.py, a computation tool; everything is rechecked here by rfl).
    beqB, beqL, beqCL, inV129935    V-membership by Boolean comparison (no decidability instances)
    vtor129935                       the classes of E[2] lie in V
    tp1 … tp5, ok1 … ok5           the translation points and AssembleN.TPok for each
  Lean 4 core plus bsd/AssembleN, bsd/Tor129935, bsd/PtCertZ.
-/
import bsd.AssembleN
import bsd.Tor129935
import bsd.PtCertZ

set_option maxRecDepth 100000

namespace TP129935
open DetChain LibRing LibRat LibInt QModel QCls SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN
  QModelZ TorGen Tor129935 AssembleN PtCertZ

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
  (⟨false, [false, false, false, false]⟩, ⟨false, [false, true, true, false]⟩),
  (⟨false, [false, false, false, false]⟩, ⟨false, [true, false, true, false]⟩),
  (⟨false, [false, false, false, false]⟩, ⟨false, [true, true, false, false]⟩),
  (⟨false, [false, false, false, true]⟩, ⟨false, [false, false, false, false]⟩),
  (⟨false, [false, false, false, true]⟩, ⟨false, [false, true, true, false]⟩),
  (⟨false, [false, false, false, true]⟩, ⟨false, [true, false, true, false]⟩),
  (⟨false, [false, false, false, true]⟩, ⟨false, [true, true, false, false]⟩),
  (⟨false, [false, true, true, false]⟩, ⟨false, [false, false, true, false]⟩),
  (⟨false, [false, true, true, false]⟩, ⟨false, [false, true, false, false]⟩),
  (⟨false, [false, true, true, false]⟩, ⟨false, [true, false, false, false]⟩),
  (⟨false, [false, true, true, false]⟩, ⟨false, [true, true, true, false]⟩),
  (⟨false, [false, true, true, true]⟩, ⟨false, [false, false, true, false]⟩),
  (⟨false, [false, true, true, true]⟩, ⟨false, [false, true, false, false]⟩),
  (⟨false, [false, true, true, true]⟩, ⟨false, [true, false, false, false]⟩),
  (⟨false, [false, true, true, true]⟩, ⟨false, [true, true, true, false]⟩),
  (⟨true, [false, false, false, false]⟩, ⟨true, [false, false, false, true]⟩),
  (⟨true, [false, false, false, false]⟩, ⟨true, [false, true, true, true]⟩),
  (⟨true, [false, false, false, false]⟩, ⟨true, [true, false, true, true]⟩),
  (⟨true, [false, false, false, false]⟩, ⟨true, [true, true, false, true]⟩),
  (⟨true, [false, false, false, true]⟩, ⟨true, [false, false, false, true]⟩),
  (⟨true, [false, false, false, true]⟩, ⟨true, [false, true, true, true]⟩),
  (⟨true, [false, false, false, true]⟩, ⟨true, [true, false, true, true]⟩),
  (⟨true, [false, false, false, true]⟩, ⟨true, [true, true, false, true]⟩),
  (⟨true, [false, true, true, false]⟩, ⟨true, [false, false, true, true]⟩),
  (⟨true, [false, true, true, false]⟩, ⟨true, [false, true, false, true]⟩),
  (⟨true, [false, true, true, false]⟩, ⟨true, [true, false, false, true]⟩),
  (⟨true, [false, true, true, false]⟩, ⟨true, [true, true, true, true]⟩),
  (⟨true, [false, true, true, true]⟩, ⟨true, [false, false, true, true]⟩),
  (⟨true, [false, true, true, true]⟩, ⟨true, [false, true, false, true]⟩),
  (⟨true, [false, true, true, true]⟩, ⟨true, [true, false, false, true]⟩),
  (⟨true, [false, true, true, true]⟩, ⟨true, [true, true, true, true]⟩)]

def inV129935 (β β' : CL) : Bool := Vlist.any (fun p => beqCL p.1 β && beqCL p.2 β')

theorem vtor129935 : ∀ s t : Bool, inV129935 (tcA P129935 td129935 s t) (tcB P129935 td129935 s t) = true
  | false, false => rfl
  | true, false => rfl
  | false, true => rfl
  | true, true => rfl

def invChk (c c' : CL) : Bool :=
  allCL 4 (fun β => allCL 4 (fun β' => beqB (inV129935 (cxor β c) (cxor β' c')) (inV129935 β β')))

theorem inv_of_chk (c c' : CL) (h : invChk c c' = true) :
    ∀ β β' : CL, WF P129935 β → WF P129935 β' → inV129935 (cxor β c) (cxor β' c') = inV129935 β β' := fun β β' w w' =>
  beqB_eq _ _ (allCL_app P129935 _ (allCL_app P129935 _ h β w) β' w')

theorem ne_ofNat (k : Nat) : Int.ofNat (k + 1) ≠ 0 := fun h => Nat.noConfusion (Int.ofNat.inj h)

-- point 1: x = 637065/4
def tp1 : TP := ⟨PtCert.mkQ (637065) 4 (Nat.succ_pos 3) (1) (-159266) rfl, PtCert.mkQ (294047325) 8 (Nat.succ_pos 7) (-3) (110267747) rfl, ⟨false, [false, true, true, false]⟩, ⟨false, [false, false, true, false]⟩⟩
theorem ok1 : TPok n129935 P129935 inV129935 tp1 :=
  ⟨onE_of_intZ 129935 _ _ rfl, nd_ofZ 129935 _ rfl rfl rfl,
   hc_of_intZ 129935 P129935 _ (PtCert.mkQ (99) 2 (Nat.succ_pos 1) (1) (-49) rfl) (PtCert.mkQ (95) 2 (Nat.succ_pos 1) (1) (-47) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 2: x = 462490639/361
def tp2 : TP := ⟨PtCert.mkQ (462490639) 361 (Nat.succ_pos 360) (121) (-155017638) rfl, PtCert.mkQ (-9894849724188) 6859 (Nat.succ_pos 6858) (2640) (-3808485678941) rfl, ⟨false, [false, false, false, true]⟩, ⟨false, [true, false, true, false]⟩⟩
theorem ok2 : TPok n129935 P129935 inV129935 tp2 :=
  ⟨onE_of_intZ 129935 _ _ rfl, nd_ofZ 129935 _ rfl rfl rfl,
   hc_of_intZ 129935 P129935 _ (PtCert.mkQ (481) 19 (Nat.succ_pos 18) (-3) (76) rfl) (PtCert.mkQ (3998) 19 (Nat.succ_pos 18) (-7) (1473) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 3: x = -18040975/1369
def tp3 : TP := ⟨PtCert.mkQ (-18040975) 1369 (Nat.succ_pos 1368) (271) (-3571296) rfl, PtCert.mkQ (-751647788100) 50653 (Nat.succ_pos 50652) (4833) (-71717642783) rfl, ⟨true, [false, false, false, true]⟩, ⟨true, [true, true, false, true]⟩⟩
theorem ok3 : TPok n129935 P129935 inV129935 tp3 :=
  ⟨onE_of_intZ 129935 _ _ rfl, nd_ofZ 129935 _ rfl rfl rfl,
   hc_of_intZ 129935 P129935 _ (PtCert.mkQ (95) 37 (Nat.succ_pos 36) (-7) (18) rfl) (PtCert.mkQ (99) 37 (Nat.succ_pos 36) (3) (-8) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

end TP129935

#print axioms TP129935.beqB_eq
#print axioms TP129935.vtor129935
#print axioms TP129935.inv_of_chk
#print axioms TP129935.ne_ofNat
#print axioms TP129935.ok1
#print axioms TP129935.ok2
#print axioms TP129935.ok3
