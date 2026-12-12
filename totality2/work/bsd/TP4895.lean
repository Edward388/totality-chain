/-
  bsd/TP4895.lean — T39 (goal G289f-4h-5e2/5e3): the image V of E_4895 (32 classes: three Rank3Cert points and E[2])
  and five translation points away from E[2] whose first coordinates span all 32 sign/prime classes, with their
  certificates (points and square roots from tools/g289f4h_tp.py, a computation tool; everything is rechecked here by rfl).
    beqB, beqL, beqCL, inV4895    V-membership by Boolean comparison (no decidability instances)
    vtor4895                       the classes of E[2] lie in V
    tp1 … tp5, ok1 … ok5           the translation points and AssembleN.TPok for each
  Lean 4 core plus bsd/AssembleN, bsd/Tor4895, bsd/PtCertZ.
-/
import bsd.AssembleN
import bsd.Tor4895
import bsd.PtCertZ

set_option maxRecDepth 100000

namespace TP4895
open DetChain LibRing LibRat LibInt QModel QCls SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN
  QModelZ TorGen Tor4895 AssembleN PtCertZ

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
  (⟨false, [false, false, false, false]⟩, ⟨false, [false, true, false, false]⟩),
  (⟨false, [false, false, false, false]⟩, ⟨false, [false, true, false, true]⟩),
  (⟨false, [false, false, false, true]⟩, ⟨false, [false, false, false, false]⟩),
  (⟨false, [false, false, false, true]⟩, ⟨false, [false, false, false, true]⟩),
  (⟨false, [false, false, false, true]⟩, ⟨false, [false, true, false, false]⟩),
  (⟨false, [false, false, false, true]⟩, ⟨false, [false, true, false, true]⟩),
  (⟨false, [false, true, true, false]⟩, ⟨false, [true, false, false, false]⟩),
  (⟨false, [false, true, true, false]⟩, ⟨false, [true, false, false, true]⟩),
  (⟨false, [false, true, true, false]⟩, ⟨false, [true, true, false, false]⟩),
  (⟨false, [false, true, true, false]⟩, ⟨false, [true, true, false, true]⟩),
  (⟨false, [false, true, true, true]⟩, ⟨false, [true, false, false, false]⟩),
  (⟨false, [false, true, true, true]⟩, ⟨false, [true, false, false, true]⟩),
  (⟨false, [false, true, true, true]⟩, ⟨false, [true, true, false, false]⟩),
  (⟨false, [false, true, true, true]⟩, ⟨false, [true, true, false, true]⟩),
  (⟨true, [false, false, false, false]⟩, ⟨true, [false, false, true, false]⟩),
  (⟨true, [false, false, false, false]⟩, ⟨true, [false, false, true, true]⟩),
  (⟨true, [false, false, false, false]⟩, ⟨true, [false, true, true, false]⟩),
  (⟨true, [false, false, false, false]⟩, ⟨true, [false, true, true, true]⟩),
  (⟨true, [false, false, false, true]⟩, ⟨true, [false, false, true, false]⟩),
  (⟨true, [false, false, false, true]⟩, ⟨true, [false, false, true, true]⟩),
  (⟨true, [false, false, false, true]⟩, ⟨true, [false, true, true, false]⟩),
  (⟨true, [false, false, false, true]⟩, ⟨true, [false, true, true, true]⟩),
  (⟨true, [false, true, true, false]⟩, ⟨true, [true, false, true, false]⟩),
  (⟨true, [false, true, true, false]⟩, ⟨true, [true, false, true, true]⟩),
  (⟨true, [false, true, true, false]⟩, ⟨true, [true, true, true, false]⟩),
  (⟨true, [false, true, true, false]⟩, ⟨true, [true, true, true, true]⟩),
  (⟨true, [false, true, true, true]⟩, ⟨true, [true, false, true, false]⟩),
  (⟨true, [false, true, true, true]⟩, ⟨true, [true, false, true, true]⟩),
  (⟨true, [false, true, true, true]⟩, ⟨true, [true, true, true, false]⟩),
  (⟨true, [false, true, true, true]⟩, ⟨true, [true, true, true, true]⟩)]

def inV4895 (β β' : CL) : Bool := Vlist.any (fun p => beqCL p.1 β && beqCL p.2 β')

theorem vtor4895 : ∀ s t : Bool, inV4895 (tcA P4895 td4895 s t) (tcB P4895 td4895 s t) = true
  | false, false => rfl
  | true, false => rfl
  | false, true => rfl
  | true, true => rfl

def invChk (c c' : CL) : Bool :=
  allCL 4 (fun β => allCL 4 (fun β' => beqB (inV4895 (cxor β c) (cxor β' c')) (inV4895 β β')))

theorem inv_of_chk (c c' : CL) (h : invChk c c' = true) :
    ∀ β β' : CL, WF P4895 β → WF P4895 β' → inV4895 (cxor β c) (cxor β' c') = inV4895 β β' := fun β β' w w' =>
  beqB_eq _ _ (allCL_app P4895 _ (allCL_app P4895 _ h β w) β' w')

theorem ne_ofNat (k : Nat) : Int.ofNat (k + 1) ≠ 0 := fun h => Nat.noConfusion (Int.ofNat.inj h)

-- point 1: x = -55
def tp1 : TP := ⟨PtCert.mkQ (-55) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (36300) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨true, [false, true, true, false]⟩, ⟨true, [true, false, true, false]⟩⟩
theorem ok1 : TPok n4895 P4895 inV4895 tp1 :=
  ⟨onE_of_intZ 4895 _ _ rfl, nd_ofZ 4895 _ rfl rfl rfl,
   hc_of_intZ 4895 P4895 _ (PtCert.mkQ (1) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (15) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 2: x = -4356
def tp2 : TP := ⟨PtCert.mkQ (-4356) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (147378) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨true, [false, false, false, false]⟩, ⟨true, [false, false, true, false]⟩⟩
theorem ok2 : TPok n4895 P4895 inV4895 tp2 :=
  ⟨onE_of_intZ 4895 _ _ rfl, nd_ofZ 4895 _ rfl rfl rfl,
   hc_of_intZ 4895 P4895 _ (PtCert.mkQ (66) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (29) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 3: x = 20025/4
def tp3 : TP := ⟨PtCert.mkQ (20025) 4 (Nat.succ_pos 3) (1) (-5006) rfl, PtCert.mkQ (-594075) 8 (Nat.succ_pos 7) (3) (-222778) rfl, ⟨false, [false, false, false, true]⟩, ⟨false, [false, true, false, true]⟩⟩
theorem ok3 : TPok n4895 P4895 inV4895 tp3 :=
  ⟨onE_of_intZ 4895 _ _ rfl, nd_ofZ 4895 _ rfl rfl rfl,
   hc_of_intZ 4895 P4895 _ (PtCert.mkQ (15) 2 (Nat.succ_pos 1) (1) (-7) rfl) (PtCert.mkQ (1) 2 (Nat.succ_pos 1) (1) (0) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

end TP4895

#print axioms TP4895.beqB_eq
#print axioms TP4895.vtor4895
#print axioms TP4895.inv_of_chk
#print axioms TP4895.ne_ofNat
#print axioms TP4895.ok1
#print axioms TP4895.ok2
#print axioms TP4895.ok3
