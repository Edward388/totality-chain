/-
  bsd/TP159310.lean — T39 (goal G289f-4h-5e2/5e3): the image V of E_159310 (32 classes: three Rank3Cert points and E[2])
  and five translation points away from E[2] whose first coordinates span all 32 sign/prime classes, with their
  certificates (points and square roots from tools/g289f4h_tp.py, a computation tool; everything is rechecked here by rfl).
    beqB, beqL, beqCL, inV159310    V-membership by Boolean comparison (no decidability instances)
    vtor159310                       the classes of E[2] lie in V
    tp1 … tp5, ok1 … ok5           the translation points and AssembleN.TPok for each
  Lean 4 core plus bsd/AssembleN, bsd/Tor159310, bsd/PtCertZ.
-/
import bsd.AssembleN
import bsd.Tor159310
import bsd.PtCertZ

set_option maxRecDepth 100000

namespace TP159310
open DetChain LibRing LibRat LibInt QModel QCls SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN
  QModelZ TorGen Tor159310 AssembleN PtCertZ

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
  (⟨false, [false, false, false, true]⟩, ⟨false, [true, true, false, true]⟩),
  (⟨false, [false, false, false, true]⟩, ⟨false, [true, true, true, true]⟩),
  (⟨false, [false, false, true, false]⟩, ⟨false, [false, false, false, false]⟩),
  (⟨false, [false, false, true, false]⟩, ⟨false, [false, false, true, false]⟩),
  (⟨false, [false, false, true, true]⟩, ⟨false, [true, true, false, true]⟩),
  (⟨false, [false, false, true, true]⟩, ⟨false, [true, true, true, true]⟩),
  (⟨false, [true, true, false, false]⟩, ⟨false, [false, true, false, true]⟩),
  (⟨false, [true, true, false, false]⟩, ⟨false, [false, true, true, true]⟩),
  (⟨false, [true, true, false, true]⟩, ⟨false, [true, false, false, false]⟩),
  (⟨false, [true, true, false, true]⟩, ⟨false, [true, false, true, false]⟩),
  (⟨false, [true, true, true, false]⟩, ⟨false, [false, true, false, true]⟩),
  (⟨false, [true, true, true, false]⟩, ⟨false, [false, true, true, true]⟩),
  (⟨false, [true, true, true, true]⟩, ⟨false, [true, false, false, false]⟩),
  (⟨false, [true, true, true, true]⟩, ⟨false, [true, false, true, false]⟩),
  (⟨true, [false, false, false, false]⟩, ⟨true, [true, true, false, true]⟩),
  (⟨true, [false, false, false, false]⟩, ⟨true, [true, true, true, true]⟩),
  (⟨true, [false, false, false, true]⟩, ⟨true, [false, false, false, false]⟩),
  (⟨true, [false, false, false, true]⟩, ⟨true, [false, false, true, false]⟩),
  (⟨true, [false, false, true, false]⟩, ⟨true, [true, true, false, true]⟩),
  (⟨true, [false, false, true, false]⟩, ⟨true, [true, true, true, true]⟩),
  (⟨true, [false, false, true, true]⟩, ⟨true, [false, false, false, false]⟩),
  (⟨true, [false, false, true, true]⟩, ⟨true, [false, false, true, false]⟩),
  (⟨true, [true, true, false, false]⟩, ⟨true, [true, false, false, false]⟩),
  (⟨true, [true, true, false, false]⟩, ⟨true, [true, false, true, false]⟩),
  (⟨true, [true, true, false, true]⟩, ⟨true, [false, true, false, true]⟩),
  (⟨true, [true, true, false, true]⟩, ⟨true, [false, true, true, true]⟩),
  (⟨true, [true, true, true, false]⟩, ⟨true, [true, false, false, false]⟩),
  (⟨true, [true, true, true, false]⟩, ⟨true, [true, false, true, false]⟩),
  (⟨true, [true, true, true, true]⟩, ⟨true, [false, true, false, true]⟩),
  (⟨true, [true, true, true, true]⟩, ⟨true, [false, true, true, true]⟩)]

def inV159310 (β β' : CL) : Bool := Vlist.any (fun p => beqCL p.1 β && beqCL p.2 β')

theorem vtor159310 : ∀ s t : Bool, inV159310 (tcA P159310 td159310 s t) (tcB P159310 td159310 s t) = true
  | false, false => rfl
  | true, false => rfl
  | false, true => rfl
  | true, true => rfl

def invChk (c c' : CL) : Bool :=
  allCL 4 (fun β => allCL 4 (fun β' => beqB (inV159310 (cxor β c) (cxor β' c')) (inV159310 β β')))

theorem inv_of_chk (c c' : CL) (h : invChk c c' = true) :
    ∀ β β' : CL, WF P159310 β → WF P159310 β' → inV159310 (cxor β c) (cxor β' c') = inV159310 β β' := fun β β' w w' =>
  beqB_eq _ _ (allCL_app P159310 _ (allCL_app P159310 _ h β w) β' w')

theorem ne_ofNat (k : Nat) : Int.ofNat (k + 1) ≠ 0 := fun h => Nat.noConfusion (Int.ofNat.inj h)

-- point 1: x = -890
def tp1 : TP := ⟨PtCert.mkQ (-890) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (4752600) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨true, [true, true, true, false]⟩, ⟨true, [true, false, true, false]⟩⟩
theorem ok1 : TPok n159310 P159310 inV159310 tp1 :=
  ⟨onE_of_intZ 159310 _ _ rfl, nd_ofZ 159310 _ rfl rfl rfl,
   hc_of_intZ 159310 P159310 _ (PtCert.mkQ (1) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (30) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 2: x = 161100
def tp2 : TP := ⟨PtCert.mkQ (161100) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (-9612300) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨false, [false, false, false, true]⟩, ⟨false, [true, true, false, true]⟩⟩
theorem ok2 : TPok n159310 P159310 inV159310 tp2 :=
  ⟨onE_of_intZ 159310 _ _ rfl, nd_ofZ 159310 _ rfl rfl rfl,
   hc_of_intZ 159310 P159310 _ (PtCert.mkQ (30) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (1) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 3: x = 28516490
def tp3 : TP := ⟨PtCert.mkQ (28516490) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (152278056600) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨false, [true, true, true, false]⟩, ⟨false, [false, true, false, true]⟩⟩
theorem ok3 : TPok n159310 P159310 inV159310 tp3 :=
  ⟨onE_of_intZ 159310 _ _ rfl, nd_ofZ 159310 _ rfl rfl rfl,
   hc_of_intZ 159310 P159310 _ (PtCert.mkQ (179) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (178) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 4: x = 94603529/484
def tp4 : TP := ⟨PtCert.mkQ (94603529) 484 (Nat.succ_pos 483) (49) (-9577630) rfl, PtCert.mkQ (533136948933) 10648 (Nat.succ_pos 10647) (-1835) (91877000497) rfl, ⟨false, [false, false, true, false]⟩, ⟨false, [false, false, false, false]⟩⟩
theorem ok4 : TPok n159310 P159310 inV159310 tp4 :=
  ⟨onE_of_intZ 159310 _ _ rfl, nd_ofZ 159310 _ rfl rfl rfl,
   hc_of_intZ 159310 P159310 _ (PtCert.mkQ (1031) 22 (Nat.succ_pos 21) (7) (-328) rfl) (PtCert.mkQ (4183) 22 (Nat.succ_pos 21) (-7) (1331) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

end TP159310

#print axioms TP159310.beqB_eq
#print axioms TP159310.vtor159310
#print axioms TP159310.inv_of_chk
#print axioms TP159310.ne_ofNat
#print axioms TP159310.ok1
#print axioms TP159310.ok2
#print axioms TP159310.ok3
#print axioms TP159310.ok4
