/-
  bsd/TP69870.lean — T39 (goal G289f-4h-5e2/5e3): the image V of E_69870 (32 classes: three Rank3Cert points and E[2])
  and five translation points away from E[2] whose first coordinates span all 32 sign/prime classes, with their
  certificates (points and square roots from tools/g289f4h_tp.py, a computation tool; everything is rechecked here by rfl).
    beqB, beqL, beqCL, inV69870    V-membership by Boolean comparison (no decidability instances)
    vtor69870                       the classes of E[2] lie in V
    tp1 … tp5, ok1 … ok5           the translation points and AssembleN.TPok for each
  Lean 4 core plus bsd/AssembleN, bsd/Tor69870, bsd/PtCertZ.
-/
import bsd.AssembleN
import bsd.Tor69870
import bsd.PtCertZ

set_option maxRecDepth 100000

namespace TP69870
open DetChain LibRing LibRat LibInt QModel QCls SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN
  QModelZ TorGen Tor69870 AssembleN PtCertZ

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
  (⟨false, [false, false, false, false, false]⟩, ⟨false, [false, false, false, false, false]⟩),
  (⟨false, [false, false, false, false, false]⟩, ⟨false, [false, false, false, true, true]⟩),
  (⟨false, [false, false, false, true, true]⟩, ⟨false, [false, false, false, false, false]⟩),
  (⟨false, [false, false, false, true, true]⟩, ⟨false, [false, false, false, true, true]⟩),
  (⟨false, [false, true, true, false, true]⟩, ⟨false, [true, false, false, false, false]⟩),
  (⟨false, [false, true, true, false, true]⟩, ⟨false, [true, false, false, true, true]⟩),
  (⟨false, [false, true, true, true, false]⟩, ⟨false, [true, false, false, false, false]⟩),
  (⟨false, [false, true, true, true, false]⟩, ⟨false, [true, false, false, true, true]⟩),
  (⟨false, [true, false, false, false, true]⟩, ⟨false, [false, false, false, false, false]⟩),
  (⟨false, [true, false, false, false, true]⟩, ⟨false, [false, false, false, true, true]⟩),
  (⟨false, [true, false, false, true, false]⟩, ⟨false, [false, false, false, false, false]⟩),
  (⟨false, [true, false, false, true, false]⟩, ⟨false, [false, false, false, true, true]⟩),
  (⟨false, [true, true, true, false, false]⟩, ⟨false, [true, false, false, false, false]⟩),
  (⟨false, [true, true, true, false, false]⟩, ⟨false, [true, false, false, true, true]⟩),
  (⟨false, [true, true, true, true, true]⟩, ⟨false, [true, false, false, false, false]⟩),
  (⟨false, [true, true, true, true, true]⟩, ⟨false, [true, false, false, true, true]⟩),
  (⟨true, [false, false, false, false, false]⟩, ⟨true, [true, true, true, false, false]⟩),
  (⟨true, [false, false, false, false, false]⟩, ⟨true, [true, true, true, true, true]⟩),
  (⟨true, [false, false, false, true, true]⟩, ⟨true, [true, true, true, false, false]⟩),
  (⟨true, [false, false, false, true, true]⟩, ⟨true, [true, true, true, true, true]⟩),
  (⟨true, [false, true, true, false, true]⟩, ⟨true, [false, true, true, false, false]⟩),
  (⟨true, [false, true, true, false, true]⟩, ⟨true, [false, true, true, true, true]⟩),
  (⟨true, [false, true, true, true, false]⟩, ⟨true, [false, true, true, false, false]⟩),
  (⟨true, [false, true, true, true, false]⟩, ⟨true, [false, true, true, true, true]⟩),
  (⟨true, [true, false, false, false, true]⟩, ⟨true, [true, true, true, false, false]⟩),
  (⟨true, [true, false, false, false, true]⟩, ⟨true, [true, true, true, true, true]⟩),
  (⟨true, [true, false, false, true, false]⟩, ⟨true, [true, true, true, false, false]⟩),
  (⟨true, [true, false, false, true, false]⟩, ⟨true, [true, true, true, true, true]⟩),
  (⟨true, [true, true, true, false, false]⟩, ⟨true, [false, true, true, false, false]⟩),
  (⟨true, [true, true, true, false, false]⟩, ⟨true, [false, true, true, true, true]⟩),
  (⟨true, [true, true, true, true, true]⟩, ⟨true, [false, true, true, false, false]⟩),
  (⟨true, [true, true, true, true, true]⟩, ⟨true, [false, true, true, true, true]⟩)]

def inV69870 (β β' : CL) : Bool := Vlist.any (fun p => beqCL p.1 β && beqCL p.2 β')

theorem vtor69870 : ∀ s t : Bool, inV69870 (tcA P69870 td69870 s t) (tcB P69870 td69870 s t) = true
  | false, false => rfl
  | true, false => rfl
  | false, true => rfl
  | true, true => rfl

def invChk (c c' : CL) : Bool :=
  allCL 5 (fun β => allCL 5 (fun β' => beqB (inV69870 (cxor β c) (cxor β' c')) (inV69870 β β')))

theorem inv_of_chk (c c' : CL) (h : invChk c c' = true) :
    ∀ β β' : CL, WF P69870 β → WF P69870 β' → inV69870 (cxor β c) (cxor β' c') = inV69870 β β' := fun β β' w w' =>
  beqB_eq _ _ (allCL_app P69870 _ (allCL_app P69870 _ h β w) β' w')

theorem ne_ofNat (k : Nat) : Int.ofNat (k + 1) ≠ 0 := fun h => Nat.noConfusion (Int.ofNat.inj h)

-- point 1: x = -14400
def tp1 : TP := ⟨PtCert.mkQ (-14400) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (8204400) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨true, [false, false, false, false, false]⟩, ⟨true, [true, true, true, false, false]⟩⟩
theorem ok1 : TPok n69870 P69870 inV69870 tp1 :=
  ⟨onE_of_intZ 69870 _ _ rfl, nd_ofZ 69870 _ rfl rfl rfl,
   hc_of_intZ 69870 P69870 _ (PtCert.mkQ (120) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (53) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 2: x = -68850
def tp2 : TP := ⟨PtCert.mkQ (-68850) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (3121200) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨true, [true, false, false, true, false]⟩, ⟨true, [true, true, true, false, false]⟩⟩
theorem ok2 : TPok n69870 P69870 inV69870 tp2 :=
  ⟨onE_of_intZ 69870 _ _ rfl, nd_ofZ 69870 _ rfl rfl rfl,
   hc_of_intZ 69870 P69870 _ (PtCert.mkQ (45) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (68) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 3: x = -41070
def tp3 : TP := ⟨PtCert.mkQ (-41070) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (11455200) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨true, [true, true, true, false, false]⟩, ⟨true, [false, true, true, false, false]⟩⟩
theorem ok3 : TPok n69870 P69870 inV69870 tp3 :=
  ⟨onE_of_intZ 69870 _ _ rfl, nd_ofZ 69870 _ rfl rfl rfl,
   hc_of_intZ 69870 P69870 _ (PtCert.mkQ (37) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (86) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 4: x = 144946
def tp4 : TP := ⟨PtCert.mkQ (144946) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (48348944) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨false, [true, false, false, false, true]⟩, ⟨false, [false, false, false, false, false]⟩⟩
theorem ok4 : TPok n69870 P69870 inV69870 tp4 :=
  ⟨onE_of_intZ 69870 _ _ rfl, nd_ofZ 69870 _ rfl rfl rfl,
   hc_of_intZ 69870 P69870 _ (PtCert.mkQ (23) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (274) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

end TP69870

#print axioms TP69870.beqB_eq
#print axioms TP69870.vtor69870
#print axioms TP69870.inv_of_chk
#print axioms TP69870.ne_ofNat
#print axioms TP69870.ok1
#print axioms TP69870.ok2
#print axioms TP69870.ok3
#print axioms TP69870.ok4
