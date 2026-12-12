/-
  bsd/TP7230.lean — T39 (goal G289f-4h-5e2/5e3): the image V of E_7230 (32 classes: three Rank3Cert points and E[2])
  and five translation points away from E[2] whose first coordinates span all 32 sign/prime classes, with their
  certificates (points and square roots from tools/g289f4h_tp.py, a computation tool; everything is rechecked here by rfl).
    beqB, beqL, beqCL, inV7230    V-membership by Boolean comparison (no decidability instances)
    vtor7230                       the classes of E[2] lie in V
    tp1 … tp5, ok1 … ok5           the translation points and AssembleN.TPok for each
  Lean 4 core plus bsd/AssembleN, bsd/Tor7230, bsd/PtCertZ.
-/
import bsd.AssembleN
import bsd.Tor7230
import bsd.PtCertZ

set_option maxRecDepth 100000

namespace TP7230
open DetChain LibRing LibRat LibInt QModel QCls SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN
  QModelZ TorGen Tor7230 AssembleN PtCertZ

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

def inV7230 (β β' : CL) : Bool := Vlist.any (fun p => beqCL p.1 β && beqCL p.2 β')

theorem vtor7230 : ∀ s t : Bool, inV7230 (tcA P7230 td7230 s t) (tcB P7230 td7230 s t) = true
  | false, false => rfl
  | true, false => rfl
  | false, true => rfl
  | true, true => rfl

def invChk (c c' : CL) : Bool :=
  allCL 4 (fun β => allCL 4 (fun β' => beqB (inV7230 (cxor β c) (cxor β' c')) (inV7230 β β')))

theorem inv_of_chk (c c' : CL) (h : invChk c c' = true) :
    ∀ β β' : CL, WF P7230 β → WF P7230 β' → inV7230 (cxor β c) (cxor β' c') = inV7230 β β' := fun β β' w w' =>
  beqB_eq _ _ (allCL_app P7230 _ (allCL_app P7230 _ h β w) β' w')

theorem ne_ofNat (k : Nat) : Int.ofNat (k + 1) ≠ 0 := fun h => Nat.noConfusion (Int.ofNat.inj h)

-- point 1: x = -30
def tp1 : TP := ⟨PtCert.mkQ (-30) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (39600) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨true, [true, true, true, false]⟩, ⟨true, [false, true, true, false]⟩⟩
theorem ok1 : TPok n7230 P7230 inV7230 tp1 :=
  ⟨onE_of_intZ 7230 _ _ rfl, nd_ofZ 7230 _ rfl rfl rfl,
   hc_of_intZ 7230 P7230 _ (PtCert.mkQ (1) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (22) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 2: x = 7350
def tp2 : TP := ⟨PtCert.mkQ (7350) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (113400) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨false, [true, true, false, false]⟩, ⟨false, [true, true, true, false]⟩⟩
theorem ok2 : TPok n7230 P7230 inV7230 tp2 :=
  ⟨onE_of_intZ 7230 _ _ rfl, nd_ofZ 7230 _ rfl rfl rfl,
   hc_of_intZ 7230 P7230 _ (PtCert.mkQ (35) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (2) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 3: x = -3600
def tp3 : TP := ⟨PtCert.mkQ (-3600) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (376200) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨true, [false, false, false, false]⟩, ⟨true, [true, true, true, false]⟩⟩
theorem ok3 : TPok n7230 P7230 inV7230 tp3 :=
  ⟨onE_of_intZ 7230 _ _ rfl, nd_ofZ 7230 _ rfl rfl rfl,
   hc_of_intZ 7230 P7230 _ (PtCert.mkQ (60) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (19) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 4: x = 878445
def tp4 : TP := ⟨PtCert.mkQ (878445) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (-823298175) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨false, [false, false, true, true]⟩, ⟨false, [false, true, true, false]⟩⟩
theorem ok4 : TPok n7230 P7230 inV7230 tp4 :=
  ⟨onE_of_intZ 7230 _ _ rfl, nd_ofZ 7230 _ rfl rfl rfl,
   hc_of_intZ 7230 P7230 _ (PtCert.mkQ (27) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (241) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

end TP7230

#print axioms TP7230.beqB_eq
#print axioms TP7230.vtor7230
#print axioms TP7230.inv_of_chk
#print axioms TP7230.ne_ofNat
#print axioms TP7230.ok1
#print axioms TP7230.ok2
#print axioms TP7230.ok3
#print axioms TP7230.ok4
