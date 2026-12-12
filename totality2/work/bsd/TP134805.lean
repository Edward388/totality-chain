/-
  bsd/TP134805.lean — T39 (goal G289f-4h-5e2/5e3): the image V of E_134805 (32 classes: three Rank3Cert points and E[2])
  and five translation points away from E[2] whose first coordinates span all 32 sign/prime classes, with their
  certificates (points and square roots from tools/g289f4h_tp.py, a computation tool; everything is rechecked here by rfl).
    beqB, beqL, beqCL, inV134805    V-membership by Boolean comparison (no decidability instances)
    vtor134805                       the classes of E[2] lie in V
    tp1 … tp5, ok1 … ok5           the translation points and AssembleN.TPok for each
  Lean 4 core plus bsd/AssembleN, bsd/Tor134805, bsd/PtCertZ.
-/
import bsd.AssembleN
import bsd.Tor134805
import bsd.PtCertZ

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace TP134805
open DetChain LibRing LibRat LibInt QModel QCls SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN
  QModelZ TorGen Tor134805 AssembleN PtCertZ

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
  (⟨false, [false, false, false, false, true, false]⟩, ⟨false, [true, false, false, true, true, true]⟩),
  (⟨false, [false, false, false, true, false, false]⟩, ⟨false, [true, true, false, false, false, false]⟩),
  (⟨false, [false, false, false, true, true, false]⟩, ⟨false, [false, true, false, true, true, true]⟩),
  (⟨false, [false, false, true, false, false, false]⟩, ⟨false, [true, true, false, false, false, true]⟩),
  (⟨false, [false, false, true, false, true, false]⟩, ⟨false, [false, true, false, true, true, false]⟩),
  (⟨false, [false, false, true, true, false, false]⟩, ⟨false, [false, false, false, false, false, true]⟩),
  (⟨false, [false, false, true, true, true, false]⟩, ⟨false, [true, false, false, true, true, false]⟩),
  (⟨false, [false, true, false, false, false, true]⟩, ⟨false, [false, false, false, true, true, false]⟩),
  (⟨false, [false, true, false, false, true, true]⟩, ⟨false, [true, false, false, false, false, true]⟩),
  (⟨false, [false, true, false, true, false, true]⟩, ⟨false, [true, true, false, true, true, false]⟩),
  (⟨false, [false, true, false, true, true, true]⟩, ⟨false, [false, true, false, false, false, true]⟩),
  (⟨false, [false, true, true, false, false, true]⟩, ⟨false, [true, true, false, true, true, true]⟩),
  (⟨false, [false, true, true, false, true, true]⟩, ⟨false, [false, true, false, false, false, false]⟩),
  (⟨false, [false, true, true, true, false, true]⟩, ⟨false, [false, false, false, true, true, true]⟩),
  (⟨false, [false, true, true, true, true, true]⟩, ⟨false, [true, false, false, false, false, false]⟩),
  (⟨true, [false, false, false, false, false, false]⟩, ⟨true, [false, true, true, true, true, true]⟩),
  (⟨true, [false, false, false, false, true, false]⟩, ⟨true, [true, true, true, false, false, false]⟩),
  (⟨true, [false, false, false, true, false, false]⟩, ⟨true, [true, false, true, true, true, true]⟩),
  (⟨true, [false, false, false, true, true, false]⟩, ⟨true, [false, false, true, false, false, false]⟩),
  (⟨true, [false, false, true, false, false, false]⟩, ⟨true, [true, false, true, true, true, false]⟩),
  (⟨true, [false, false, true, false, true, false]⟩, ⟨true, [false, false, true, false, false, true]⟩),
  (⟨true, [false, false, true, true, false, false]⟩, ⟨true, [false, true, true, true, true, false]⟩),
  (⟨true, [false, false, true, true, true, false]⟩, ⟨true, [true, true, true, false, false, true]⟩),
  (⟨true, [false, true, false, false, false, true]⟩, ⟨true, [false, true, true, false, false, true]⟩),
  (⟨true, [false, true, false, false, true, true]⟩, ⟨true, [true, true, true, true, true, false]⟩),
  (⟨true, [false, true, false, true, false, true]⟩, ⟨true, [true, false, true, false, false, true]⟩),
  (⟨true, [false, true, false, true, true, true]⟩, ⟨true, [false, false, true, true, true, false]⟩),
  (⟨true, [false, true, true, false, false, true]⟩, ⟨true, [true, false, true, false, false, false]⟩),
  (⟨true, [false, true, true, false, true, true]⟩, ⟨true, [false, false, true, true, true, true]⟩),
  (⟨true, [false, true, true, true, false, true]⟩, ⟨true, [false, true, true, false, false, false]⟩),
  (⟨true, [false, true, true, true, true, true]⟩, ⟨true, [true, true, true, true, true, true]⟩)]

def inV134805 (β β' : CL) : Bool := Vlist.any (fun p => beqCL p.1 β && beqCL p.2 β')

theorem vtor134805 : ∀ s t : Bool, inV134805 (tcA P134805 td134805 s t) (tcB P134805 td134805 s t) = true
  | false, false => rfl
  | true, false => rfl
  | false, true => rfl
  | true, true => rfl

def invChk (c c' : CL) : Bool :=
  allCL 6 (fun β => allCL 6 (fun β' => beqB (inV134805 (cxor β c) (cxor β' c')) (inV134805 β β')))

theorem inv_of_chk (c c' : CL) (h : invChk c c' = true) :
    ∀ β β' : CL, WF P134805 β → WF P134805 β' → inV134805 (cxor β c) (cxor β' c') = inV134805 β β' := fun β β' w w' =>
  beqB_eq _ _ (allCL_app P134805 _ (allCL_app P134805 _ h β w) β' w')

theorem ne_ofNat (k : Nat) : Int.ofNat (k + 1) ≠ 0 := fun h => Nat.noConfusion (Int.ofNat.inj h)

-- point 1: x = 135531
def tp1 : TP := ⟨PtCert.mkQ (135531) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (5157504) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨false, [false, false, false, true, false, false]⟩, ⟨false, [true, true, false, false, false, false]⟩⟩
theorem ok1 : TPok n134805 P134805 inV134805 tp1 :=
  ⟨onE_of_intZ 134805 _ _ rfl, nd_ofZ 134805 _ rfl rfl rfl,
   hc_of_intZ 134805 P134805 _ (PtCert.mkQ (111) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (11) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 2: x = -51600
def tp2 : TP := ⟨PtCert.mkQ (-51600) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (28289700) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨true, [false, true, false, false, false, true]⟩, ⟨true, [false, true, true, false, false, true]⟩⟩
theorem ok2 : TPok n134805 P134805 inV134805 tp2 :=
  ⟨onE_of_intZ 134805 _ _ rfl, nd_ofZ 134805 _ rfl rfl rfl,
   hc_of_intZ 134805 P134805 _ (PtCert.mkQ (20) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (17) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 3: x = -38475
def tp3 : TP := ⟨PtCert.mkQ (-38475) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (25342200) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨true, [false, false, false, false, true, false]⟩, ⟨true, [true, true, true, false, false, false]⟩⟩
theorem ok3 : TPok n134805 P134805 inV134805 tp3 :=
  ⟨onE_of_intZ 134805 _ _ rfl, nd_ofZ 134805 _ rfl rfl rfl,
   hc_of_intZ 134805 P134805 _ (PtCert.mkQ (45) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (76) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 4: x = -31605
def tp4 : TP := ⟨PtCert.mkQ (-31605) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (23297400) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨true, [false, true, true, false, false, true]⟩, ⟨true, [true, false, true, false, false, false]⟩⟩
theorem ok4 : TPok n134805 P134805 inV134805 tp4 :=
  ⟨onE_of_intZ 134805 _ _ rfl, nd_ofZ 134805 _ rfl rfl rfl,
   hc_of_intZ 134805 P134805 _ (PtCert.mkQ (7) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (129) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 5: x = 302005
def tp5 : TP := ⟨PtCert.mkQ (302005) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (-148515400) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨false, [false, false, true, true, true, false]⟩, ⟨false, [true, false, false, true, true, false]⟩⟩
theorem ok5 : TPok n134805 P134805 inV134805 tp5 :=
  ⟨onE_of_intZ 134805 _ _ rfl, nd_ofZ 134805 _ rfl rfl rfl,
   hc_of_intZ 134805 P134805 _ (PtCert.mkQ (17) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (20) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

end TP134805

#print axioms TP134805.beqB_eq
#print axioms TP134805.vtor134805
#print axioms TP134805.inv_of_chk
#print axioms TP134805.ne_ofNat
#print axioms TP134805.ok1
#print axioms TP134805.ok2
#print axioms TP134805.ok3
#print axioms TP134805.ok4
#print axioms TP134805.ok5
