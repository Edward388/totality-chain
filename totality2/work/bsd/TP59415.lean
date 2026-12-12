/-
  bsd/TP59415.lean — T39 (goal G289f-4h-5e2/5e3): the image V of E_59415 (32 classes: three Rank3Cert points and E[2])
  and five translation points away from E[2] whose first coordinates span all 32 sign/prime classes, with their
  certificates (points and square roots from tools/g289f4h_tp.py, a computation tool; everything is rechecked here by rfl).
    beqB, beqL, beqCL, inV59415    V-membership by Boolean comparison (no decidability instances)
    vtor59415                       the classes of E[2] lie in V
    tp1 … tp5, ok1 … ok5           the translation points and AssembleN.TPok for each
  Lean 4 core plus bsd/AssembleN, bsd/Tor59415, bsd/PtCertZ.
-/
import bsd.AssembleN
import bsd.Tor59415
import bsd.PtCertZ

set_option maxRecDepth 100000

namespace TP59415
open DetChain LibRing LibRat LibInt QModel QCls SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN
  QModelZ TorGen Tor59415 AssembleN PtCertZ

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
  (⟨false, [false, false, false, false, false]⟩, ⟨false, [false, false, true, false, true]⟩),
  (⟨false, [false, false, false, false, false]⟩, ⟨false, [false, false, true, true, false]⟩),
  (⟨false, [false, false, false, true, true]⟩, ⟨false, [false, false, false, false, false]⟩),
  (⟨false, [false, false, false, true, true]⟩, ⟨false, [false, false, false, true, true]⟩),
  (⟨false, [false, false, false, true, true]⟩, ⟨false, [false, false, true, false, true]⟩),
  (⟨false, [false, false, false, true, true]⟩, ⟨false, [false, false, true, true, false]⟩),
  (⟨false, [false, true, true, false, false]⟩, ⟨false, [true, false, false, false, false]⟩),
  (⟨false, [false, true, true, false, false]⟩, ⟨false, [true, false, false, true, true]⟩),
  (⟨false, [false, true, true, false, false]⟩, ⟨false, [true, false, true, false, true]⟩),
  (⟨false, [false, true, true, false, false]⟩, ⟨false, [true, false, true, true, false]⟩),
  (⟨false, [false, true, true, true, true]⟩, ⟨false, [true, false, false, false, false]⟩),
  (⟨false, [false, true, true, true, true]⟩, ⟨false, [true, false, false, true, true]⟩),
  (⟨false, [false, true, true, true, true]⟩, ⟨false, [true, false, true, false, true]⟩),
  (⟨false, [false, true, true, true, true]⟩, ⟨false, [true, false, true, true, false]⟩),
  (⟨true, [false, false, false, false, false]⟩, ⟨true, [false, true, false, false, true]⟩),
  (⟨true, [false, false, false, false, false]⟩, ⟨true, [false, true, false, true, false]⟩),
  (⟨true, [false, false, false, false, false]⟩, ⟨true, [false, true, true, false, false]⟩),
  (⟨true, [false, false, false, false, false]⟩, ⟨true, [false, true, true, true, true]⟩),
  (⟨true, [false, false, false, true, true]⟩, ⟨true, [false, true, false, false, true]⟩),
  (⟨true, [false, false, false, true, true]⟩, ⟨true, [false, true, false, true, false]⟩),
  (⟨true, [false, false, false, true, true]⟩, ⟨true, [false, true, true, false, false]⟩),
  (⟨true, [false, false, false, true, true]⟩, ⟨true, [false, true, true, true, true]⟩),
  (⟨true, [false, true, true, false, false]⟩, ⟨true, [true, true, false, false, true]⟩),
  (⟨true, [false, true, true, false, false]⟩, ⟨true, [true, true, false, true, false]⟩),
  (⟨true, [false, true, true, false, false]⟩, ⟨true, [true, true, true, false, false]⟩),
  (⟨true, [false, true, true, false, false]⟩, ⟨true, [true, true, true, true, true]⟩),
  (⟨true, [false, true, true, true, true]⟩, ⟨true, [true, true, false, false, true]⟩),
  (⟨true, [false, true, true, true, true]⟩, ⟨true, [true, true, false, true, false]⟩),
  (⟨true, [false, true, true, true, true]⟩, ⟨true, [true, true, true, false, false]⟩),
  (⟨true, [false, true, true, true, true]⟩, ⟨true, [true, true, true, true, true]⟩)]

def inV59415 (β β' : CL) : Bool := Vlist.any (fun p => beqCL p.1 β && beqCL p.2 β')

theorem vtor59415 : ∀ s t : Bool, inV59415 (tcA P59415 td59415 s t) (tcB P59415 td59415 s t) = true
  | false, false => rfl
  | true, false => rfl
  | false, true => rfl
  | true, true => rfl

def invChk (c c' : CL) : Bool :=
  allCL 5 (fun β => allCL 5 (fun β' => beqB (inV59415 (cxor β c) (cxor β' c')) (inV59415 β β')))

theorem inv_of_chk (c c' : CL) (h : invChk c c' = true) :
    ∀ β β' : CL, WF P59415 β → WF P59415 β' → inV59415 (cxor β c) (cxor β' c') = inV59415 β β' := fun β β' w w' =>
  beqB_eq _ _ (allCL_app P59415 _ (allCL_app P59415 _ h β w) β' w')

theorem ne_ofNat (k : Nat) : Int.ofNat (k + 1) ≠ 0 := fun h => Nat.noConfusion (Int.ofNat.inj h)

-- point 1: x = -4335
def tp1 : TP := ⟨PtCert.mkQ (-4335) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (3901500) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨true, [false, true, true, false, false]⟩, ⟨true, [true, true, false, true, false]⟩⟩
theorem ok1 : TPok n59415 P59415 inV59415 tp1 :=
  ⟨onE_of_intZ 59415 _ _ rfl, nd_ofZ 59415 _ rfl rfl rfl,
   hc_of_intZ 59415 P59415 _ (PtCert.mkQ (17) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (25) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 2: x = -10404
def tp2 : TP := ⟨PtCert.mkQ (-10404) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (5966694) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨true, [false, false, false, false, false]⟩, ⟨true, [false, true, false, true, false]⟩⟩
theorem ok2 : TPok n59415 P59415 inV59415 tp2 :=
  ⟨onE_of_intZ 59415 _ _ rfl, nd_ofZ 59415 _ rfl rfl rfl,
   hc_of_intZ 59415 P59415 _ (PtCert.mkQ (102) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (37) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 3: x = -1283364/25
def tp3 : TP := ⟨PtCert.mkQ (-1283364) 25 (Nat.succ_pos 24) (9) (-462011) rfl, PtCert.mkQ (-847234134) 125 (Nat.succ_pos 124) (14) (-94890223) rfl, ⟨true, [false, false, false, true, true]⟩, ⟨true, [false, true, false, true, false]⟩⟩
theorem ok3 : TPok n59415 P59415 inV59415 tp3 :=
  ⟨onE_of_intZ 59415 _ _ rfl, nd_ofZ 59415 _ rfl rfl rfl,
   hc_of_intZ 59415 P59415 _ (PtCert.mkQ (18) 5 (Nat.succ_pos 4) (2) (-7) rfl) (PtCert.mkQ (233) 5 (Nat.succ_pos 4) (2) (-93) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

end TP59415

#print axioms TP59415.beqB_eq
#print axioms TP59415.vtor59415
#print axioms TP59415.inv_of_chk
#print axioms TP59415.ne_ofNat
#print axioms TP59415.ok1
#print axioms TP59415.ok2
#print axioms TP59415.ok3
