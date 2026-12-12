/-
  bsd/TP132405.lean — T39 (goal G289f-4h-5e2/5e3): the image V of E_132405 (32 classes: three Rank3Cert points and E[2])
  and five translation points away from E[2] whose first coordinates span all 32 sign/prime classes, with their
  certificates (points and square roots from tools/g289f4h_tp.py, a computation tool; everything is rechecked here by rfl).
    beqB, beqL, beqCL, inV132405    V-membership by Boolean comparison (no decidability instances)
    vtor132405                       the classes of E[2] lie in V
    tp1 … tp5, ok1 … ok5           the translation points and AssembleN.TPok for each
  Lean 4 core plus bsd/AssembleN, bsd/Tor132405, bsd/PtCertZ.
-/
import bsd.AssembleN
import bsd.Tor132405
import bsd.PtCertZ

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace TP132405
open DetChain LibRing LibRat LibInt QModel QCls SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN
  QModelZ TorGen Tor132405 AssembleN PtCertZ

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
  (⟨false, [false, false, false, false, false, false]⟩, ⟨false, [false, false, false, false, true, true]⟩),
  (⟨false, [false, false, false, false, true, true]⟩, ⟨false, [true, false, true, false, false, true]⟩),
  (⟨false, [false, false, false, false, true, true]⟩, ⟨false, [true, false, true, false, true, false]⟩),
  (⟨false, [false, false, false, true, false, true]⟩, ⟨false, [false, false, false, true, false, true]⟩),
  (⟨false, [false, false, false, true, false, true]⟩, ⟨false, [false, false, false, true, true, false]⟩),
  (⟨false, [false, false, false, true, true, false]⟩, ⟨false, [true, false, true, true, false, false]⟩),
  (⟨false, [false, false, false, true, true, false]⟩, ⟨false, [true, false, true, true, true, true]⟩),
  (⟨false, [false, true, true, false, false, true]⟩, ⟨false, [false, false, true, true, false, false]⟩),
  (⟨false, [false, true, true, false, false, true]⟩, ⟨false, [false, false, true, true, true, true]⟩),
  (⟨false, [false, true, true, false, true, false]⟩, ⟨false, [true, false, false, true, false, true]⟩),
  (⟨false, [false, true, true, false, true, false]⟩, ⟨false, [true, false, false, true, true, false]⟩),
  (⟨false, [false, true, true, true, false, false]⟩, ⟨false, [false, false, true, false, false, true]⟩),
  (⟨false, [false, true, true, true, false, false]⟩, ⟨false, [false, false, true, false, true, false]⟩),
  (⟨false, [false, true, true, true, true, true]⟩, ⟨false, [true, false, false, false, false, false]⟩),
  (⟨false, [false, true, true, true, true, true]⟩, ⟨false, [true, false, false, false, true, true]⟩),
  (⟨true, [false, false, false, false, false, false]⟩, ⟨true, [false, true, true, true, false, false]⟩),
  (⟨true, [false, false, false, false, false, false]⟩, ⟨true, [false, true, true, true, true, true]⟩),
  (⟨true, [false, false, false, false, true, true]⟩, ⟨true, [true, true, false, true, false, true]⟩),
  (⟨true, [false, false, false, false, true, true]⟩, ⟨true, [true, true, false, true, true, false]⟩),
  (⟨true, [false, false, false, true, false, true]⟩, ⟨true, [false, true, true, false, false, true]⟩),
  (⟨true, [false, false, false, true, false, true]⟩, ⟨true, [false, true, true, false, true, false]⟩),
  (⟨true, [false, false, false, true, true, false]⟩, ⟨true, [true, true, false, false, false, false]⟩),
  (⟨true, [false, false, false, true, true, false]⟩, ⟨true, [true, true, false, false, true, true]⟩),
  (⟨true, [false, true, true, false, false, true]⟩, ⟨true, [false, true, false, false, false, false]⟩),
  (⟨true, [false, true, true, false, false, true]⟩, ⟨true, [false, true, false, false, true, true]⟩),
  (⟨true, [false, true, true, false, true, false]⟩, ⟨true, [true, true, true, false, false, true]⟩),
  (⟨true, [false, true, true, false, true, false]⟩, ⟨true, [true, true, true, false, true, false]⟩),
  (⟨true, [false, true, true, true, false, false]⟩, ⟨true, [false, true, false, true, false, true]⟩),
  (⟨true, [false, true, true, true, false, false]⟩, ⟨true, [false, true, false, true, true, false]⟩),
  (⟨true, [false, true, true, true, true, true]⟩, ⟨true, [true, true, true, true, false, false]⟩),
  (⟨true, [false, true, true, true, true, true]⟩, ⟨true, [true, true, true, true, true, true]⟩)]

def inV132405 (β β' : CL) : Bool := Vlist.any (fun p => beqCL p.1 β && beqCL p.2 β')

theorem vtor132405 : ∀ s t : Bool, inV132405 (tcA P132405 td132405 s t) (tcB P132405 td132405 s t) = true
  | false, false => rfl
  | true, false => rfl
  | false, true => rfl
  | true, true => rfl

def invChk (c c' : CL) : Bool :=
  allCL 6 (fun β => allCL 6 (fun β' => beqB (inV132405 (cxor β c) (cxor β' c')) (inV132405 β β')))

theorem inv_of_chk (c c' : CL) (h : invChk c c' = true) :
    ∀ β β' : CL, WF P132405 β → WF P132405 β' → inV132405 (cxor β c) (cxor β' c') = inV132405 β β' := fun β β' w w' =>
  beqB_eq _ _ (allCL_app P132405 _ (allCL_app P132405 _ h β w) β' w')

theorem ne_ofNat (k : Nat) : Int.ofNat (k + 1) ≠ 0 := fun h => Nat.noConfusion (Int.ofNat.inj h)

-- point 1: x = -56355
def tp1 : TP := ⟨PtCert.mkQ (-56355) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (28442700) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨true, [false, true, true, false, true, false]⟩, ⟨true, [true, true, true, false, true, false]⟩⟩
theorem ok1 : TPok n132405 P132405 inV132405 tp1 :=
  ⟨onE_of_intZ 132405 _ _ rfl, nd_ofZ 132405 _ rfl rfl rfl,
   hc_of_intZ 132405 P132405 _ (PtCert.mkQ (17) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (22) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 2: x = -66339
def tp2 : TP := ⟨PtCert.mkQ (-66339) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (29513484) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨true, [false, false, false, true, true, false]⟩, ⟨true, [true, true, false, false, false, false]⟩⟩
theorem ok2 : TPok n132405 P132405 inV132405 tp2 :=
  ⟨onE_of_intZ 132405 _ _ rfl, nd_ofZ 132405 _ rfl rfl rfl,
   hc_of_intZ 132405 P132405 _ (PtCert.mkQ (27) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (182) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 3: x = -44100
def tp3 : TP := ⟨PtCert.mkQ (-44100) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (26217450) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨true, [false, false, false, false, false, false]⟩, ⟨true, [false, true, true, true, false, false]⟩⟩
theorem ok3 : TPok n132405 P132405 inV132405 tp3 :=
  ⟨onE_of_intZ 132405 _ _ rfl, nd_ofZ 132405 _ rfl rfl rfl,
   hc_of_intZ 132405 P132405 _ (PtCert.mkQ (210) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (41) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 4: x = 328636
def tp4 : TP := ⟨PtCert.mkQ (328636) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (-172429334) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨false, [false, false, false, true, false, true]⟩, ⟨false, [false, false, false, true, false, true]⟩⟩
theorem ok4 : TPok n132405 P132405 inV132405 tp4 :=
  ⟨onE_of_intZ 132405 _ _ rfl, nd_ofZ 132405 _ rfl rfl rfl,
   hc_of_intZ 132405 P132405 _ (PtCert.mkQ (22) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (17) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

end TP132405

#print axioms TP132405.beqB_eq
#print axioms TP132405.vtor132405
#print axioms TP132405.inv_of_chk
#print axioms TP132405.ne_ofNat
#print axioms TP132405.ok1
#print axioms TP132405.ok2
#print axioms TP132405.ok3
#print axioms TP132405.ok4
