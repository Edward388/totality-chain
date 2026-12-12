/-
  bsd/TP23405.lean — T39 (goal G289f-4h-5e2/5e3): the image V of E_23405 (32 classes: three Rank3Cert points and E[2])
  and five translation points away from E[2] whose first coordinates span all 32 sign/prime classes, with their
  certificates (points and square roots from tools/g289f4h_tp.py, a computation tool; everything is rechecked here by rfl).
    beqB, beqL, beqCL, inV23405    V-membership by Boolean comparison (no decidability instances)
    vtor23405                       the classes of E[2] lie in V
    tp1 … tp5, ok1 … ok5           the translation points and AssembleN.TPok for each
  Lean 4 core plus bsd/AssembleN, bsd/Tor23405, bsd/PtCertZ.
-/
import bsd.AssembleN
import bsd.Tor23405
import bsd.PtCertZ

set_option maxRecDepth 100000

namespace TP23405
open DetChain LibRing LibRat LibInt QModel QCls SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN
  QModelZ TorGen Tor23405 AssembleN PtCertZ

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
  (⟨false, [false, false, false, false]⟩, ⟨false, [false, true, false, false]⟩),
  (⟨false, [false, false, false, true]⟩, ⟨false, [false, false, true, false]⟩),
  (⟨false, [false, false, false, true]⟩, ⟨false, [false, true, true, false]⟩),
  (⟨false, [false, false, true, false]⟩, ⟨false, [false, false, true, false]⟩),
  (⟨false, [false, false, true, false]⟩, ⟨false, [false, true, true, false]⟩),
  (⟨false, [false, false, true, true]⟩, ⟨false, [false, false, false, false]⟩),
  (⟨false, [false, false, true, true]⟩, ⟨false, [false, true, false, false]⟩),
  (⟨false, [false, true, false, false]⟩, ⟨false, [true, false, false, false]⟩),
  (⟨false, [false, true, false, false]⟩, ⟨false, [true, true, false, false]⟩),
  (⟨false, [false, true, false, true]⟩, ⟨false, [true, false, true, false]⟩),
  (⟨false, [false, true, false, true]⟩, ⟨false, [true, true, true, false]⟩),
  (⟨false, [false, true, true, false]⟩, ⟨false, [true, false, true, false]⟩),
  (⟨false, [false, true, true, false]⟩, ⟨false, [true, true, true, false]⟩),
  (⟨false, [false, true, true, true]⟩, ⟨false, [true, false, false, false]⟩),
  (⟨false, [false, true, true, true]⟩, ⟨false, [true, true, false, false]⟩),
  (⟨true, [false, false, false, false]⟩, ⟨true, [false, false, true, true]⟩),
  (⟨true, [false, false, false, false]⟩, ⟨true, [false, true, true, true]⟩),
  (⟨true, [false, false, false, true]⟩, ⟨true, [false, false, false, true]⟩),
  (⟨true, [false, false, false, true]⟩, ⟨true, [false, true, false, true]⟩),
  (⟨true, [false, false, true, false]⟩, ⟨true, [false, false, false, true]⟩),
  (⟨true, [false, false, true, false]⟩, ⟨true, [false, true, false, true]⟩),
  (⟨true, [false, false, true, true]⟩, ⟨true, [false, false, true, true]⟩),
  (⟨true, [false, false, true, true]⟩, ⟨true, [false, true, true, true]⟩),
  (⟨true, [false, true, false, false]⟩, ⟨true, [true, false, true, true]⟩),
  (⟨true, [false, true, false, false]⟩, ⟨true, [true, true, true, true]⟩),
  (⟨true, [false, true, false, true]⟩, ⟨true, [true, false, false, true]⟩),
  (⟨true, [false, true, false, true]⟩, ⟨true, [true, true, false, true]⟩),
  (⟨true, [false, true, true, false]⟩, ⟨true, [true, false, false, true]⟩),
  (⟨true, [false, true, true, false]⟩, ⟨true, [true, true, false, true]⟩),
  (⟨true, [false, true, true, true]⟩, ⟨true, [true, false, true, true]⟩),
  (⟨true, [false, true, true, true]⟩, ⟨true, [true, true, true, true]⟩)]

def inV23405 (β β' : CL) : Bool := Vlist.any (fun p => beqCL p.1 β && beqCL p.2 β')

theorem vtor23405 : ∀ s t : Bool, inV23405 (tcA P23405 td23405 s t) (tcB P23405 td23405 s t) = true
  | false, false => rfl
  | true, false => rfl
  | false, true => rfl
  | true, true => rfl

def invChk (c c' : CL) : Bool :=
  allCL 4 (fun β => allCL 4 (fun β' => beqB (inV23405 (cxor β c) (cxor β' c')) (inV23405 β β')))

theorem inv_of_chk (c c' : CL) (h : invChk c c' = true) :
    ∀ β β' : CL, WF P23405 β → WF P23405 β' → inV23405 (cxor β c) (cxor β' c') = inV23405 β β' := fun β β' w w' =>
  beqB_eq _ _ (allCL_app P23405 _ (allCL_app P23405 _ h β w) β' w')

theorem ne_ofNat (k : Nat) : Int.ofNat (k + 1) ≠ 0 := fun h => Nat.noConfusion (Int.ofNat.inj h)

-- point 1: x = 37845
def tp1 : TP := ⟨PtCert.mkQ (37845) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (5785500) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨false, [false, true, false, false]⟩, ⟨false, [true, true, false, false]⟩⟩
theorem ok1 : TPok n23405 P23405 inV23405 tp1 :=
  ⟨onE_of_intZ 23405 _ _ rfl, nd_ofZ 23405 _ rfl rfl rfl,
   hc_of_intZ 23405 P23405 _ (PtCert.mkQ (87) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (38) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 2: x = 297724/9
def tp2 : TP := ⟨PtCert.mkQ (297724) 9 (Nat.succ_pos 8) (-2) (66161) rfl, PtCert.mkQ (114802982) 27 (Nat.succ_pos 26) (-10) (42519623) rfl, ⟨false, [false, false, true, false]⟩, ⟨false, [false, false, true, false]⟩⟩
theorem ok2 : TPok n23405 P23405 inV23405 tp2 :=
  ⟨onE_of_intZ 23405 _ _ rfl, nd_ofZ 23405 _ rfl rfl rfl,
   hc_of_intZ 23405 P23405 _ (PtCert.mkQ (98) 3 (Nat.succ_pos 2) (-1) (33) rfl) (PtCert.mkQ (53) 3 (Nat.succ_pos 2) (-1) (18) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 3: x = -2120795/529
def tp3 : TP := ⟨PtCert.mkQ (-2120795) 529 (Nat.succ_pos 528) (-140) (561269) rfl, PtCert.mkQ (-17764259100) 12167 (Nat.succ_pos 12166) (-5625) (8212703003) rfl, ⟨true, [false, true, false, true]⟩, ⟨true, [true, true, false, true]⟩⟩
theorem ok3 : TPok n23405 P23405 inV23405 tp3 :=
  ⟨onE_of_intZ 23405 _ _ rfl, nd_ofZ 23405 _ rfl rfl rfl,
   hc_of_intZ 23405 P23405 _ (PtCert.mkQ (53) 23 (Nat.succ_pos 22) (10) (-23) rfl) (PtCert.mkQ (98) 23 (Nat.succ_pos 22) (4) (-17) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 4: x = -87647044/5329
def tp4 : TP := ⟨PtCert.mkQ (-87647044) 5329 (Nat.succ_pos 5328) (-641) (10542645) rfl, PtCert.mkQ (830762506554) 389017 (Nat.succ_pos 389016) (161427) (-344734289621) rfl, ⟨true, [false, false, false, false]⟩, ⟨true, [false, false, true, true]⟩⟩
theorem ok4 : TPok n23405 P23405 inV23405 tp4 :=
  ⟨onE_of_intZ 23405 _ _ rfl, nd_ofZ 23405 _ rfl rfl rfl,
   hc_of_intZ 23405 P23405 _ (PtCert.mkQ (9362) 73 (Nat.succ_pos 72) (-4) (513) rfl) (PtCert.mkQ (213) 73 (Nat.succ_pos 72) (12) (-35) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

end TP23405

#print axioms TP23405.beqB_eq
#print axioms TP23405.vtor23405
#print axioms TP23405.inv_of_chk
#print axioms TP23405.ne_ofNat
#print axioms TP23405.ok1
#print axioms TP23405.ok2
#print axioms TP23405.ok3
#print axioms TP23405.ok4
