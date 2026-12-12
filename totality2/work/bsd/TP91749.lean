/-
  bsd/TP91749.lean — T39 (goal G289f-4h-5e2/5e3): the image V of E_91749 (32 classes: three Rank3Cert points and E[2])
  and five translation points away from E[2] whose first coordinates span all 32 sign/prime classes, with their
  certificates (points and square roots from tools/g289f4h_tp.py, a computation tool; everything is rechecked here by rfl).
    beqB, beqL, beqCL, inV91749    V-membership by Boolean comparison (no decidability instances)
    vtor91749                       the classes of E[2] lie in V
    tp1 … tp5, ok1 … ok5           the translation points and AssembleN.TPok for each
  Lean 4 core plus bsd/AssembleN, bsd/Tor91749, bsd/PtCertZ.
-/
import bsd.AssembleN
import bsd.Tor91749
import bsd.PtCertZ

set_option maxRecDepth 100000

namespace TP91749
open DetChain LibRing LibRat LibInt QModel QCls SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN
  QModelZ TorGen Tor91749 AssembleN PtCertZ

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
  (⟨false, [false, false, false, false, true]⟩, ⟨false, [false, true, true, false, true]⟩),
  (⟨false, [false, false, false, false, true]⟩, ⟨false, [false, true, true, true, false]⟩),
  (⟨false, [false, false, false, true, false]⟩, ⟨false, [false, true, true, false, true]⟩),
  (⟨false, [false, false, false, true, false]⟩, ⟨false, [false, true, true, true, false]⟩),
  (⟨false, [false, false, false, true, true]⟩, ⟨false, [false, false, false, false, false]⟩),
  (⟨false, [false, false, false, true, true]⟩, ⟨false, [false, false, false, true, true]⟩),
  (⟨false, [false, true, true, false, false]⟩, ⟨false, [true, false, false, false, false]⟩),
  (⟨false, [false, true, true, false, false]⟩, ⟨false, [true, false, false, true, true]⟩),
  (⟨false, [false, true, true, false, true]⟩, ⟨false, [true, true, true, false, true]⟩),
  (⟨false, [false, true, true, false, true]⟩, ⟨false, [true, true, true, true, false]⟩),
  (⟨false, [false, true, true, true, false]⟩, ⟨false, [true, true, true, false, true]⟩),
  (⟨false, [false, true, true, true, false]⟩, ⟨false, [true, true, true, true, false]⟩),
  (⟨false, [false, true, true, true, true]⟩, ⟨false, [true, false, false, false, false]⟩),
  (⟨false, [false, true, true, true, true]⟩, ⟨false, [true, false, false, true, true]⟩),
  (⟨true, [false, false, false, false, false]⟩, ⟨true, [false, true, true, false, false]⟩),
  (⟨true, [false, false, false, false, false]⟩, ⟨true, [false, true, true, true, true]⟩),
  (⟨true, [false, false, false, false, true]⟩, ⟨true, [false, false, false, false, true]⟩),
  (⟨true, [false, false, false, false, true]⟩, ⟨true, [false, false, false, true, false]⟩),
  (⟨true, [false, false, false, true, false]⟩, ⟨true, [false, false, false, false, true]⟩),
  (⟨true, [false, false, false, true, false]⟩, ⟨true, [false, false, false, true, false]⟩),
  (⟨true, [false, false, false, true, true]⟩, ⟨true, [false, true, true, false, false]⟩),
  (⟨true, [false, false, false, true, true]⟩, ⟨true, [false, true, true, true, true]⟩),
  (⟨true, [false, true, true, false, false]⟩, ⟨true, [true, true, true, false, false]⟩),
  (⟨true, [false, true, true, false, false]⟩, ⟨true, [true, true, true, true, true]⟩),
  (⟨true, [false, true, true, false, true]⟩, ⟨true, [true, false, false, false, true]⟩),
  (⟨true, [false, true, true, false, true]⟩, ⟨true, [true, false, false, true, false]⟩),
  (⟨true, [false, true, true, true, false]⟩, ⟨true, [true, false, false, false, true]⟩),
  (⟨true, [false, true, true, true, false]⟩, ⟨true, [true, false, false, true, false]⟩),
  (⟨true, [false, true, true, true, true]⟩, ⟨true, [true, true, true, false, false]⟩),
  (⟨true, [false, true, true, true, true]⟩, ⟨true, [true, true, true, true, true]⟩)]

def inV91749 (β β' : CL) : Bool := Vlist.any (fun p => beqCL p.1 β && beqCL p.2 β')

theorem vtor91749 : ∀ s t : Bool, inV91749 (tcA P91749 td91749 s t) (tcB P91749 td91749 s t) = true
  | false, false => rfl
  | true, false => rfl
  | false, true => rfl
  | true, true => rfl

def invChk (c c' : CL) : Bool :=
  allCL 5 (fun β => allCL 5 (fun β' => beqB (inV91749 (cxor β c) (cxor β' c')) (inV91749 β β')))

theorem inv_of_chk (c c' : CL) (h : invChk c c' = true) :
    ∀ β β' : CL, WF P91749 β → WF P91749 β' → inV91749 (cxor β c) (cxor β' c') = inV91749 β β' := fun β β' w w' =>
  beqB_eq _ _ (allCL_app P91749 _ (allCL_app P91749 _ h β w) β' w')

theorem ne_ofNat (k : Nat) : Int.ofNat (k + 1) ≠ 0 := fun h => Nat.noConfusion (Int.ofNat.inj h)

-- point 1: x = -43197
def tp1 : TP := ⟨PtCert.mkQ (-43197) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (16823268) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨true, [false, true, true, true, false]⟩, ⟨true, [true, false, false, true, false]⟩⟩
theorem ok1 : TPok n91749 P91749 inV91749 tp1 :=
  ⟨onE_of_intZ 91749 _ _ rfl, nd_ofZ 91749 _ rfl rfl rfl,
   hc_of_intZ 91749 P91749 _ (PtCert.mkQ (11) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (63) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 2: x = -35301
def tp2 : TP := ⟨PtCert.mkQ (-35301) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (15911280) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨true, [false, true, true, false, false]⟩, ⟨true, [true, true, true, false, false]⟩⟩
theorem ok2 : TPok n91749 P91749 inV91749 tp2 :=
  ⟨onE_of_intZ 91749 _ _ rfl, nd_ofZ 91749 _ rfl rfl rfl,
   hc_of_intZ 91749 P91749 _ (PtCert.mkQ (41) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (55) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 3: x = 1020033/4
def tp3 : TP := ⟨PtCert.mkQ (1020033) 4 (Nat.succ_pos 3) (1) (-255008) rfl, PtCert.mkQ (-961211097) 8 (Nat.succ_pos 7) (1) (-120151387) rfl, ⟨false, [false, false, false, false, true]⟩, ⟨false, [false, true, true, false, true]⟩⟩
theorem ok3 : TPok n91749 P91749 inV91749 tp3 :=
  ⟨onE_of_intZ 91749 _ _ rfl, nd_ofZ 91749 _ rfl rfl rfl,
   hc_of_intZ 91749 P91749 _ (PtCert.mkQ (63) 2 (Nat.succ_pos 1) (1) (-31) rfl) (PtCert.mkQ (11) 2 (Nat.succ_pos 1) (1) (-5) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 4: x = -297092/9
def tp4 : TP := ⟨PtCert.mkQ (-297092) 9 (Nat.succ_pos 8) (-4) (132041) rfl, PtCert.mkQ (-419939542) 27 (Nat.succ_pos 26) (-8) (124426531) rfl, ⟨true, [false, false, false, false, true]⟩, ⟨true, [false, false, false, true, false]⟩⟩
theorem ok4 : TPok n91749 P91749 inV91749 tp4 :=
  ⟨onE_of_intZ 91749 _ _ rfl, nd_ofZ 91749 _ rfl rfl rfl,
   hc_of_intZ 91749 P91749 _ (PtCert.mkQ (34) 3 (Nat.succ_pos 2) (1) (-11) rfl) (PtCert.mkQ (257) 3 (Nat.succ_pos 2) (-1) (86) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

end TP91749

#print axioms TP91749.beqB_eq
#print axioms TP91749.vtor91749
#print axioms TP91749.inv_of_chk
#print axioms TP91749.ne_ofNat
#print axioms TP91749.ok1
#print axioms TP91749.ok2
#print axioms TP91749.ok3
#print axioms TP91749.ok4
