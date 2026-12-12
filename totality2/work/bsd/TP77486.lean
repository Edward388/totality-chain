/-
  bsd/TP77486.lean — T39 (goal G289f-4h-5e2/5e3): the image V of E_77486 (32 classes: three Rank3Cert points and E[2])
  and five translation points away from E[2] whose first coordinates span all 32 sign/prime classes, with their
  certificates (points and square roots from tools/g289f4h_tp.py, a computation tool; everything is rechecked here by rfl).
    beqB, beqL, beqCL, inV77486    V-membership by Boolean comparison (no decidability instances)
    vtor77486                       the classes of E[2] lie in V
    tp1 … tp5, ok1 … ok5           the translation points and AssembleN.TPok for each
  Lean 4 core plus bsd/AssembleN, bsd/Tor77486, bsd/PtCertZ.
-/
import bsd.AssembleN
import bsd.Tor77486
import bsd.PtCertZ

set_option maxRecDepth 100000

namespace TP77486
open DetChain LibRing LibRat LibInt QModel QCls SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN
  QModelZ TorGen Tor77486 AssembleN PtCertZ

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
  (⟨false, [false, false, true, false]⟩, ⟨false, [true, false, true, true]⟩),
  (⟨false, [false, false, true, false]⟩, ⟨false, [true, true, true, true]⟩),
  (⟨false, [false, true, false, false]⟩, ⟨false, [false, false, false, false]⟩),
  (⟨false, [false, true, false, false]⟩, ⟨false, [false, true, false, false]⟩),
  (⟨false, [false, true, true, false]⟩, ⟨false, [true, false, true, true]⟩),
  (⟨false, [false, true, true, false]⟩, ⟨false, [true, true, true, true]⟩),
  (⟨false, [true, false, false, true]⟩, ⟨false, [false, false, true, true]⟩),
  (⟨false, [true, false, false, true]⟩, ⟨false, [false, true, true, true]⟩),
  (⟨false, [true, false, true, true]⟩, ⟨false, [true, false, false, false]⟩),
  (⟨false, [true, false, true, true]⟩, ⟨false, [true, true, false, false]⟩),
  (⟨false, [true, true, false, true]⟩, ⟨false, [false, false, true, true]⟩),
  (⟨false, [true, true, false, true]⟩, ⟨false, [false, true, true, true]⟩),
  (⟨false, [true, true, true, true]⟩, ⟨false, [true, false, false, false]⟩),
  (⟨false, [true, true, true, true]⟩, ⟨false, [true, true, false, false]⟩),
  (⟨true, [false, false, false, false]⟩, ⟨true, [true, false, true, true]⟩),
  (⟨true, [false, false, false, false]⟩, ⟨true, [true, true, true, true]⟩),
  (⟨true, [false, false, true, false]⟩, ⟨true, [false, false, false, false]⟩),
  (⟨true, [false, false, true, false]⟩, ⟨true, [false, true, false, false]⟩),
  (⟨true, [false, true, false, false]⟩, ⟨true, [true, false, true, true]⟩),
  (⟨true, [false, true, false, false]⟩, ⟨true, [true, true, true, true]⟩),
  (⟨true, [false, true, true, false]⟩, ⟨true, [false, false, false, false]⟩),
  (⟨true, [false, true, true, false]⟩, ⟨true, [false, true, false, false]⟩),
  (⟨true, [true, false, false, true]⟩, ⟨true, [true, false, false, false]⟩),
  (⟨true, [true, false, false, true]⟩, ⟨true, [true, true, false, false]⟩),
  (⟨true, [true, false, true, true]⟩, ⟨true, [false, false, true, true]⟩),
  (⟨true, [true, false, true, true]⟩, ⟨true, [false, true, true, true]⟩),
  (⟨true, [true, true, false, true]⟩, ⟨true, [true, false, false, false]⟩),
  (⟨true, [true, true, false, true]⟩, ⟨true, [true, true, false, false]⟩),
  (⟨true, [true, true, true, true]⟩, ⟨true, [false, false, true, true]⟩),
  (⟨true, [true, true, true, true]⟩, ⟨true, [false, true, true, true]⟩)]

def inV77486 (β β' : CL) : Bool := Vlist.any (fun p => beqCL p.1 β && beqCL p.2 β')

theorem vtor77486 : ∀ s t : Bool, inV77486 (tcA P77486 td77486 s t) (tcB P77486 td77486 s t) = true
  | false, false => rfl
  | true, false => rfl
  | false, true => rfl
  | true, true => rfl

def invChk (c c' : CL) : Bool :=
  allCL 4 (fun β => allCL 4 (fun β' => beqB (inV77486 (cxor β c) (cxor β' c')) (inV77486 β β')))

theorem inv_of_chk (c c' : CL) (h : invChk c c' = true) :
    ∀ β β' : CL, WF P77486 β → WF P77486 β' → inV77486 (cxor β c) (cxor β' c') = inV77486 β β' := fun β β' w w' =>
  beqB_eq _ _ (allCL_app P77486 _ (allCL_app P77486 _ h β w) β' w')

theorem ne_ofNat (k : Nat) : Int.ofNat (k + 1) ≠ 0 := fun h => Nat.noConfusion (Int.ofNat.inj h)

-- point 1: x = -72283
def tp1 : TP := ⟨PtCert.mkQ (-72283) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (7505091) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨true, [false, false, true, false]⟩, ⟨true, [false, false, false, false]⟩⟩
theorem ok1 : TPok n77486 P77486 inV77486 tp1 :=
  ⟨onE_of_intZ 77486 _ _ rfl, nd_ofZ 77486 _ rfl rfl rfl,
   hc_of_intZ 77486 P77486 _ (PtCert.mkQ (41) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (387) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 2: x = 328457/4
def tp2 : TP := ⟨PtCert.mkQ (328457) 4 (Nat.succ_pos 3) (1) (-82114) rfl, PtCert.mkQ (62305221) 8 (Nat.succ_pos 7) (-3) (23364458) rfl, ⟨false, [false, true, false, false]⟩, ⟨false, [false, true, false, false]⟩⟩
theorem ok2 : TPok n77486 P77486 inV77486 tp2 :=
  ⟨onE_of_intZ 77486 _ _ rfl, nd_ofZ 77486 _ rfl rfl rfl,
   hc_of_intZ 77486 P77486 _ (PtCert.mkQ (139) 2 (Nat.succ_pos 1) (1) (-69) rfl) (PtCert.mkQ (33) 2 (Nat.succ_pos 1) (1) (-16) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 3: x = 4899850/49
def tp3 : TP := ⟨PtCert.mkQ (4899850) 49 (Nat.succ_pos 48) (16) (-1599951) rfl, PtCert.mkQ (6855870120) 343 (Nat.succ_pos 342) (15) (-299819393) rfl, ⟨false, [true, false, false, true]⟩, ⟨false, [false, false, true, true]⟩⟩
theorem ok3 : TPok n77486 P77486 inV77486 tp3 :=
  ⟨onE_of_intZ 77486 _ _ rfl, nd_ofZ 77486 _ rfl rfl rfl,
   hc_of_intZ 77486 P77486 _ (PtCert.mkQ (215) 7 (Nat.succ_pos 6) (3) (-92) rfl) (PtCert.mkQ (22) 7 (Nat.succ_pos 6) (1) (-3) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 4: x = -218042/81
def tp4 : TP := ⟨PtCert.mkQ (-218042) 81 (Nat.succ_pos 80) (8) (-21535) rfl, PtCert.mkQ (-2928978008) 729 (Nat.succ_pos 728) (-352) (1414266473) rfl, ⟨true, [true, true, false, true]⟩, ⟨true, [true, false, false, false]⟩⟩
theorem ok4 : TPok n77486 P77486 inV77486 tp4 :=
  ⟨onE_of_intZ 77486 _ _ rfl, nd_ofZ 77486 _ rfl rfl rfl,
   hc_of_intZ 77486 P77486 _ (PtCert.mkQ (11) 9 (Nat.succ_pos 8) (-4) (5) rfl) (PtCert.mkQ (1802) 9 (Nat.succ_pos 8) (-4) (801) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

end TP77486

#print axioms TP77486.beqB_eq
#print axioms TP77486.vtor77486
#print axioms TP77486.inv_of_chk
#print axioms TP77486.ne_ofNat
#print axioms TP77486.ok1
#print axioms TP77486.ok2
#print axioms TP77486.ok3
#print axioms TP77486.ok4
