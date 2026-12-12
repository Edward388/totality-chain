/-
  bsd/TP22134.lean — T39 (goal G289f-4h-5e2/5e3): the image V of E_22134 (32 classes: three Rank3Cert points and E[2])
  and five translation points away from E[2] whose first coordinates span all 32 sign/prime classes, with their
  certificates (points and square roots from tools/g289f4h_tp.py, a computation tool; everything is rechecked here by rfl).
    beqB, beqL, beqCL, inV22134    V-membership by Boolean comparison (no decidability instances)
    vtor22134                       the classes of E[2] lie in V
    tp1 … tp5, ok1 … ok5           the translation points and AssembleN.TPok for each
  Lean 4 core plus bsd/AssembleN, bsd/Tor22134, bsd/PtCertZ.
-/
import bsd.AssembleN
import bsd.Tor22134
import bsd.PtCertZ

set_option maxRecDepth 100000

namespace TP22134
open DetChain LibRing LibRat LibInt QModel QCls SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN
  QModelZ TorGen Tor22134 AssembleN PtCertZ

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
  (⟨false, [false, false, false, true, true]⟩, ⟨false, [true, true, false, false, true]⟩),
  (⟨false, [false, false, true, false, true]⟩, ⟨false, [false, false, false, false, false]⟩),
  (⟨false, [false, false, true, true, false]⟩, ⟨false, [true, true, false, false, true]⟩),
  (⟨false, [false, true, false, false, true]⟩, ⟨false, [false, false, false, true, true]⟩),
  (⟨false, [false, true, false, true, false]⟩, ⟨false, [true, true, false, true, false]⟩),
  (⟨false, [false, true, true, false, false]⟩, ⟨false, [false, false, false, true, true]⟩),
  (⟨false, [false, true, true, true, true]⟩, ⟨false, [true, true, false, true, false]⟩),
  (⟨false, [true, false, false, false, false]⟩, ⟨false, [false, true, false, true, false]⟩),
  (⟨false, [true, false, false, true, true]⟩, ⟨false, [true, false, false, true, true]⟩),
  (⟨false, [true, false, true, false, true]⟩, ⟨false, [false, true, false, true, false]⟩),
  (⟨false, [true, false, true, true, false]⟩, ⟨false, [true, false, false, true, true]⟩),
  (⟨false, [true, true, false, false, true]⟩, ⟨false, [false, true, false, false, true]⟩),
  (⟨false, [true, true, false, true, false]⟩, ⟨false, [true, false, false, false, false]⟩),
  (⟨false, [true, true, true, false, false]⟩, ⟨false, [false, true, false, false, true]⟩),
  (⟨false, [true, true, true, true, true]⟩, ⟨false, [true, false, false, false, false]⟩),
  (⟨true, [false, false, false, false, false]⟩, ⟨true, [true, true, true, true, true]⟩),
  (⟨true, [false, false, false, true, true]⟩, ⟨true, [false, false, true, true, false]⟩),
  (⟨true, [false, false, true, false, true]⟩, ⟨true, [true, true, true, true, true]⟩),
  (⟨true, [false, false, true, true, false]⟩, ⟨true, [false, false, true, true, false]⟩),
  (⟨true, [false, true, false, false, true]⟩, ⟨true, [true, true, true, false, false]⟩),
  (⟨true, [false, true, false, true, false]⟩, ⟨true, [false, false, true, false, true]⟩),
  (⟨true, [false, true, true, false, false]⟩, ⟨true, [true, true, true, false, false]⟩),
  (⟨true, [false, true, true, true, true]⟩, ⟨true, [false, false, true, false, true]⟩),
  (⟨true, [true, false, false, false, false]⟩, ⟨true, [true, false, true, false, true]⟩),
  (⟨true, [true, false, false, true, true]⟩, ⟨true, [false, true, true, false, false]⟩),
  (⟨true, [true, false, true, false, true]⟩, ⟨true, [true, false, true, false, true]⟩),
  (⟨true, [true, false, true, true, false]⟩, ⟨true, [false, true, true, false, false]⟩),
  (⟨true, [true, true, false, false, true]⟩, ⟨true, [true, false, true, true, false]⟩),
  (⟨true, [true, true, false, true, false]⟩, ⟨true, [false, true, true, true, true]⟩),
  (⟨true, [true, true, true, false, false]⟩, ⟨true, [true, false, true, true, false]⟩),
  (⟨true, [true, true, true, true, true]⟩, ⟨true, [false, true, true, true, true]⟩)]

def inV22134 (β β' : CL) : Bool := Vlist.any (fun p => beqCL p.1 β && beqCL p.2 β')

theorem vtor22134 : ∀ s t : Bool, inV22134 (tcA P22134 td22134 s t) (tcB P22134 td22134 s t) = true
  | false, false => rfl
  | true, false => rfl
  | false, true => rfl
  | true, true => rfl

def invChk (c c' : CL) : Bool :=
  allCL 5 (fun β => allCL 5 (fun β' => beqB (inV22134 (cxor β c) (cxor β' c')) (inV22134 β β')))

theorem inv_of_chk (c c' : CL) (h : invChk c c' = true) :
    ∀ β β' : CL, WF P22134 β → WF P22134 β' → inV22134 (cxor β c) (cxor β' c') = inV22134 β β' := fun β β' w w' =>
  beqB_eq _ _ (allCL_app P22134 _ (allCL_app P22134 _ h β w) β' w')

theorem ne_ofNat (k : Nat) : Int.ofNat (k + 1) ≠ 0 := fun h => Nat.noConfusion (Int.ofNat.inj h)

-- point 1: x = -84
def tp1 : TP := ⟨PtCert.mkQ (-84) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (202860) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨true, [false, true, true, false, false]⟩, ⟨true, [true, true, true, false, false]⟩⟩
theorem ok1 : TPok n22134 P22134 inV22134 tp1 :=
  ⟨onE_of_intZ 22134 _ _ rfl, nd_ofZ 22134 _ rfl rfl rfl,
   hc_of_intZ 22134 P22134 _ (PtCert.mkQ (2) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (23) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 2: x = 24684
def tp2 : TP := ⟨PtCert.mkQ (24684) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (1716660) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨false, [false, true, false, true, false]⟩, ⟨false, [true, true, false, true, false]⟩⟩
theorem ok2 : TPok n22134 P22134 inV22134 tp2 :=
  ⟨onE_of_intZ 22134 _ _ rfl, nd_ofZ 22134 _ rfl rfl rfl,
   hc_of_intZ 22134 P22134 _ (PtCert.mkQ (22) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (5) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 3: x = 46818
def tp3 : TP := ⟨PtCert.mkQ (46818) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (8926632) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨false, [true, false, false, false, false]⟩, ⟨false, [false, true, false, true, false]⟩⟩
theorem ok3 : TPok n22134 P22134 inV22134 tp3 :=
  ⟨onE_of_intZ 22134 _ _ rfl, nd_ofZ 22134 _ rfl rfl rfl,
   hc_of_intZ 22134 P22134 _ (PtCert.mkQ (153) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (22) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 4: x = 40362
def tp4 : TP := ⟨PtCert.mkQ (40362) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (6780816) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨false, [true, true, true, false, false]⟩, ⟨false, [false, true, false, false, true]⟩⟩
theorem ok4 : TPok n22134 P22134 inV22134 tp4 :=
  ⟨onE_of_intZ 22134 _ _ rfl, nd_ofZ 22134 _ rfl rfl rfl,
   hc_of_intZ 22134 P22134 _ (PtCert.mkQ (31) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (14) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 5: x = 75888
def tp5 : TP := ⟨PtCert.mkQ (75888) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (-19996488) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨false, [false, false, false, true, true]⟩, ⟨false, [true, true, false, false, true]⟩⟩
theorem ok5 : TPok n22134 P22134 inV22134 tp5 :=
  ⟨onE_of_intZ 22134 _ _ rfl, nd_ofZ 22134 _ rfl rfl rfl,
   hc_of_intZ 22134 P22134 _ (PtCert.mkQ (12) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (17) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

end TP22134

#print axioms TP22134.beqB_eq
#print axioms TP22134.vtor22134
#print axioms TP22134.inv_of_chk
#print axioms TP22134.ne_ofNat
#print axioms TP22134.ok1
#print axioms TP22134.ok2
#print axioms TP22134.ok3
#print axioms TP22134.ok4
#print axioms TP22134.ok5
