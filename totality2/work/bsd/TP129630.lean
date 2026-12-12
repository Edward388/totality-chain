/-
  bsd/TP129630.lean — T39 (goal G289f-4h-5e2/5e3): the image V of E_129630 (32 classes: three Rank3Cert points and E[2])
  and five translation points away from E[2] whose first coordinates span all 32 sign/prime classes, with their
  certificates (points and square roots from tools/g289f4h_tp.py, a computation tool; everything is rechecked here by rfl).
    beqB, beqL, beqCL, inV129630    V-membership by Boolean comparison (no decidability instances)
    vtor129630                       the classes of E[2] lie in V
    tp1 … tp5, ok1 … ok5           the translation points and AssembleN.TPok for each
  Lean 4 core plus bsd/AssembleN, bsd/Tor129630, bsd/PtCertZ.
-/
import bsd.AssembleN
import bsd.Tor129630
import bsd.PtCertZ

set_option maxRecDepth 100000

namespace TP129630
open DetChain LibRing LibRat LibInt QModel QCls SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN
  QModelZ TorGen Tor129630 AssembleN PtCertZ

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
  (⟨false, [false, false, true, true, true]⟩, ⟨false, [false, true, false, false, true]⟩),
  (⟨false, [false, false, true, true, true]⟩, ⟨false, [false, true, false, true, false]⟩),
  (⟨false, [false, false, true, true, true]⟩, ⟨false, [false, true, true, false, false]⟩),
  (⟨false, [false, false, true, true, true]⟩, ⟨false, [false, true, true, true, true]⟩),
  (⟨false, [true, true, false, false, false]⟩, ⟨false, [true, true, false, false, true]⟩),
  (⟨false, [true, true, false, false, false]⟩, ⟨false, [true, true, false, true, false]⟩),
  (⟨false, [true, true, false, false, false]⟩, ⟨false, [true, true, true, false, false]⟩),
  (⟨false, [true, true, false, false, false]⟩, ⟨false, [true, true, true, true, true]⟩),
  (⟨false, [true, true, true, true, true]⟩, ⟨false, [true, false, false, false, false]⟩),
  (⟨false, [true, true, true, true, true]⟩, ⟨false, [true, false, false, true, true]⟩),
  (⟨false, [true, true, true, true, true]⟩, ⟨false, [true, false, true, false, true]⟩),
  (⟨false, [true, true, true, true, true]⟩, ⟨false, [true, false, true, true, false]⟩),
  (⟨true, [false, false, false, false, false]⟩, ⟨true, [true, true, false, false, true]⟩),
  (⟨true, [false, false, false, false, false]⟩, ⟨true, [true, true, false, true, false]⟩),
  (⟨true, [false, false, false, false, false]⟩, ⟨true, [true, true, true, false, false]⟩),
  (⟨true, [false, false, false, false, false]⟩, ⟨true, [true, true, true, true, true]⟩),
  (⟨true, [false, false, true, true, true]⟩, ⟨true, [true, false, false, false, false]⟩),
  (⟨true, [false, false, true, true, true]⟩, ⟨true, [true, false, false, true, true]⟩),
  (⟨true, [false, false, true, true, true]⟩, ⟨true, [true, false, true, false, true]⟩),
  (⟨true, [false, false, true, true, true]⟩, ⟨true, [true, false, true, true, false]⟩),
  (⟨true, [true, true, false, false, false]⟩, ⟨true, [false, false, false, false, false]⟩),
  (⟨true, [true, true, false, false, false]⟩, ⟨true, [false, false, false, true, true]⟩),
  (⟨true, [true, true, false, false, false]⟩, ⟨true, [false, false, true, false, true]⟩),
  (⟨true, [true, true, false, false, false]⟩, ⟨true, [false, false, true, true, false]⟩),
  (⟨true, [true, true, true, true, true]⟩, ⟨true, [false, true, false, false, true]⟩),
  (⟨true, [true, true, true, true, true]⟩, ⟨true, [false, true, false, true, false]⟩),
  (⟨true, [true, true, true, true, true]⟩, ⟨true, [false, true, true, false, false]⟩),
  (⟨true, [true, true, true, true, true]⟩, ⟨true, [false, true, true, true, true]⟩)]

def inV129630 (β β' : CL) : Bool := Vlist.any (fun p => beqCL p.1 β && beqCL p.2 β')

theorem vtor129630 : ∀ s t : Bool, inV129630 (tcA P129630 td129630 s t) (tcB P129630 td129630 s t) = true
  | false, false => rfl
  | true, false => rfl
  | false, true => rfl
  | true, true => rfl

def invChk (c c' : CL) : Bool :=
  allCL 5 (fun β => allCL 5 (fun β' => beqB (inV129630 (cxor β c) (cxor β' c')) (inV129630 β β')))

theorem inv_of_chk (c c' : CL) (h : invChk c c' = true) :
    ∀ β β' : CL, WF P129630 β → WF P129630 β' → inV129630 (cxor β c) (cxor β' c') = inV129630 β β' := fun β β' w w' =>
  beqB_eq _ _ (allCL_app P129630 _ (allCL_app P129630 _ h β w) β' w')

theorem ne_ofNat (k : Nat) : Int.ofNat (k + 1) ≠ 0 := fun h => Nat.noConfusion (Int.ofNat.inj h)

-- point 1: x = 144150
def tp1 : TP := ⟨PtCert.mkQ (144150) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (23938200) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨false, [true, true, false, false, false]⟩, ⟨false, [true, true, true, false, false]⟩⟩
theorem ok1 : TPok n129630 P129630 inV129630 tp1 :=
  ⟨onE_of_intZ 129630 _ _ rfl, nd_ofZ 129630 _ rfl rfl rfl,
   hc_of_intZ 129630 P129630 _ (PtCert.mkQ (155) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (22) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 2: x = -57600
def tp2 : TP := ⟨PtCert.mkQ (-57600) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (27871200) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨true, [false, false, false, false, false]⟩, ⟨true, [true, true, true, false, false]⟩⟩
theorem ok2 : TPok n129630 P129630 inV129630 tp2 :=
  ⟨onE_of_intZ 129630 _ _ rfl, nd_ofZ 129630 _ rfl rfl rfl,
   hc_of_intZ 129630 P129630 _ (PtCert.mkQ (240) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (79) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 3: x = 9527805
def tp3 : TP := ⟨PtCert.mkQ (9527805) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (-29406889575) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨false, [false, false, true, true, true]⟩, ⟨false, [false, true, false, false, true]⟩⟩
theorem ok3 : TPok n129630 P129630 inV129630 tp3 :=
  ⟨onE_of_intZ 129630 _ _ rfl, nd_ofZ 129630 _ rfl rfl rfl,
   hc_of_intZ 129630 P129630 _ (PtCert.mkQ (21) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (145) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

end TP129630

#print axioms TP129630.beqB_eq
#print axioms TP129630.vtor129630
#print axioms TP129630.inv_of_chk
#print axioms TP129630.ne_ofNat
#print axioms TP129630.ok1
#print axioms TP129630.ok2
#print axioms TP129630.ok3
