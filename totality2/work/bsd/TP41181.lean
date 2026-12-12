/-
  bsd/TP41181.lean — T39 (goal G289f-4h-5e2/5e3): the image V of E_41181 (32 classes: three Rank3Cert points and E[2])
  and five translation points away from E[2] whose first coordinates span all 32 sign/prime classes, with their
  certificates (points and square roots from tools/g289f4h_tp.py, a computation tool; everything is rechecked here by rfl).
    beqB, beqL, beqCL, inV41181    V-membership by Boolean comparison (no decidability instances)
    vtor41181                       the classes of E[2] lie in V
    tp1 … tp5, ok1 … ok5           the translation points and AssembleN.TPok for each
  Lean 4 core plus bsd/AssembleN, bsd/Tor41181, bsd/PtCertZ.
-/
import bsd.AssembleN
import bsd.Tor41181
import bsd.PtCertZ

set_option maxRecDepth 100000

namespace TP41181
open DetChain LibRing LibRat LibInt QModel QCls SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN
  QModelZ TorGen Tor41181 AssembleN PtCertZ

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
  (⟨false, [false, false, false, false, false]⟩, ⟨false, [false, false, false, true, false]⟩),
  (⟨false, [false, false, false, true, false]⟩, ⟨false, [true, false, false, false, true]⟩),
  (⟨false, [false, false, false, true, false]⟩, ⟨false, [true, false, false, true, true]⟩),
  (⟨false, [false, false, true, false, false]⟩, ⟨false, [false, false, true, false, false]⟩),
  (⟨false, [false, false, true, false, false]⟩, ⟨false, [false, false, true, true, false]⟩),
  (⟨false, [false, false, true, true, false]⟩, ⟨false, [true, false, true, false, true]⟩),
  (⟨false, [false, false, true, true, false]⟩, ⟨false, [true, false, true, true, true]⟩),
  (⟨false, [false, true, false, false, true]⟩, ⟨false, [false, false, true, false, true]⟩),
  (⟨false, [false, true, false, false, true]⟩, ⟨false, [false, false, true, true, true]⟩),
  (⟨false, [false, true, false, true, true]⟩, ⟨false, [true, false, true, false, false]⟩),
  (⟨false, [false, true, false, true, true]⟩, ⟨false, [true, false, true, true, false]⟩),
  (⟨false, [false, true, true, false, true]⟩, ⟨false, [false, false, false, false, true]⟩),
  (⟨false, [false, true, true, false, true]⟩, ⟨false, [false, false, false, true, true]⟩),
  (⟨false, [false, true, true, true, true]⟩, ⟨false, [true, false, false, false, false]⟩),
  (⟨false, [false, true, true, true, true]⟩, ⟨false, [true, false, false, true, false]⟩),
  (⟨true, [false, false, false, false, false]⟩, ⟨true, [false, true, true, false, true]⟩),
  (⟨true, [false, false, false, false, false]⟩, ⟨true, [false, true, true, true, true]⟩),
  (⟨true, [false, false, false, true, false]⟩, ⟨true, [true, true, true, false, false]⟩),
  (⟨true, [false, false, false, true, false]⟩, ⟨true, [true, true, true, true, false]⟩),
  (⟨true, [false, false, true, false, false]⟩, ⟨true, [false, true, false, false, true]⟩),
  (⟨true, [false, false, true, false, false]⟩, ⟨true, [false, true, false, true, true]⟩),
  (⟨true, [false, false, true, true, false]⟩, ⟨true, [true, true, false, false, false]⟩),
  (⟨true, [false, false, true, true, false]⟩, ⟨true, [true, true, false, true, false]⟩),
  (⟨true, [false, true, false, false, true]⟩, ⟨true, [false, true, false, false, false]⟩),
  (⟨true, [false, true, false, false, true]⟩, ⟨true, [false, true, false, true, false]⟩),
  (⟨true, [false, true, false, true, true]⟩, ⟨true, [true, true, false, false, true]⟩),
  (⟨true, [false, true, false, true, true]⟩, ⟨true, [true, true, false, true, true]⟩),
  (⟨true, [false, true, true, false, true]⟩, ⟨true, [false, true, true, false, false]⟩),
  (⟨true, [false, true, true, false, true]⟩, ⟨true, [false, true, true, true, false]⟩),
  (⟨true, [false, true, true, true, true]⟩, ⟨true, [true, true, true, false, true]⟩),
  (⟨true, [false, true, true, true, true]⟩, ⟨true, [true, true, true, true, true]⟩)]

def inV41181 (β β' : CL) : Bool := Vlist.any (fun p => beqCL p.1 β && beqCL p.2 β')

theorem vtor41181 : ∀ s t : Bool, inV41181 (tcA P41181 td41181 s t) (tcB P41181 td41181 s t) = true
  | false, false => rfl
  | true, false => rfl
  | false, true => rfl
  | true, true => rfl

def invChk (c c' : CL) : Bool :=
  allCL 5 (fun β => allCL 5 (fun β' => beqB (inV41181 (cxor β c) (cxor β' c')) (inV41181 β β')))

theorem inv_of_chk (c c' : CL) (h : invChk c c' = true) :
    ∀ β β' : CL, WF P41181 β → WF P41181 β' → inV41181 (cxor β c) (cxor β' c') = inV41181 β β' := fun β β' w w' =>
  beqB_eq _ _ (allCL_app P41181 _ (allCL_app P41181 _ h β w) β' w')

theorem ne_ofNat (k : Nat) : Int.ofNat (k + 1) ≠ 0 := fun h => Nat.noConfusion (Int.ofNat.inj h)

-- point 1: x = -16317
def tp1 : TP := ⟨PtCert.mkQ (-16317) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (4829832) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨true, [false, false, false, true, false]⟩, ⟨true, [true, true, true, false, false]⟩⟩
theorem ok1 : TPok n41181 P41181 inV41181 tp1 :=
  ⟨onE_of_intZ 41181 _ _ rfl, nd_ofZ 41181 _ rfl rfl rfl,
   hc_of_intZ 41181 P41181 _ (PtCert.mkQ (21) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (37) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 2: x = 103933
def tp2 : TP := ⟨PtCert.mkQ (103933) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (30764168) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨false, [false, false, false, true, false]⟩, ⟨false, [true, false, false, true, true]⟩⟩
theorem ok2 : TPok n41181 P41181 inV41181 tp2 :=
  ⟨onE_of_intZ 41181 _ _ rfl, nd_ofZ 41181 _ rfl rfl rfl,
   hc_of_intZ 41181 P41181 _ (PtCert.mkQ (53) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (4) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 3: x = -17808
def tp3 : TP := ⟨PtCert.mkQ (-17808) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (-4955076) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨true, [false, true, true, false, true]⟩, ⟨true, [false, true, true, false, false]⟩⟩
theorem ok3 : TPok n41181 P41181 inV41181 tp3 :=
  ⟨onE_of_intZ 41181 _ _ rfl, nd_ofZ 41181 _ rfl rfl rfl,
   hc_of_intZ 41181 P41181 _ (PtCert.mkQ (4) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (53) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 4: x = 613312
def tp4 : TP := ⟨PtCert.mkQ (613312) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (479226664) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨false, [false, false, true, false, false]⟩, ⟨false, [false, false, true, true, false]⟩⟩
theorem ok4 : TPok n41181 P41181 inV41181 tp4 :=
  ⟨onE_of_intZ 41181 _ _ rfl, nd_ofZ 41181 _ rfl rfl rfl,
   hc_of_intZ 41181 P41181 _ (PtCert.mkQ (296) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (47) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

end TP41181

#print axioms TP41181.beqB_eq
#print axioms TP41181.vtor41181
#print axioms TP41181.inv_of_chk
#print axioms TP41181.ne_ofNat
#print axioms TP41181.ok1
#print axioms TP41181.ok2
#print axioms TP41181.ok3
#print axioms TP41181.ok4
