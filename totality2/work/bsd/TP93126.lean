/-
  bsd/TP93126.lean — T39 (goal G289f-4h-5e2/5e3): the image V of E_93126 (32 classes: three Rank3Cert points and E[2])
  and five translation points away from E[2] whose first coordinates span all 32 sign/prime classes, with their
  certificates (points and square roots from tools/g289f4h_tp.py, a computation tool; everything is rechecked here by rfl).
    beqB, beqL, beqCL, inV93126    V-membership by Boolean comparison (no decidability instances)
    vtor93126                       the classes of E[2] lie in V
    tp1 … tp5, ok1 … ok5           the translation points and AssembleN.TPok for each
  Lean 4 core plus bsd/AssembleN, bsd/Tor93126, bsd/PtCertZ.
-/
import bsd.AssembleN
import bsd.Tor93126
import bsd.PtCertZ

set_option maxRecDepth 100000

namespace TP93126
open DetChain LibRing LibRat LibInt QModel QCls SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN
  QModelZ TorGen Tor93126 AssembleN PtCertZ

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
  (⟨false, [false, false, false, false, true]⟩, ⟨false, [true, true, true, false, true]⟩),
  (⟨false, [false, false, false, true, false]⟩, ⟨false, [false, true, true, false, false]⟩),
  (⟨false, [false, false, false, true, true]⟩, ⟨false, [true, false, false, false, true]⟩),
  (⟨false, [false, true, true, false, false]⟩, ⟨false, [false, true, true, true, false]⟩),
  (⟨false, [false, true, true, false, true]⟩, ⟨false, [true, false, false, true, true]⟩),
  (⟨false, [false, true, true, true, false]⟩, ⟨false, [false, false, false, true, false]⟩),
  (⟨false, [false, true, true, true, true]⟩, ⟨false, [true, true, true, true, true]⟩),
  (⟨false, [true, false, false, false, false]⟩, ⟨false, [false, true, true, true, true]⟩),
  (⟨false, [true, false, false, false, true]⟩, ⟨false, [true, false, false, true, false]⟩),
  (⟨false, [true, false, false, true, false]⟩, ⟨false, [false, false, false, true, true]⟩),
  (⟨false, [true, false, false, true, true]⟩, ⟨false, [true, true, true, true, false]⟩),
  (⟨false, [true, true, true, false, false]⟩, ⟨false, [false, false, false, false, true]⟩),
  (⟨false, [true, true, true, false, true]⟩, ⟨false, [true, true, true, false, false]⟩),
  (⟨false, [true, true, true, true, false]⟩, ⟨false, [false, true, true, false, true]⟩),
  (⟨false, [true, true, true, true, true]⟩, ⟨false, [true, false, false, false, false]⟩),
  (⟨true, [false, false, false, false, false]⟩, ⟨true, [true, true, true, true, true]⟩),
  (⟨true, [false, false, false, false, true]⟩, ⟨true, [false, false, false, true, false]⟩),
  (⟨true, [false, false, false, true, false]⟩, ⟨true, [true, false, false, true, true]⟩),
  (⟨true, [false, false, false, true, true]⟩, ⟨true, [false, true, true, true, false]⟩),
  (⟨true, [false, true, true, false, false]⟩, ⟨true, [true, false, false, false, true]⟩),
  (⟨true, [false, true, true, false, true]⟩, ⟨true, [false, true, true, false, false]⟩),
  (⟨true, [false, true, true, true, false]⟩, ⟨true, [true, true, true, false, true]⟩),
  (⟨true, [false, true, true, true, true]⟩, ⟨true, [false, false, false, false, false]⟩),
  (⟨true, [true, false, false, false, false]⟩, ⟨true, [true, false, false, false, false]⟩),
  (⟨true, [true, false, false, false, true]⟩, ⟨true, [false, true, true, false, true]⟩),
  (⟨true, [true, false, false, true, false]⟩, ⟨true, [true, true, true, false, false]⟩),
  (⟨true, [true, false, false, true, true]⟩, ⟨true, [false, false, false, false, true]⟩),
  (⟨true, [true, true, true, false, false]⟩, ⟨true, [true, true, true, true, false]⟩),
  (⟨true, [true, true, true, false, true]⟩, ⟨true, [false, false, false, true, true]⟩),
  (⟨true, [true, true, true, true, false]⟩, ⟨true, [true, false, false, true, false]⟩),
  (⟨true, [true, true, true, true, true]⟩, ⟨true, [false, true, true, true, true]⟩)]

def inV93126 (β β' : CL) : Bool := Vlist.any (fun p => beqCL p.1 β && beqCL p.2 β')

theorem vtor93126 : ∀ s t : Bool, inV93126 (tcA P93126 td93126 s t) (tcB P93126 td93126 s t) = true
  | false, false => rfl
  | true, false => rfl
  | false, true => rfl
  | true, true => rfl

def invChk (c c' : CL) : Bool :=
  allCL 5 (fun β => allCL 5 (fun β' => beqB (inV93126 (cxor β c) (cxor β' c')) (inV93126 β β')))

theorem inv_of_chk (c c' : CL) (h : invChk c c' = true) :
    ∀ β β' : CL, WF P93126 β → WF P93126 β' → inV93126 (cxor β c) (cxor β' c') = inV93126 β β' := fun β β' w w' =>
  beqB_eq _ _ (allCL_app P93126 _ (allCL_app P93126 _ h β w) β' w')

theorem ne_ofNat (k : Nat) : Int.ofNat (k + 1) ≠ 0 := fun h => Nat.noConfusion (Int.ofNat.inj h)

-- point 1: x = -1922
def tp1 : TP := ⟨PtCert.mkQ (-1922) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (4081832) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨true, [true, false, false, false, false]⟩, ⟨true, [true, false, false, false, false]⟩⟩
theorem ok1 : TPok n93126 P93126 inV93126 tp1 :=
  ⟨onE_of_intZ 93126 _ _ rfl, nd_ofZ 93126 _ rfl rfl rfl,
   hc_of_intZ 93126 P93126 _ (PtCert.mkQ (31) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (218) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 2: x = -23987
def tp2 : TP := ⟨PtCert.mkQ (-23987) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (13936447) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨true, [false, false, false, false, true]⟩, ⟨true, [false, false, false, true, false]⟩⟩
theorem ok2 : TPok n93126 P93126 inV93126 tp2 :=
  ⟨onE_of_intZ 93126 _ _ rfl, nd_ofZ 93126 _ rfl rfl rfl,
   hc_of_intZ 93126 P93126 _ (PtCert.mkQ (17) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (83) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 3: x = -19074
def tp3 : TP := ⟨PtCert.mkQ (-19074) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (12588840) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨true, [true, true, true, false, false]⟩, ⟨true, [true, true, true, true, false]⟩⟩
theorem ok3 : TPok n93126 P93126 inV93126 tp3 :=
  ⟨onE_of_intZ 93126 _ _ rfl, nd_ofZ 93126 _ rfl rfl rfl,
   hc_of_intZ 93126 P93126 _ (PtCert.mkQ (17) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (10) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 4: x = 361548
def tp4 : TP := ⟨PtCert.mkQ (361548) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (210059388) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨false, [false, false, false, false, true]⟩, ⟨false, [true, true, true, false, true]⟩⟩
theorem ok4 : TPok n93126 P93126 inV93126 tp4 :=
  ⟨onE_of_intZ 93126 _ _ rfl, nd_ofZ 93126 _ rfl rfl rfl,
   hc_of_intZ 93126 P93126 _ (PtCert.mkQ (66) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (7) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 5: x = -54978
def tp5 : TP := ⟨PtCert.mkQ (-54978) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (-17624376) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨true, [true, true, true, true, false]⟩, ⟨true, [true, false, false, true, false]⟩⟩
theorem ok5 : TPok n93126 P93126 inV93126 tp5 :=
  ⟨onE_of_intZ 93126 _ _ rfl, nd_ofZ 93126 _ rfl rfl rfl,
   hc_of_intZ 93126 P93126 _ (PtCert.mkQ (7) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (66) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

end TP93126

#print axioms TP93126.beqB_eq
#print axioms TP93126.vtor93126
#print axioms TP93126.inv_of_chk
#print axioms TP93126.ne_ofNat
#print axioms TP93126.ok1
#print axioms TP93126.ok2
#print axioms TP93126.ok3
#print axioms TP93126.ok4
#print axioms TP93126.ok5
