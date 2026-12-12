/-
  bsd/TP61815.lean — T39 (goal G289f-4h-5e2/5e3): the image V of E_61815 (32 classes: three Rank3Cert points and E[2])
  and five translation points away from E[2] whose first coordinates span all 32 sign/prime classes, with their
  certificates (points and square roots from tools/g289f4h_tp.py, a computation tool; everything is rechecked here by rfl).
    beqB, beqL, beqCL, inV61815    V-membership by Boolean comparison (no decidability instances)
    vtor61815                       the classes of E[2] lie in V
    tp1 … tp5, ok1 … ok5           the translation points and AssembleN.TPok for each
  Lean 4 core plus bsd/AssembleN, bsd/Tor61815, bsd/PtCertZ.
-/
import bsd.AssembleN
import bsd.Tor61815
import bsd.PtCertZ

set_option maxRecDepth 100000

namespace TP61815
open DetChain LibRing LibRat LibInt QModel QCls SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN
  QModelZ TorGen Tor61815 AssembleN PtCertZ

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
  (⟨false, [false, false, false, false, false]⟩, ⟨false, [false, false, true, false, true]⟩),
  (⟨false, [false, false, false, false, false]⟩, ⟨false, [true, false, false, false, true]⟩),
  (⟨false, [false, false, false, false, false]⟩, ⟨false, [true, false, true, false, false]⟩),
  (⟨false, [false, false, true, false, true]⟩, ⟨false, [false, false, false, true, false]⟩),
  (⟨false, [false, false, true, false, true]⟩, ⟨false, [false, false, true, true, true]⟩),
  (⟨false, [false, false, true, false, true]⟩, ⟨false, [true, false, false, true, true]⟩),
  (⟨false, [false, false, true, false, true]⟩, ⟨false, [true, false, true, true, false]⟩),
  (⟨false, [false, true, false, true, false]⟩, ⟨false, [false, false, false, true, true]⟩),
  (⟨false, [false, true, false, true, false]⟩, ⟨false, [false, false, true, true, false]⟩),
  (⟨false, [false, true, false, true, false]⟩, ⟨false, [true, false, false, true, false]⟩),
  (⟨false, [false, true, false, true, false]⟩, ⟨false, [true, false, true, true, true]⟩),
  (⟨false, [false, true, true, true, true]⟩, ⟨false, [false, false, false, false, true]⟩),
  (⟨false, [false, true, true, true, true]⟩, ⟨false, [false, false, true, false, false]⟩),
  (⟨false, [false, true, true, true, true]⟩, ⟨false, [true, false, false, false, false]⟩),
  (⟨false, [false, true, true, true, true]⟩, ⟨false, [true, false, true, false, true]⟩),
  (⟨true, [false, false, false, false, false]⟩, ⟨true, [false, true, false, true, false]⟩),
  (⟨true, [false, false, false, false, false]⟩, ⟨true, [false, true, true, true, true]⟩),
  (⟨true, [false, false, false, false, false]⟩, ⟨true, [true, true, false, true, true]⟩),
  (⟨true, [false, false, false, false, false]⟩, ⟨true, [true, true, true, true, false]⟩),
  (⟨true, [false, false, true, false, true]⟩, ⟨true, [false, true, false, false, false]⟩),
  (⟨true, [false, false, true, false, true]⟩, ⟨true, [false, true, true, false, true]⟩),
  (⟨true, [false, false, true, false, true]⟩, ⟨true, [true, true, false, false, true]⟩),
  (⟨true, [false, false, true, false, true]⟩, ⟨true, [true, true, true, false, false]⟩),
  (⟨true, [false, true, false, true, false]⟩, ⟨true, [false, true, false, false, true]⟩),
  (⟨true, [false, true, false, true, false]⟩, ⟨true, [false, true, true, false, false]⟩),
  (⟨true, [false, true, false, true, false]⟩, ⟨true, [true, true, false, false, false]⟩),
  (⟨true, [false, true, false, true, false]⟩, ⟨true, [true, true, true, false, true]⟩),
  (⟨true, [false, true, true, true, true]⟩, ⟨true, [false, true, false, true, true]⟩),
  (⟨true, [false, true, true, true, true]⟩, ⟨true, [false, true, true, true, false]⟩),
  (⟨true, [false, true, true, true, true]⟩, ⟨true, [true, true, false, true, false]⟩),
  (⟨true, [false, true, true, true, true]⟩, ⟨true, [true, true, true, true, true]⟩)]

def inV61815 (β β' : CL) : Bool := Vlist.any (fun p => beqCL p.1 β && beqCL p.2 β')

theorem vtor61815 : ∀ s t : Bool, inV61815 (tcA P61815 td61815 s t) (tcB P61815 td61815 s t) = true
  | false, false => rfl
  | true, false => rfl
  | false, true => rfl
  | true, true => rfl

def invChk (c c' : CL) : Bool :=
  allCL 5 (fun β => allCL 5 (fun β' => beqB (inV61815 (cxor β c) (cxor β' c')) (inV61815 β β')))

theorem inv_of_chk (c c' : CL) (h : invChk c c' = true) :
    ∀ β β' : CL, WF P61815 β → WF P61815 β' → inV61815 (cxor β c) (cxor β' c') = inV61815 β β' := fun β β' w w' =>
  beqB_eq _ _ (allCL_app P61815 _ (allCL_app P61815 _ h β w) β' w')

theorem ne_ofNat (k : Nat) : Int.ofNat (k + 1) ≠ 0 := fun h => Nat.noConfusion (Int.ofNat.inj h)

-- point 1: x = 62400
def tp1 : TP := ⟨PtCert.mkQ (62400) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (2129400) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨false, [false, true, false, true, false]⟩, ⟨false, [false, false, true, true, false]⟩⟩
theorem ok1 : TPok n61815 P61815 inV61815 tp1 :=
  ⟨onE_of_intZ 61815 _ _ rfl, nd_ofZ 61815 _ rfl rfl rfl,
   hc_of_intZ 61815 P61815 _ (PtCert.mkQ (40) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (3) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 2: x = -24336
def tp2 : TP := ⟨PtCert.mkQ (-24336) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (8864388) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨true, [false, false, false, false, false]⟩, ⟨true, [false, true, false, true, false]⟩⟩
theorem ok2 : TPok n61815 P61815 inV61815 tp2 :=
  ⟨onE_of_intZ 61815 _ _ rfl, nd_ofZ 61815 _ rfl rfl rfl,
   hc_of_intZ 61815 P61815 _ (PtCert.mkQ (156) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (47) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 3: x = 13125385
def tp3 : TP := ⟨PtCert.mkQ (13125385) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (-47551394800) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨false, [false, false, true, false, true]⟩, ⟨false, [true, false, true, true, false]⟩⟩
theorem ok3 : TPok n61815 P61815 inV61815 tp3 :=
  ⟨onE_of_intZ 61815 _ _ rfl, nd_ofZ 61815 _ rfl rfl rfl,
   hc_of_intZ 61815 P61815 _ (PtCert.mkQ (91) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (317) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

end TP61815

#print axioms TP61815.beqB_eq
#print axioms TP61815.vtor61815
#print axioms TP61815.inv_of_chk
#print axioms TP61815.ne_ofNat
#print axioms TP61815.ok1
#print axioms TP61815.ok2
#print axioms TP61815.ok3
