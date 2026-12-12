/-
  bsd/TP11005.lean — T39 (goal G289f-4h-5e2/5e3): the image V of E_11005 (32 classes: three Rank3Cert points and E[2])
  and five translation points away from E[2] whose first coordinates span all 32 sign/prime classes, with their
  certificates (points and square roots from tools/g289f4h_tp.py, a computation tool; everything is rechecked here by rfl).
    beqB, beqL, beqCL, inV11005    V-membership by Boolean comparison (no decidability instances)
    vtor11005                       the classes of E[2] lie in V
    tp1 … tp5, ok1 … ok5           the translation points and AssembleN.TPok for each
  Lean 4 core plus bsd/AssembleN, bsd/Tor11005, bsd/PtCertZ.
-/
import bsd.AssembleN
import bsd.Tor11005
import bsd.PtCertZ

set_option maxRecDepth 100000

namespace TP11005
open DetChain LibRing LibRat LibInt QModel QCls SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN
  QModelZ TorGen Tor11005 AssembleN PtCertZ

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
  (⟨false, [false, false, false, true]⟩, ⟨false, [false, false, false, true]⟩),
  (⟨false, [false, false, false, true]⟩, ⟨false, [false, true, false, true]⟩),
  (⟨false, [false, false, true, false]⟩, ⟨false, [false, false, false, true]⟩),
  (⟨false, [false, false, true, false]⟩, ⟨false, [false, true, false, true]⟩),
  (⟨false, [false, false, true, true]⟩, ⟨false, [false, false, false, false]⟩),
  (⟨false, [false, false, true, true]⟩, ⟨false, [false, true, false, false]⟩),
  (⟨false, [false, true, false, false]⟩, ⟨false, [true, false, false, false]⟩),
  (⟨false, [false, true, false, false]⟩, ⟨false, [true, true, false, false]⟩),
  (⟨false, [false, true, false, true]⟩, ⟨false, [true, false, false, true]⟩),
  (⟨false, [false, true, false, true]⟩, ⟨false, [true, true, false, true]⟩),
  (⟨false, [false, true, true, false]⟩, ⟨false, [true, false, false, true]⟩),
  (⟨false, [false, true, true, false]⟩, ⟨false, [true, true, false, true]⟩),
  (⟨false, [false, true, true, true]⟩, ⟨false, [true, false, false, false]⟩),
  (⟨false, [false, true, true, true]⟩, ⟨false, [true, true, false, false]⟩),
  (⟨true, [false, false, false, false]⟩, ⟨true, [false, false, true, true]⟩),
  (⟨true, [false, false, false, false]⟩, ⟨true, [false, true, true, true]⟩),
  (⟨true, [false, false, false, true]⟩, ⟨true, [false, false, true, false]⟩),
  (⟨true, [false, false, false, true]⟩, ⟨true, [false, true, true, false]⟩),
  (⟨true, [false, false, true, false]⟩, ⟨true, [false, false, true, false]⟩),
  (⟨true, [false, false, true, false]⟩, ⟨true, [false, true, true, false]⟩),
  (⟨true, [false, false, true, true]⟩, ⟨true, [false, false, true, true]⟩),
  (⟨true, [false, false, true, true]⟩, ⟨true, [false, true, true, true]⟩),
  (⟨true, [false, true, false, false]⟩, ⟨true, [true, false, true, true]⟩),
  (⟨true, [false, true, false, false]⟩, ⟨true, [true, true, true, true]⟩),
  (⟨true, [false, true, false, true]⟩, ⟨true, [true, false, true, false]⟩),
  (⟨true, [false, true, false, true]⟩, ⟨true, [true, true, true, false]⟩),
  (⟨true, [false, true, true, false]⟩, ⟨true, [true, false, true, false]⟩),
  (⟨true, [false, true, true, false]⟩, ⟨true, [true, true, true, false]⟩),
  (⟨true, [false, true, true, true]⟩, ⟨true, [true, false, true, true]⟩),
  (⟨true, [false, true, true, true]⟩, ⟨true, [true, true, true, true]⟩)]

def inV11005 (β β' : CL) : Bool := Vlist.any (fun p => beqCL p.1 β && beqCL p.2 β')

theorem vtor11005 : ∀ s t : Bool, inV11005 (tcA P11005 td11005 s t) (tcB P11005 td11005 s t) = true
  | false, false => rfl
  | true, false => rfl
  | false, true => rfl
  | true, true => rfl

def invChk (c c' : CL) : Bool :=
  allCL 4 (fun β => allCL 4 (fun β' => beqB (inV11005 (cxor β c) (cxor β' c')) (inV11005 β β')))

theorem inv_of_chk (c c' : CL) (h : invChk c c' = true) :
    ∀ β β' : CL, WF P11005 β → WF P11005 β' → inV11005 (cxor β c) (cxor β' c') = inV11005 β β' := fun β β' w w' =>
  beqB_eq _ _ (allCL_app P11005 _ (allCL_app P11005 _ h β w) β' w')

theorem ne_ofNat (k : Nat) : Int.ofNat (k + 1) ≠ 0 := fun h => Nat.noConfusion (Int.ofNat.inj h)

-- point 1: x = 11045
def tp1 : TP := ⟨PtCert.mkQ (11045) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (98700) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨false, [false, true, false, false]⟩, ⟨false, [true, true, false, false]⟩⟩
theorem ok1 : TPok n11005 P11005 inV11005 tp1 :=
  ⟨onE_of_intZ 11005 _ _ rfl, nd_ofZ 11005 _ rfl rfl rfl,
   hc_of_intZ 11005 P11005 _ (PtCert.mkQ (47) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (2) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 2: x = 625084
def tp2 : TP := ⟨PtCert.mkQ (625084) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (494128902) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨false, [false, false, true, false]⟩, ⟨false, [false, false, false, true]⟩⟩
theorem ok2 : TPok n11005 P11005 inV11005 tp2 :=
  ⟨onE_of_intZ 11005 _ _ rfl, nd_ofZ 11005 _ rfl rfl rfl,
   hc_of_intZ 11005 P11005 _ (PtCert.mkQ (142) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (93) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 3: x = -775/4
def tp3 : TP := ⟨PtCert.mkQ (-775) 4 (Nat.succ_pos 3) (-1) (194) rfl, PtCert.mkQ (1225275) 8 (Nat.succ_pos 7) (3) (-459478) rfl, ⟨true, [false, false, true, false]⟩, ⟨true, [false, true, true, false]⟩⟩
theorem ok3 : TPok n11005 P11005 inV11005 tp3 :=
  ⟨onE_of_intZ 11005 _ _ rfl, nd_ofZ 11005 _ rfl rfl rfl,
   hc_of_intZ 11005 P11005 _ (PtCert.mkQ (5) 2 (Nat.succ_pos 1) (1) (-2) rfl) (PtCert.mkQ (17) 2 (Nat.succ_pos 1) (1) (-8) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 4: x = 102595/9
def tp4 : TP := ⟨PtCert.mkQ (102595) 9 (Nat.succ_pos 8) (-2) (22799) rfl, PtCert.mkQ (-8569700) 27 (Nat.succ_pos 26) (-10) (3173963) rfl, ⟨false, [false, true, false, true]⟩, ⟨false, [true, false, false, true]⟩⟩
theorem ok4 : TPok n11005 P11005 inV11005 tp4 :=
  ⟨onE_of_intZ 11005 _ _ rfl, nd_ofZ 11005 _ rfl rfl rfl,
   hc_of_intZ 11005 P11005 _ (PtCert.mkQ (17) 3 (Nat.succ_pos 2) (-1) (6) rfl) (PtCert.mkQ (5) 3 (Nat.succ_pos 2) (-1) (2) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

end TP11005

#print axioms TP11005.beqB_eq
#print axioms TP11005.vtor11005
#print axioms TP11005.inv_of_chk
#print axioms TP11005.ne_ofNat
#print axioms TP11005.ok1
#print axioms TP11005.ok2
#print axioms TP11005.ok3
#print axioms TP11005.ok4
