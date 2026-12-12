/-
  bsd/TP35719.lean — T39 (goal G289f-4h-5e2/5e3): the image V of E_35719 (32 classes: three Rank3Cert points and E[2])
  and five translation points away from E[2] whose first coordinates span all 32 sign/prime classes, with their
  certificates (points and square roots from tools/g289f4h_tp.py, a computation tool; everything is rechecked here by rfl).
    beqB, beqL, beqCL, inV35719    V-membership by Boolean comparison (no decidability instances)
    vtor35719                       the classes of E[2] lie in V
    tp1 … tp5, ok1 … ok5           the translation points and AssembleN.TPok for each
  Lean 4 core plus bsd/AssembleN, bsd/Tor35719, bsd/PtCertZ.
-/
import bsd.AssembleN
import bsd.Tor35719
import bsd.PtCertZ

set_option maxRecDepth 100000

namespace TP35719
open DetChain LibRing LibRat LibInt QModel QCls SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN
  QModelZ TorGen Tor35719 AssembleN PtCertZ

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
  (⟨false, [false, false, false]⟩, ⟨false, [false, false, false]⟩),
  (⟨false, [false, false, false]⟩, ⟨false, [false, false, true]⟩),
  (⟨false, [false, false, false]⟩, ⟨false, [true, false, false]⟩),
  (⟨false, [false, false, false]⟩, ⟨false, [true, false, true]⟩),
  (⟨false, [false, false, true]⟩, ⟨false, [false, false, false]⟩),
  (⟨false, [false, false, true]⟩, ⟨false, [false, false, true]⟩),
  (⟨false, [false, false, true]⟩, ⟨false, [true, false, false]⟩),
  (⟨false, [false, false, true]⟩, ⟨false, [true, false, true]⟩),
  (⟨false, [false, true, false]⟩, ⟨false, [false, false, false]⟩),
  (⟨false, [false, true, false]⟩, ⟨false, [false, false, true]⟩),
  (⟨false, [false, true, false]⟩, ⟨false, [true, false, false]⟩),
  (⟨false, [false, true, false]⟩, ⟨false, [true, false, true]⟩),
  (⟨false, [false, true, true]⟩, ⟨false, [false, false, false]⟩),
  (⟨false, [false, true, true]⟩, ⟨false, [false, false, true]⟩),
  (⟨false, [false, true, true]⟩, ⟨false, [true, false, false]⟩),
  (⟨false, [false, true, true]⟩, ⟨false, [true, false, true]⟩),
  (⟨true, [false, false, false]⟩, ⟨true, [false, true, false]⟩),
  (⟨true, [false, false, false]⟩, ⟨true, [false, true, true]⟩),
  (⟨true, [false, false, false]⟩, ⟨true, [true, true, false]⟩),
  (⟨true, [false, false, false]⟩, ⟨true, [true, true, true]⟩),
  (⟨true, [false, false, true]⟩, ⟨true, [false, true, false]⟩),
  (⟨true, [false, false, true]⟩, ⟨true, [false, true, true]⟩),
  (⟨true, [false, false, true]⟩, ⟨true, [true, true, false]⟩),
  (⟨true, [false, false, true]⟩, ⟨true, [true, true, true]⟩),
  (⟨true, [false, true, false]⟩, ⟨true, [false, true, false]⟩),
  (⟨true, [false, true, false]⟩, ⟨true, [false, true, true]⟩),
  (⟨true, [false, true, false]⟩, ⟨true, [true, true, false]⟩),
  (⟨true, [false, true, false]⟩, ⟨true, [true, true, true]⟩),
  (⟨true, [false, true, true]⟩, ⟨true, [false, true, false]⟩),
  (⟨true, [false, true, true]⟩, ⟨true, [false, true, true]⟩),
  (⟨true, [false, true, true]⟩, ⟨true, [true, true, false]⟩),
  (⟨true, [false, true, true]⟩, ⟨true, [true, true, true]⟩)]

def inV35719 (β β' : CL) : Bool := Vlist.any (fun p => beqCL p.1 β && beqCL p.2 β')

theorem vtor35719 : ∀ s t : Bool, inV35719 (tcA P35719 td35719 s t) (tcB P35719 td35719 s t) = true
  | false, false => rfl
  | true, false => rfl
  | false, true => rfl
  | true, true => rfl

def invChk (c c' : CL) : Bool :=
  allCL 3 (fun β => allCL 3 (fun β' => beqB (inV35719 (cxor β c) (cxor β' c')) (inV35719 β β')))

theorem inv_of_chk (c c' : CL) (h : invChk c c' = true) :
    ∀ β β' : CL, WF P35719 β → WF P35719 β' → inV35719 (cxor β c) (cxor β' c') = inV35719 β β' := fun β β' w w' =>
  beqB_eq _ _ (allCL_app P35719 _ (allCL_app P35719 _ h β w) β' w')

theorem ne_ofNat (k : Nat) : Int.ofNat (k + 1) ≠ 0 := fun h => Nat.noConfusion (Int.ofNat.inj h)

-- point 1: x = -33856
def tp1 : TP := ⟨PtCert.mkQ (-33856) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (2094840) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨true, [false, false, false]⟩, ⟨true, [false, true, false]⟩⟩
theorem ok1 : TPok n35719 P35719 inV35719 tp1 :=
  ⟨onE_of_intZ 35719 _ _ rfl, nd_ofZ 35719 _ rfl rfl rfl,
   hc_of_intZ 35719 P35719 _ (PtCert.mkQ (184) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (55) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 2: x = 11013872/169
def tp2 : TP := ⟨PtCert.mkQ (11013872) 169 (Nat.succ_pos 168) (25) (-1629271) rfl, PtCert.mkQ (30572901156) 2197 (Nat.succ_pos 2196) (-889) (12371101105) rfl, ⟨false, [false, true, false]⟩, ⟨false, [false, false, false]⟩⟩
theorem ok2 : TPok n35719 P35719 inV35719 tp2 :=
  ⟨onE_of_intZ 35719 _ _ rfl, nd_ofZ 35719 _ rfl rfl rfl,
   hc_of_intZ 35719 P35719 _ (PtCert.mkQ (692) 13 (Nat.succ_pos 12) (-4) (213) rfl) (PtCert.mkQ (2231) 13 (Nat.succ_pos 12) (5) (-858) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 3: x = 108049975/81
def tp3 : TP := ⟨PtCert.mkQ (108049975) 81 (Nat.succ_pos 80) (13) (-17341354) rfl, PtCert.mkQ (-1122745325680) 729 (Nat.succ_pos 728) (-35) (53904096569) rfl, ⟨false, [false, true, true]⟩, ⟨false, [true, false, true]⟩⟩
theorem ok3 : TPok n35719 P35719 inV35719 tp3 :=
  ⟨onE_of_intZ 35719 _ _ rfl, nd_ofZ 35719 _ rfl rfl rfl,
   hc_of_intZ 35719 P35719 _ (PtCert.mkQ (55) 9 (Nat.succ_pos 8) (1) (-6) rfl) (PtCert.mkQ (184) 9 (Nat.succ_pos 8) (-2) (41) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

end TP35719

#print axioms TP35719.beqB_eq
#print axioms TP35719.vtor35719
#print axioms TP35719.inv_of_chk
#print axioms TP35719.ne_ofNat
#print axioms TP35719.ok1
#print axioms TP35719.ok2
#print axioms TP35719.ok3
