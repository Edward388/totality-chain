/-
  bsd/TP28221.lean — T39 (goal G289f-4h-5e2/5e3): the image V of E_28221 (32 classes: three Rank3Cert points and E[2])
  and five translation points away from E[2] whose first coordinates span all 32 sign/prime classes, with their
  certificates (points and square roots from tools/g289f4h_tp.py, a computation tool; everything is rechecked here by rfl).
    beqB, beqL, beqCL, inV28221    V-membership by Boolean comparison (no decidability instances)
    vtor28221                       the classes of E[2] lie in V
    tp1 … tp5, ok1 … ok5           the translation points and AssembleN.TPok for each
  Lean 4 core plus bsd/AssembleN, bsd/Tor28221, bsd/PtCertZ.
-/
import bsd.AssembleN
import bsd.Tor28221
import bsd.PtCertZ

set_option maxRecDepth 100000

namespace TP28221
open DetChain LibRing LibRat LibInt QModel QCls SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN
  QModelZ TorGen Tor28221 AssembleN PtCertZ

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
  (⟨false, [false, false, false, false]⟩, ⟨false, [false, false, false, true]⟩),
  (⟨false, [false, false, false, true]⟩, ⟨false, [false, false, false, false]⟩),
  (⟨false, [false, false, false, true]⟩, ⟨false, [false, false, false, true]⟩),
  (⟨false, [false, false, true, false]⟩, ⟨false, [false, true, false, false]⟩),
  (⟨false, [false, false, true, false]⟩, ⟨false, [false, true, false, true]⟩),
  (⟨false, [false, false, true, true]⟩, ⟨false, [false, true, false, false]⟩),
  (⟨false, [false, false, true, true]⟩, ⟨false, [false, true, false, true]⟩),
  (⟨false, [false, true, false, false]⟩, ⟨false, [true, true, false, false]⟩),
  (⟨false, [false, true, false, false]⟩, ⟨false, [true, true, false, true]⟩),
  (⟨false, [false, true, false, true]⟩, ⟨false, [true, true, false, false]⟩),
  (⟨false, [false, true, false, true]⟩, ⟨false, [true, true, false, true]⟩),
  (⟨false, [false, true, true, false]⟩, ⟨false, [true, false, false, false]⟩),
  (⟨false, [false, true, true, false]⟩, ⟨false, [true, false, false, true]⟩),
  (⟨false, [false, true, true, true]⟩, ⟨false, [true, false, false, false]⟩),
  (⟨false, [false, true, true, true]⟩, ⟨false, [true, false, false, true]⟩),
  (⟨true, [false, false, false, false]⟩, ⟨true, [false, true, true, false]⟩),
  (⟨true, [false, false, false, false]⟩, ⟨true, [false, true, true, true]⟩),
  (⟨true, [false, false, false, true]⟩, ⟨true, [false, true, true, false]⟩),
  (⟨true, [false, false, false, true]⟩, ⟨true, [false, true, true, true]⟩),
  (⟨true, [false, false, true, false]⟩, ⟨true, [false, false, true, false]⟩),
  (⟨true, [false, false, true, false]⟩, ⟨true, [false, false, true, true]⟩),
  (⟨true, [false, false, true, true]⟩, ⟨true, [false, false, true, false]⟩),
  (⟨true, [false, false, true, true]⟩, ⟨true, [false, false, true, true]⟩),
  (⟨true, [false, true, false, false]⟩, ⟨true, [true, false, true, false]⟩),
  (⟨true, [false, true, false, false]⟩, ⟨true, [true, false, true, true]⟩),
  (⟨true, [false, true, false, true]⟩, ⟨true, [true, false, true, false]⟩),
  (⟨true, [false, true, false, true]⟩, ⟨true, [true, false, true, true]⟩),
  (⟨true, [false, true, true, false]⟩, ⟨true, [true, true, true, false]⟩),
  (⟨true, [false, true, true, false]⟩, ⟨true, [true, true, true, true]⟩),
  (⟨true, [false, true, true, true]⟩, ⟨true, [true, true, true, false]⟩),
  (⟨true, [false, true, true, true]⟩, ⟨true, [true, true, true, true]⟩)]

def inV28221 (β β' : CL) : Bool := Vlist.any (fun p => beqCL p.1 β && beqCL p.2 β')

theorem vtor28221 : ∀ s t : Bool, inV28221 (tcA P28221 td28221 s t) (tcB P28221 td28221 s t) = true
  | false, false => rfl
  | true, false => rfl
  | false, true => rfl
  | true, true => rfl

def invChk (c c' : CL) : Bool :=
  allCL 4 (fun β => allCL 4 (fun β' => beqB (inV28221 (cxor β c) (cxor β' c')) (inV28221 β β')))

theorem inv_of_chk (c c' : CL) (h : invChk c c' = true) :
    ∀ β β' : CL, WF P28221 β → WF P28221 β' → inV28221 (cxor β c) (cxor β' c') = inV28221 β β' := fun β β' w w' =>
  beqB_eq _ _ (allCL_app P28221 _ (allCL_app P28221 _ h β w) β' w')

theorem ne_ofNat (k : Nat) : Int.ofNat (k + 1) ≠ 0 := fun h => Nat.noConfusion (Int.ofNat.inj h)

-- point 1: x = 28227
def tp1 : TP := ⟨PtCert.mkQ (28227) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (97776) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨false, [false, true, false, false]⟩, ⟨false, [true, true, false, false]⟩⟩
theorem ok1 : TPok n28221 P28221 inV28221 tp1 :=
  ⟨onE_of_intZ 28221 _ _ rfl, nd_ofZ 28221 _ rfl rfl rfl,
   hc_of_intZ 28221 P28221 _ (PtCert.mkQ (97) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (1) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 2: x = 29808
def tp2 : TP := ⟨PtCert.mkQ (29808) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (1656828) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨false, [false, false, true, false]⟩, ⟨false, [false, true, false, false]⟩⟩
theorem ok2 : TPok n28221 P28221 inV28221 tp2 :=
  ⟨onE_of_intZ 28221 _ _ rfl, nd_ofZ 28221 _ rfl rfl rfl,
   hc_of_intZ 28221 P28221 _ (PtCert.mkQ (36) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (23) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 3: x = 1031907
def tp3 : TP := ⟨PtCert.mkQ (1031907) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (-1047848184) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨false, [false, true, false, true]⟩, ⟨false, [true, true, false, false]⟩⟩
theorem ok3 : TPok n28221 P28221 inV28221 tp3 :=
  ⟨onE_of_intZ 28221 _ _ rfl, nd_ofZ 28221 _ rfl rfl rfl,
   hc_of_intZ 28221 P28221 _ (PtCert.mkQ (29) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (409) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 4: x = -3847463/144
def tp4 : TP := ⟨PtCert.mkQ (-3847463) 144 (Nat.succ_pos 143) (71) (-1897013) rfl, PtCert.mkQ (2566257821) 1728 (Nat.succ_pos 1727) (53) (-78710454) rfl, ⟨true, [false, false, true, false]⟩, ⟨true, [false, false, true, true]⟩⟩
theorem ok4 : TPok n28221 P28221 inV28221 tp4 :=
  ⟨onE_of_intZ 28221 _ _ rfl, nd_ofZ 28221 _ rfl rfl rfl,
   hc_of_intZ 28221 P28221 _ (PtCert.mkQ (409) 12 (Nat.succ_pos 11) (1) (-34) rfl) (PtCert.mkQ (29) 12 (Nat.succ_pos 11) (5) (-12) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

end TP28221

#print axioms TP28221.beqB_eq
#print axioms TP28221.vtor28221
#print axioms TP28221.inv_of_chk
#print axioms TP28221.ne_ofNat
#print axioms TP28221.ok1
#print axioms TP28221.ok2
#print axioms TP28221.ok3
#print axioms TP28221.ok4
