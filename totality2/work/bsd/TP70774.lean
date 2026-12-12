/-
  bsd/TP70774.lean — T39 (goal G289f-4h-5e2/5e3): the image V of E_70774 (32 classes: three Rank3Cert points and E[2])
  and five translation points away from E[2] whose first coordinates span all 32 sign/prime classes, with their
  certificates (points and square roots from tools/g289f4h_tp.py, a computation tool; everything is rechecked here by rfl).
    beqB, beqL, beqCL, inV70774    V-membership by Boolean comparison (no decidability instances)
    vtor70774                       the classes of E[2] lie in V
    tp1 … tp5, ok1 … ok5           the translation points and AssembleN.TPok for each
  Lean 4 core plus bsd/AssembleN, bsd/Tor70774, bsd/PtCertZ.
-/
import bsd.AssembleN
import bsd.Tor70774
import bsd.PtCertZ

set_option maxRecDepth 100000

namespace TP70774
open DetChain LibRing LibRat LibInt QModel QCls SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN
  QModelZ TorGen Tor70774 AssembleN PtCertZ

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
  (⟨false, [false, false, true]⟩, ⟨false, [false, false, false]⟩),
  (⟨false, [false, false, true]⟩, ⟨false, [false, false, true]⟩),
  (⟨false, [false, true, false]⟩, ⟨false, [true, true, false]⟩),
  (⟨false, [false, true, false]⟩, ⟨false, [true, true, true]⟩),
  (⟨false, [false, true, true]⟩, ⟨false, [true, true, false]⟩),
  (⟨false, [false, true, true]⟩, ⟨false, [true, true, true]⟩),
  (⟨false, [true, false, false]⟩, ⟨false, [false, true, false]⟩),
  (⟨false, [true, false, false]⟩, ⟨false, [false, true, true]⟩),
  (⟨false, [true, false, true]⟩, ⟨false, [false, true, false]⟩),
  (⟨false, [true, false, true]⟩, ⟨false, [false, true, true]⟩),
  (⟨false, [true, true, false]⟩, ⟨false, [true, false, false]⟩),
  (⟨false, [true, true, false]⟩, ⟨false, [true, false, true]⟩),
  (⟨false, [true, true, true]⟩, ⟨false, [true, false, false]⟩),
  (⟨false, [true, true, true]⟩, ⟨false, [true, false, true]⟩),
  (⟨true, [false, false, false]⟩, ⟨true, [true, true, false]⟩),
  (⟨true, [false, false, false]⟩, ⟨true, [true, true, true]⟩),
  (⟨true, [false, false, true]⟩, ⟨true, [true, true, false]⟩),
  (⟨true, [false, false, true]⟩, ⟨true, [true, true, true]⟩),
  (⟨true, [false, true, false]⟩, ⟨true, [false, false, false]⟩),
  (⟨true, [false, true, false]⟩, ⟨true, [false, false, true]⟩),
  (⟨true, [false, true, true]⟩, ⟨true, [false, false, false]⟩),
  (⟨true, [false, true, true]⟩, ⟨true, [false, false, true]⟩),
  (⟨true, [true, false, false]⟩, ⟨true, [true, false, false]⟩),
  (⟨true, [true, false, false]⟩, ⟨true, [true, false, true]⟩),
  (⟨true, [true, false, true]⟩, ⟨true, [true, false, false]⟩),
  (⟨true, [true, false, true]⟩, ⟨true, [true, false, true]⟩),
  (⟨true, [true, true, false]⟩, ⟨true, [false, true, false]⟩),
  (⟨true, [true, true, false]⟩, ⟨true, [false, true, true]⟩),
  (⟨true, [true, true, true]⟩, ⟨true, [false, true, false]⟩),
  (⟨true, [true, true, true]⟩, ⟨true, [false, true, true]⟩)]

def inV70774 (β β' : CL) : Bool := Vlist.any (fun p => beqCL p.1 β && beqCL p.2 β')

theorem vtor70774 : ∀ s t : Bool, inV70774 (tcA P70774 td70774 s t) (tcB P70774 td70774 s t) = true
  | false, false => rfl
  | true, false => rfl
  | false, true => rfl
  | true, true => rfl

def invChk (c c' : CL) : Bool :=
  allCL 3 (fun β => allCL 3 (fun β' => beqB (inV70774 (cxor β c) (cxor β' c')) (inV70774 β β')))

theorem inv_of_chk (c c' : CL) (h : invChk c c' = true) :
    ∀ β β' : CL, WF P70774 β → WF P70774 β' → inV70774 (cxor β c) (cxor β' c') = inV70774 β β' := fun β β' w w' =>
  beqB_eq _ _ (allCL_app P70774 _ (allCL_app P70774 _ h β w) β' w')

theorem ne_ofNat (k : Nat) : Int.ofNat (k + 1) ≠ 0 := fun h => Nat.noConfusion (Int.ofNat.inj h)

-- point 1: x = 176418
def tp1 : TP := ⟨PtCert.mkQ (176418) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (67875192) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨false, [true, false, false]⟩, ⟨false, [false, true, false]⟩⟩
theorem ok1 : TPok n70774 P70774 inV70774 tp1 :=
  ⟨onE_of_intZ 70774 _ _ rfl, nd_ofZ 70774 _ rfl rfl rfl,
   hc_of_intZ 70774 P70774 _ (PtCert.mkQ (297) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (98) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 2: x = -1768811/25
def tp2 : TP := ⟨PtCert.mkQ (-1768811) 25 (Nat.succ_pos 24) (-9) (636772) rfl, PtCert.mkQ (58079637) 125 (Nat.succ_pos 124) (-52) (24161129) rfl, ⟨true, [false, true, false]⟩, ⟨true, [false, false, false]⟩⟩
theorem ok2 : TPok n70774 P70774 inV70774 tp2 :=
  ⟨onE_of_intZ 70774 _ _ rfl, nd_ofZ 70774 _ rfl rfl rfl,
   hc_of_intZ 70774 P70774 _ (PtCert.mkQ (401) 5 (Nat.succ_pos 4) (1) (-80) rfl) (PtCert.mkQ (1881) 5 (Nat.succ_pos 4) (1) (-376) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 3: x = -20698178/729
def tp3 : TP := ⟨PtCert.mkQ (-20698178) 729 (Nat.succ_pos 728) (-16) (454281) rfl, PtCert.mkQ (215012673064) 19683 (Nat.succ_pos 19682) (6625) (-72370012653) rfl, ⟨true, [true, false, false]⟩, ⟨true, [true, false, true]⟩⟩
theorem ok3 : TPok n70774 P70774 inV70774 tp3 :=
  ⟨onE_of_intZ 70774 _ _ rfl, nd_ofZ 70774 _ rfl rfl rfl,
   hc_of_intZ 70774 P70774 _ (PtCert.mkQ (3217) 27 (Nat.succ_pos 26) (7) (-834) rfl) (PtCert.mkQ (106) 27 (Nat.succ_pos 26) (13) (-51) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 4: x = -315266/29241
def tp4 : TP := ⟨PtCert.mkQ (-315266) 29241 (Nat.succ_pos 29240) (-6613) (71299) rfl, PtCert.mkQ (-1161995712920) 5000211 (Nat.succ_pos 5000210) (2026826) (-471012747829) rfl, ⟨true, [true, false, true]⟩, ⟨true, [true, false, false]⟩⟩
theorem ok4 : TPok n70774 P70774 inV70774 tp4 :=
  ⟨onE_of_intZ 70774 _ _ rfl, nd_ofZ 70774 _ rfl rfl rfl,
   hc_of_intZ 70774 P70774 _ (PtCert.mkQ (7) 171 (Nat.succ_pos 170) (49) (-2) rfl) (PtCert.mkQ (32170) 171 (Nat.succ_pos 170) (70) (-13169) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

end TP70774

#print axioms TP70774.beqB_eq
#print axioms TP70774.vtor70774
#print axioms TP70774.inv_of_chk
#print axioms TP70774.ne_ofNat
#print axioms TP70774.ok1
#print axioms TP70774.ok2
#print axioms TP70774.ok3
#print axioms TP70774.ok4
