/-
  bsd/TP47094.lean — T39 (goal G289f-4h-5e2/5e3): the image V of E_47094 (32 classes: three Rank3Cert points and E[2])
  and five translation points away from E[2] whose first coordinates span all 32 sign/prime classes, with their
  certificates (points and square roots from tools/g289f4h_tp.py, a computation tool; everything is rechecked here by rfl).
    beqB, beqL, beqCL, inV47094    V-membership by Boolean comparison (no decidability instances)
    vtor47094                       the classes of E[2] lie in V
    tp1 … tp5, ok1 … ok5           the translation points and AssembleN.TPok for each
  Lean 4 core plus bsd/AssembleN, bsd/Tor47094, bsd/PtCertZ.
-/
import bsd.AssembleN
import bsd.Tor47094
import bsd.PtCertZ

set_option maxRecDepth 100000

namespace TP47094
open DetChain LibRing LibRat LibInt QModel QCls SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN
  QModelZ TorGen Tor47094 AssembleN PtCertZ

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
  (⟨false, [false, false, false, true]⟩, ⟨false, [true, true, true, false]⟩),
  (⟨false, [false, false, true, false]⟩, ⟨false, [true, true, true, false]⟩),
  (⟨false, [false, false, true, true]⟩, ⟨false, [false, false, false, false]⟩),
  (⟨false, [false, true, false, false]⟩, ⟨false, [true, true, false, false]⟩),
  (⟨false, [false, true, false, true]⟩, ⟨false, [false, false, true, false]⟩),
  (⟨false, [false, true, true, false]⟩, ⟨false, [false, false, true, false]⟩),
  (⟨false, [false, true, true, true]⟩, ⟨false, [true, true, false, false]⟩),
  (⟨false, [true, false, false, false]⟩, ⟨false, [false, true, false, false]⟩),
  (⟨false, [true, false, false, true]⟩, ⟨false, [true, false, true, false]⟩),
  (⟨false, [true, false, true, false]⟩, ⟨false, [true, false, true, false]⟩),
  (⟨false, [true, false, true, true]⟩, ⟨false, [false, true, false, false]⟩),
  (⟨false, [true, true, false, false]⟩, ⟨false, [true, false, false, false]⟩),
  (⟨false, [true, true, false, true]⟩, ⟨false, [false, true, true, false]⟩),
  (⟨false, [true, true, true, false]⟩, ⟨false, [false, true, true, false]⟩),
  (⟨false, [true, true, true, true]⟩, ⟨false, [true, false, false, false]⟩),
  (⟨true, [false, false, false, false]⟩, ⟨true, [true, true, true, true]⟩),
  (⟨true, [false, false, false, true]⟩, ⟨true, [false, false, false, true]⟩),
  (⟨true, [false, false, true, false]⟩, ⟨true, [false, false, false, true]⟩),
  (⟨true, [false, false, true, true]⟩, ⟨true, [true, true, true, true]⟩),
  (⟨true, [false, true, false, false]⟩, ⟨true, [false, false, true, true]⟩),
  (⟨true, [false, true, false, true]⟩, ⟨true, [true, true, false, true]⟩),
  (⟨true, [false, true, true, false]⟩, ⟨true, [true, true, false, true]⟩),
  (⟨true, [false, true, true, true]⟩, ⟨true, [false, false, true, true]⟩),
  (⟨true, [true, false, false, false]⟩, ⟨true, [true, false, true, true]⟩),
  (⟨true, [true, false, false, true]⟩, ⟨true, [false, true, false, true]⟩),
  (⟨true, [true, false, true, false]⟩, ⟨true, [false, true, false, true]⟩),
  (⟨true, [true, false, true, true]⟩, ⟨true, [true, false, true, true]⟩),
  (⟨true, [true, true, false, false]⟩, ⟨true, [false, true, true, true]⟩),
  (⟨true, [true, true, false, true]⟩, ⟨true, [true, false, false, true]⟩),
  (⟨true, [true, true, true, false]⟩, ⟨true, [true, false, false, true]⟩),
  (⟨true, [true, true, true, true]⟩, ⟨true, [false, true, true, true]⟩)]

def inV47094 (β β' : CL) : Bool := Vlist.any (fun p => beqCL p.1 β && beqCL p.2 β')

theorem vtor47094 : ∀ s t : Bool, inV47094 (tcA P47094 td47094 s t) (tcB P47094 td47094 s t) = true
  | false, false => rfl
  | true, false => rfl
  | false, true => rfl
  | true, true => rfl

def invChk (c c' : CL) : Bool :=
  allCL 4 (fun β => allCL 4 (fun β' => beqB (inV47094 (cxor β c) (cxor β' c')) (inV47094 β β')))

theorem inv_of_chk (c c' : CL) (h : invChk c c' = true) :
    ∀ β β' : CL, WF P47094 β → WF P47094 β' → inV47094 (cxor β c) (cxor β' c') = inV47094 β β' := fun β β' w w' =>
  beqB_eq _ _ (allCL_app P47094 _ (allCL_app P47094 _ h β w) β' w')

theorem ne_ofNat (k : Nat) : Int.ofNat (k + 1) ≠ 0 := fun h => Nat.noConfusion (Int.ofNat.inj h)

-- point 1: x = 61206
def tp1 : TP := ⟨PtCert.mkQ (61206) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (9671760) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨false, [true, true, false, false]⟩, ⟨false, [true, false, false, false]⟩⟩
theorem ok1 : TPok n47094 P47094 inV47094 tp1 :=
  ⟨onE_of_intZ 47094 _ _ rfl, nd_ofZ 47094 _ rfl rfl rfl,
   hc_of_intZ 47094 P47094 _ (PtCert.mkQ (101) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (84) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 2: x = 80802
def tp2 : TP := ⟨PtCert.mkQ (80802) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (18664056) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨false, [true, false, false, false]⟩, ⟨false, [false, true, false, false]⟩⟩
theorem ok2 : TPok n47094 P47094 inV47094 tp2 :=
  ⟨onE_of_intZ 47094 _ _ rfl, nd_ofZ 47094 _ rfl rfl rfl,
   hc_of_intZ 47094 P47094 _ (PtCert.mkQ (201) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (106) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 3: x = 118581
def tp3 : TP := ⟨PtCert.mkQ (118581) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (37475685) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨false, [false, true, true, false]⟩, ⟨false, [false, false, true, false]⟩⟩
theorem ok3 : TPok n47094 P47094 inV47094 tp3 :=
  ⟨onE_of_intZ 47094 _ _ rfl, nd_ofZ 47094 _ rfl rfl rfl,
   hc_of_intZ 47094 P47094 _ (PtCert.mkQ (29) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (39) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 4: x = -508014/25
def tp4 : TP := ⟨PtCert.mkQ (-508014) 25 (Nat.succ_pos 24) (9) (-182885) rfl, PtCert.mkQ (-757019016) 125 (Nat.succ_pos 124) (-39) (236189933) rfl, ⟨true, [true, false, false, true]⟩, ⟨true, [false, true, false, true]⟩⟩
theorem ok4 : TPok n47094 P47094 inV47094 tp4 :=
  ⟨onE_of_intZ 47094 _ _ rfl, nd_ofZ 47094 _ rfl rfl rfl,
   hc_of_intZ 47094 P47094 _ (PtCert.mkQ (39) 5 (Nat.succ_pos 4) (-1) (8) rfl) (PtCert.mkQ (58) 5 (Nat.succ_pos 4) (2) (-23) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 5: x = 18445150/169
def tp5 : TP := ⟨PtCert.mkQ (18445150) 169 (Nat.succ_pos 168) (-10) (1091429) rfl, PtCert.mkQ (-71463889160) 2197 (Nat.succ_pos 2196) (-1091) (35487985013) rfl, ⟨false, [true, false, false, true]⟩, ⟨false, [true, false, true, false]⟩⟩
theorem ok5 : TPok n47094 P47094 inV47094 tp5 :=
  ⟨onE_of_intZ 47094 _ _ rfl, nd_ofZ 47094 _ rfl rfl rfl,
   hc_of_intZ 47094 P47094 _ (PtCert.mkQ (235) 13 (Nat.succ_pos 12) (1) (-18) rfl) (PtCert.mkQ (334) 13 (Nat.succ_pos 12) (3) (-77) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

end TP47094

#print axioms TP47094.beqB_eq
#print axioms TP47094.vtor47094
#print axioms TP47094.inv_of_chk
#print axioms TP47094.ne_ofNat
#print axioms TP47094.ok1
#print axioms TP47094.ok2
#print axioms TP47094.ok3
#print axioms TP47094.ok4
#print axioms TP47094.ok5
