/-
  bsd/TP45118.lean — T39 (goal G289f-4h-5e2/5e3): the image V of E_45118 (32 classes: three Rank3Cert points and E[2])
  and five translation points away from E[2] whose first coordinates span all 32 sign/prime classes, with their
  certificates (points and square roots from tools/g289f4h_tp.py, a computation tool; everything is rechecked here by rfl).
    beqB, beqL, beqCL, inV45118    V-membership by Boolean comparison (no decidability instances)
    vtor45118                       the classes of E[2] lie in V
    tp1 … tp5, ok1 … ok5           the translation points and AssembleN.TPok for each
  Lean 4 core plus bsd/AssembleN, bsd/Tor45118, bsd/PtCertZ.
-/
import bsd.AssembleN
import bsd.Tor45118
import bsd.PtCertZ

set_option maxRecDepth 100000

namespace TP45118
open DetChain LibRing LibRat LibInt QModel QCls SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN
  QModelZ TorGen Tor45118 AssembleN PtCertZ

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
  (⟨false, [false, false, false]⟩, ⟨false, [false, true, false]⟩),
  (⟨false, [false, false, true]⟩, ⟨false, [true, false, false]⟩),
  (⟨false, [false, false, true]⟩, ⟨false, [true, true, false]⟩),
  (⟨false, [false, true, false]⟩, ⟨false, [false, false, false]⟩),
  (⟨false, [false, true, false]⟩, ⟨false, [false, true, false]⟩),
  (⟨false, [false, true, true]⟩, ⟨false, [true, false, false]⟩),
  (⟨false, [false, true, true]⟩, ⟨false, [true, true, false]⟩),
  (⟨false, [true, false, false]⟩, ⟨false, [false, false, false]⟩),
  (⟨false, [true, false, false]⟩, ⟨false, [false, true, false]⟩),
  (⟨false, [true, false, true]⟩, ⟨false, [true, false, false]⟩),
  (⟨false, [true, false, true]⟩, ⟨false, [true, true, false]⟩),
  (⟨false, [true, true, false]⟩, ⟨false, [false, false, false]⟩),
  (⟨false, [true, true, false]⟩, ⟨false, [false, true, false]⟩),
  (⟨false, [true, true, true]⟩, ⟨false, [true, false, false]⟩),
  (⟨false, [true, true, true]⟩, ⟨false, [true, true, false]⟩),
  (⟨true, [false, false, false]⟩, ⟨true, [true, false, true]⟩),
  (⟨true, [false, false, false]⟩, ⟨true, [true, true, true]⟩),
  (⟨true, [false, false, true]⟩, ⟨true, [false, false, true]⟩),
  (⟨true, [false, false, true]⟩, ⟨true, [false, true, true]⟩),
  (⟨true, [false, true, false]⟩, ⟨true, [true, false, true]⟩),
  (⟨true, [false, true, false]⟩, ⟨true, [true, true, true]⟩),
  (⟨true, [false, true, true]⟩, ⟨true, [false, false, true]⟩),
  (⟨true, [false, true, true]⟩, ⟨true, [false, true, true]⟩),
  (⟨true, [true, false, false]⟩, ⟨true, [true, false, true]⟩),
  (⟨true, [true, false, false]⟩, ⟨true, [true, true, true]⟩),
  (⟨true, [true, false, true]⟩, ⟨true, [false, false, true]⟩),
  (⟨true, [true, false, true]⟩, ⟨true, [false, true, true]⟩),
  (⟨true, [true, true, false]⟩, ⟨true, [true, false, true]⟩),
  (⟨true, [true, true, false]⟩, ⟨true, [true, true, true]⟩),
  (⟨true, [true, true, true]⟩, ⟨true, [false, false, true]⟩),
  (⟨true, [true, true, true]⟩, ⟨true, [false, true, true]⟩)]

def inV45118 (β β' : CL) : Bool := Vlist.any (fun p => beqCL p.1 β && beqCL p.2 β')

theorem vtor45118 : ∀ s t : Bool, inV45118 (tcA P45118 td45118 s t) (tcB P45118 td45118 s t) = true
  | false, false => rfl
  | true, false => rfl
  | false, true => rfl
  | true, true => rfl

def invChk (c c' : CL) : Bool :=
  allCL 3 (fun β => allCL 3 (fun β' => beqB (inV45118 (cxor β c) (cxor β' c')) (inV45118 β β')))

theorem inv_of_chk (c c' : CL) (h : invChk c c' = true) :
    ∀ β β' : CL, WF P45118 β → WF P45118 β' → inV45118 (cxor β c) (cxor β' c') = inV45118 β β' := fun β β' w w' =>
  beqB_eq _ _ (allCL_app P45118 _ (allCL_app P45118 _ h β w) β' w')

theorem ne_ofNat (k : Nat) : Int.ofNat (k + 1) ≠ 0 := fun h => Nat.noConfusion (Int.ofNat.inj h)

-- point 1: x = 46818
def tp1 : TP := ⟨PtCert.mkQ (46818) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (2705040) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨false, [true, false, false]⟩, ⟨false, [false, true, false]⟩⟩
theorem ok1 : TPok n45118 P45118 inV45118 tp1 :=
  ⟨onE_of_intZ 45118 _ _ rfl, nd_ofZ 45118 _ rfl rfl rfl,
   hc_of_intZ 45118 P45118 _ (PtCert.mkQ (153) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (10) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 2: x = -3521858/81
def tp2 : TP := ⟨PtCert.mkQ (-3521858) 81 (Nat.succ_pos 80) (11) (-478277) rfl, PtCert.mkQ (1831366160) 729 (Nat.succ_pos 728) (341) (-856647271) rfl, ⟨true, [true, false, false]⟩, ⟨true, [true, false, true]⟩⟩
theorem ok2 : TPok n45118 P45118 inV45118 tp2 :=
  ⟨onE_of_intZ 45118 _ _ rfl, nd_ofZ 45118 _ rfl rfl rfl,
   hc_of_intZ 45118 P45118 _ (PtCert.mkQ (1327) 9 (Nat.succ_pos 8) (-2) (295) rfl) (PtCert.mkQ (52) 9 (Nat.succ_pos 8) (4) (-23) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 3: x = 60999536/25
def tp3 : TP := ⟨PtCert.mkQ (60999536) 25 (Nat.succ_pos 24) (-9) (21959833) rfl, PtCert.mkQ (-476338338216) 125 (Nat.succ_pos 124) (11) (-41917773763) rfl, ⟨false, [false, true, true]⟩, ⟨false, [true, true, false]⟩⟩
theorem ok3 : TPok n45118 P45118 inV45118 tp3 :=
  ⟨onE_of_intZ 45118 _ _ rfl, nd_ofZ 45118 _ rfl rfl rfl,
   hc_of_intZ 45118 P45118 _ (PtCert.mkQ (52) 5 (Nat.succ_pos 4) (-2) (21) rfl) (PtCert.mkQ (1327) 5 (Nat.succ_pos 4) (-2) (531) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 4: x = 57492657/1024
def tp4 : TP := ⟨PtCert.mkQ (57492657) 1024 (Nat.succ_pos 1023) (81) (-4547759) rfl, PtCert.mkQ (259456170135) 32768 (Nat.succ_pos 32767) (1831) (-14497810288) rfl, ⟨false, [false, true, false]⟩, ⟨false, [false, true, false]⟩⟩
theorem ok4 : TPok n45118 P45118 inV45118 tp4 :=
  ⟨onE_of_intZ 45118 _ _ rfl, nd_ofZ 45118 _ rfl rfl rfl,
   hc_of_intZ 45118 P45118 _ (PtCert.mkQ (1839) 32 (Nat.succ_pos 31) (15) (-862) rfl) (PtCert.mkQ (815) 32 (Nat.succ_pos 31) (15) (-382) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

end TP45118

#print axioms TP45118.beqB_eq
#print axioms TP45118.vtor45118
#print axioms TP45118.inv_of_chk
#print axioms TP45118.ne_ofNat
#print axioms TP45118.ok1
#print axioms TP45118.ok2
#print axioms TP45118.ok3
#print axioms TP45118.ok4
