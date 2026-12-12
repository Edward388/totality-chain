/-
  bsd/TP88206.lean — T39 (goal G289f-4h-5e2/5e3): the image V of E_88206 (32 classes: three Rank3Cert points and E[2])
  and five translation points away from E[2] whose first coordinates span all 32 sign/prime classes, with their
  certificates (points and square roots from tools/g289f4h_tp.py, a computation tool; everything is rechecked here by rfl).
    beqB, beqL, beqCL, inV88206    V-membership by Boolean comparison (no decidability instances)
    vtor88206                       the classes of E[2] lie in V
    tp1 … tp5, ok1 … ok5           the translation points and AssembleN.TPok for each
  Lean 4 core plus bsd/AssembleN, bsd/Tor88206, bsd/PtCertZ.
-/
import bsd.AssembleN
import bsd.Tor88206
import bsd.PtCertZ

set_option maxRecDepth 100000

namespace TP88206
open DetChain LibRing LibRat LibInt QModel QCls SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN
  QModelZ TorGen Tor88206 AssembleN PtCertZ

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
  (⟨false, [false, true, false, false]⟩, ⟨false, [true, true, true, false]⟩),
  (⟨false, [false, true, false, false]⟩, ⟨false, [true, true, true, true]⟩),
  (⟨false, [false, true, false, true]⟩, ⟨false, [true, true, true, false]⟩),
  (⟨false, [false, true, false, true]⟩, ⟨false, [true, true, true, true]⟩),
  (⟨false, [true, false, true, false]⟩, ⟨false, [false, true, true, false]⟩),
  (⟨false, [true, false, true, false]⟩, ⟨false, [false, true, true, true]⟩),
  (⟨false, [true, false, true, true]⟩, ⟨false, [false, true, true, false]⟩),
  (⟨false, [true, false, true, true]⟩, ⟨false, [false, true, true, true]⟩),
  (⟨false, [true, true, true, false]⟩, ⟨false, [true, false, false, false]⟩),
  (⟨false, [true, true, true, false]⟩, ⟨false, [true, false, false, true]⟩),
  (⟨false, [true, true, true, true]⟩, ⟨false, [true, false, false, false]⟩),
  (⟨false, [true, true, true, true]⟩, ⟨false, [true, false, false, true]⟩),
  (⟨true, [false, false, false, false]⟩, ⟨true, [true, true, true, false]⟩),
  (⟨true, [false, false, false, false]⟩, ⟨true, [true, true, true, true]⟩),
  (⟨true, [false, false, false, true]⟩, ⟨true, [true, true, true, false]⟩),
  (⟨true, [false, false, false, true]⟩, ⟨true, [true, true, true, true]⟩),
  (⟨true, [false, true, false, false]⟩, ⟨true, [false, false, false, false]⟩),
  (⟨true, [false, true, false, false]⟩, ⟨true, [false, false, false, true]⟩),
  (⟨true, [false, true, false, true]⟩, ⟨true, [false, false, false, false]⟩),
  (⟨true, [false, true, false, true]⟩, ⟨true, [false, false, false, true]⟩),
  (⟨true, [true, false, true, false]⟩, ⟨true, [true, false, false, false]⟩),
  (⟨true, [true, false, true, false]⟩, ⟨true, [true, false, false, true]⟩),
  (⟨true, [true, false, true, true]⟩, ⟨true, [true, false, false, false]⟩),
  (⟨true, [true, false, true, true]⟩, ⟨true, [true, false, false, true]⟩),
  (⟨true, [true, true, true, false]⟩, ⟨true, [false, true, true, false]⟩),
  (⟨true, [true, true, true, false]⟩, ⟨true, [false, true, true, true]⟩),
  (⟨true, [true, true, true, true]⟩, ⟨true, [false, true, true, false]⟩),
  (⟨true, [true, true, true, true]⟩, ⟨true, [false, true, true, true]⟩)]

def inV88206 (β β' : CL) : Bool := Vlist.any (fun p => beqCL p.1 β && beqCL p.2 β')

theorem vtor88206 : ∀ s t : Bool, inV88206 (tcA P88206 td88206 s t) (tcB P88206 td88206 s t) = true
  | false, false => rfl
  | true, false => rfl
  | false, true => rfl
  | true, true => rfl

def invChk (c c' : CL) : Bool :=
  allCL 4 (fun β => allCL 4 (fun β' => beqB (inV88206 (cxor β c) (cxor β' c')) (inV88206 β β')))

theorem inv_of_chk (c c' : CL) (h : invChk c c' = true) :
    ∀ β β' : CL, WF P88206 β → WF P88206 β' → inV88206 (cxor β c) (cxor β' c') = inV88206 β β' := fun β β' w w' =>
  beqB_eq _ _ (allCL_app P88206 _ (allCL_app P88206 _ h β w) β' w')

theorem ne_ofNat (k : Nat) : Int.ofNat (k + 1) ≠ 0 := fun h => Nat.noConfusion (Int.ofNat.inj h)

-- point 1: x = -85683
def tp1 : TP := ⟨PtCert.mkQ (-85683) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (6131151) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨true, [false, true, false, false]⟩, ⟨true, [false, false, false, false]⟩⟩
theorem ok1 : TPok n88206 P88206 inV88206 tp1 :=
  ⟨onE_of_intZ 88206 _ _ rfl, nd_ofZ 88206 _ rfl rfl rfl,
   hc_of_intZ 88206 P88206 _ (PtCert.mkQ (169) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (417) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 2: x = -2143296/25
def tp2 : TP := ⟨PtCert.mkQ (-2143296) 25 (Nat.succ_pos 24) (6) (-514391) rfl, PtCert.mkQ (759262608) 125 (Nat.succ_pos 124) (22) (-133630219) rfl, ⟨true, [false, false, false, false]⟩, ⟨true, [true, true, true, false]⟩⟩
theorem ok2 : TPok n88206 P88206 inV88206 tp2 :=
  ⟨onE_of_intZ 88206 _ _ rfl, nd_ofZ 88206 _ rfl rfl rfl,
   hc_of_intZ 88206 P88206 _ (PtCert.mkQ (1464) 5 (Nat.succ_pos 4) (-1) (293) rfl) (PtCert.mkQ (109) 5 (Nat.succ_pos 4) (-1) (22) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 3: x = 11140225/64
def tp3 : TP := ⟨PtCert.mkQ (11140225) 64 (Nat.succ_pos 63) (1) (-174066) rfl, PtCert.mkQ (32055194305) 512 (Nat.succ_pos 511) (-191) (11958090063) rfl, ⟨false, [false, false, false, true]⟩, ⟨false, [false, false, false, true]⟩⟩
theorem ok3 : TPok n88206 P88206 inV88206 tp3 :=
  ⟨onE_of_intZ 88206 _ _ rfl, nd_ofZ 88206 _ rfl rfl rfl,
   hc_of_intZ 88206 P88206 _ (PtCert.mkQ (215) 8 (Nat.succ_pos 7) (-1) (27) rfl) (PtCert.mkQ (151) 8 (Nat.succ_pos 7) (-1) (19) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 4: x = -8345166/289
def tp4 : TP := ⟨PtCert.mkQ (-8345166) 289 (Nat.succ_pos 288) (-144) (4158145) rfl, PtCert.mkQ (-69582104640) 4913 (Nat.succ_pos 4912) (2306) (-32659542703) rfl, ⟨true, [true, true, true, false]⟩, ⟨true, [false, true, true, false]⟩⟩
theorem ok4 : TPok n88206 P88206 inV88206 tp4 :=
  ⟨onE_of_intZ 88206 _ _ rfl, nd_ofZ 88206 _ rfl rfl rfl,
   hc_of_intZ 88206 P88206 _ (PtCert.mkQ (151) 17 (Nat.succ_pos 16) (8) (-71) rfl) (PtCert.mkQ (430) 17 (Nat.succ_pos 16) (7) (-177) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

end TP88206

#print axioms TP88206.beqB_eq
#print axioms TP88206.vtor88206
#print axioms TP88206.inv_of_chk
#print axioms TP88206.ne_ofNat
#print axioms TP88206.ok1
#print axioms TP88206.ok2
#print axioms TP88206.ok3
#print axioms TP88206.ok4
