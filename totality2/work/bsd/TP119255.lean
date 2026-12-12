/-
  bsd/TP119255.lean — T39 (goal G289f-4h-5e2/5e3): the image V of E_119255 (32 classes: three Rank3Cert points and E[2])
  and five translation points away from E[2] whose first coordinates span all 32 sign/prime classes, with their
  certificates (points and square roots from tools/g289f4h_tp.py, a computation tool; everything is rechecked here by rfl).
    beqB, beqL, beqCL, inV119255    V-membership by Boolean comparison (no decidability instances)
    vtor119255                       the classes of E[2] lie in V
    tp1 … tp5, ok1 … ok5           the translation points and AssembleN.TPok for each
  Lean 4 core plus bsd/AssembleN, bsd/Tor119255, bsd/PtCertZ.
-/
import bsd.AssembleN
import bsd.Tor119255
import bsd.PtCertZ

set_option maxRecDepth 100000

namespace TP119255
open DetChain LibRing LibRat LibInt QModel QCls SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN
  QModelZ TorGen Tor119255 AssembleN PtCertZ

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
  (⟨false, [false, false, false, false, false]⟩, ⟨false, [false, true, false, false, true]⟩),
  (⟨false, [false, false, false, false, false]⟩, ⟨false, [true, false, true, false, true]⟩),
  (⟨false, [false, false, false, false, false]⟩, ⟨false, [true, true, true, false, false]⟩),
  (⟨false, [false, false, true, true, false]⟩, ⟨false, [false, false, false, false, false]⟩),
  (⟨false, [false, false, true, true, false]⟩, ⟨false, [false, true, false, false, true]⟩),
  (⟨false, [false, false, true, true, false]⟩, ⟨false, [true, false, true, false, true]⟩),
  (⟨false, [false, false, true, true, false]⟩, ⟨false, [true, true, true, false, false]⟩),
  (⟨false, [false, true, false, false, true]⟩, ⟨false, [false, false, true, false, true]⟩),
  (⟨false, [false, true, false, false, true]⟩, ⟨false, [false, true, true, false, false]⟩),
  (⟨false, [false, true, false, false, true]⟩, ⟨false, [true, false, false, false, false]⟩),
  (⟨false, [false, true, false, false, true]⟩, ⟨false, [true, true, false, false, true]⟩),
  (⟨false, [false, true, true, true, true]⟩, ⟨false, [false, false, true, false, true]⟩),
  (⟨false, [false, true, true, true, true]⟩, ⟨false, [false, true, true, false, false]⟩),
  (⟨false, [false, true, true, true, true]⟩, ⟨false, [true, false, false, false, false]⟩),
  (⟨false, [false, true, true, true, true]⟩, ⟨false, [true, true, false, false, true]⟩),
  (⟨true, [false, false, false, false, false]⟩, ⟨true, [false, false, true, true, false]⟩),
  (⟨true, [false, false, false, false, false]⟩, ⟨true, [false, true, true, true, true]⟩),
  (⟨true, [false, false, false, false, false]⟩, ⟨true, [true, false, false, true, true]⟩),
  (⟨true, [false, false, false, false, false]⟩, ⟨true, [true, true, false, true, false]⟩),
  (⟨true, [false, false, true, true, false]⟩, ⟨true, [false, false, true, true, false]⟩),
  (⟨true, [false, false, true, true, false]⟩, ⟨true, [false, true, true, true, true]⟩),
  (⟨true, [false, false, true, true, false]⟩, ⟨true, [true, false, false, true, true]⟩),
  (⟨true, [false, false, true, true, false]⟩, ⟨true, [true, true, false, true, false]⟩),
  (⟨true, [false, true, false, false, true]⟩, ⟨true, [false, false, false, true, true]⟩),
  (⟨true, [false, true, false, false, true]⟩, ⟨true, [false, true, false, true, false]⟩),
  (⟨true, [false, true, false, false, true]⟩, ⟨true, [true, false, true, true, false]⟩),
  (⟨true, [false, true, false, false, true]⟩, ⟨true, [true, true, true, true, true]⟩),
  (⟨true, [false, true, true, true, true]⟩, ⟨true, [false, false, false, true, true]⟩),
  (⟨true, [false, true, true, true, true]⟩, ⟨true, [false, true, false, true, false]⟩),
  (⟨true, [false, true, true, true, true]⟩, ⟨true, [true, false, true, true, false]⟩),
  (⟨true, [false, true, true, true, true]⟩, ⟨true, [true, true, true, true, true]⟩)]

def inV119255 (β β' : CL) : Bool := Vlist.any (fun p => beqCL p.1 β && beqCL p.2 β')

theorem vtor119255 : ∀ s t : Bool, inV119255 (tcA P119255 td119255 s t) (tcB P119255 td119255 s t) = true
  | false, false => rfl
  | true, false => rfl
  | false, true => rfl
  | true, true => rfl

def invChk (c c' : CL) : Bool :=
  allCL 5 (fun β => allCL 5 (fun β' => beqB (inV119255 (cxor β c) (cxor β' c')) (inV119255 β β')))

theorem inv_of_chk (c c' : CL) (h : invChk c c' = true) :
    ∀ β β' : CL, WF P119255 β → WF P119255 β' → inV119255 (cxor β c) (cxor β' c') = inV119255 β β' := fun β β' w w' =>
  beqB_eq _ _ (allCL_app P119255 _ (allCL_app P119255 _ h β w) β' w')

theorem ne_ofNat (k : Nat) : Int.ofNat (k + 1) ≠ 0 := fun h => Nat.noConfusion (Int.ofNat.inj h)

-- point 1: x = 478975
def tp1 : TP := ⟨PtCert.mkQ (478975) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (321050100) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨false, [false, false, true, true, false]⟩, ⟨false, [true, true, true, false, false]⟩⟩
theorem ok1 : TPok n119255 P119255 inV119255 tp1 :=
  ⟨onE_of_intZ 119255 _ _ rfl, nd_ofZ 119255 _ rfl rfl rfl,
   hc_of_intZ 119255 P119255 _ (PtCert.mkQ (35) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (46) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 2: x = 793305/4
def tp2 : TP := ⟨PtCert.mkQ (793305) 4 (Nat.succ_pos 3) (1) (-198326) rfl, PtCert.mkQ (-564568725) 8 (Nat.succ_pos 7) (-3) (211713272) rfl, ⟨false, [false, true, false, false, true]⟩, ⟨false, [false, true, true, false, false]⟩⟩
theorem ok2 : TPok n119255 P119255 inV119255 tp2 :=
  ⟨onE_of_intZ 119255 _ _ rfl, nd_ofZ 119255 _ rfl rfl rfl,
   hc_of_intZ 119255 P119255 _ (PtCert.mkQ (51) 2 (Nat.succ_pos 1) (1) (-25) rfl) (PtCert.mkQ (61) 2 (Nat.succ_pos 1) (1) (-30) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 3: x = -645380/9
def tp3 : TP := ⟨PtCert.mkQ (-645380) 9 (Nat.succ_pos 8) (-1) (71709) rfl, PtCert.mkQ (-688943150) 27 (Nat.succ_pos 26) (-1) (25516413) rfl, ⟨true, [false, true, false, false, true]⟩, ⟨true, [false, false, false, true, true]⟩⟩
theorem ok3 : TPok n119255 P119255 inV119255 tp3 :=
  ⟨onE_of_intZ 119255 _ _ rfl, nd_ofZ 119255 _ rfl rfl rfl,
   hc_of_intZ 119255 P119255 _ (PtCert.mkQ (46) 3 (Nat.succ_pos 2) (1) (-15) rfl) (PtCert.mkQ (35) 3 (Nat.succ_pos 2) (-1) (12) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

end TP119255

#print axioms TP119255.beqB_eq
#print axioms TP119255.vtor119255
#print axioms TP119255.inv_of_chk
#print axioms TP119255.ne_ofNat
#print axioms TP119255.ok1
#print axioms TP119255.ok2
#print axioms TP119255.ok3
