/-
  bsd/TP18221.lean — T39 (goal G289f-4h-5e2/5e3): the image V of E_18221 (32 classes: three Rank3Cert points and E[2])
  and five translation points away from E[2] whose first coordinates span all 32 sign/prime classes, with their
  certificates (points and square roots from tools/g289f4h_tp.py, a computation tool; everything is rechecked here by rfl).
    beqB, beqL, beqCL, inV18221    V-membership by Boolean comparison (no decidability instances)
    vtor18221                       the classes of E[2] lie in V
    tp1 … tp5, ok1 … ok5           the translation points and AssembleN.TPok for each
  Lean 4 core plus bsd/AssembleN, bsd/Tor18221, bsd/PtCertZ.
-/
import bsd.AssembleN
import bsd.Tor18221
import bsd.PtCertZ

set_option maxRecDepth 100000

namespace TP18221
open DetChain LibRing LibRat LibInt QModel QCls SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN
  QModelZ TorGen Tor18221 AssembleN PtCertZ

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
  (⟨false, [false, false, true, false]⟩, ⟨false, [true, true, false, false]⟩),
  (⟨false, [false, false, true, false]⟩, ⟨false, [true, true, false, true]⟩),
  (⟨false, [false, false, true, true]⟩, ⟨false, [true, true, false, false]⟩),
  (⟨false, [false, false, true, true]⟩, ⟨false, [true, true, false, true]⟩),
  (⟨false, [false, true, false, false]⟩, ⟨false, [false, true, false, false]⟩),
  (⟨false, [false, true, false, false]⟩, ⟨false, [false, true, false, true]⟩),
  (⟨false, [false, true, false, true]⟩, ⟨false, [false, true, false, false]⟩),
  (⟨false, [false, true, false, true]⟩, ⟨false, [false, true, false, true]⟩),
  (⟨false, [false, true, true, false]⟩, ⟨false, [true, false, false, false]⟩),
  (⟨false, [false, true, true, false]⟩, ⟨false, [true, false, false, true]⟩),
  (⟨false, [false, true, true, true]⟩, ⟨false, [true, false, false, false]⟩),
  (⟨false, [false, true, true, true]⟩, ⟨false, [true, false, false, true]⟩),
  (⟨true, [false, false, false, false]⟩, ⟨true, [false, true, true, false]⟩),
  (⟨true, [false, false, false, false]⟩, ⟨true, [false, true, true, true]⟩),
  (⟨true, [false, false, false, true]⟩, ⟨true, [false, true, true, false]⟩),
  (⟨true, [false, false, false, true]⟩, ⟨true, [false, true, true, true]⟩),
  (⟨true, [false, false, true, false]⟩, ⟨true, [true, false, true, false]⟩),
  (⟨true, [false, false, true, false]⟩, ⟨true, [true, false, true, true]⟩),
  (⟨true, [false, false, true, true]⟩, ⟨true, [true, false, true, false]⟩),
  (⟨true, [false, false, true, true]⟩, ⟨true, [true, false, true, true]⟩),
  (⟨true, [false, true, false, false]⟩, ⟨true, [false, false, true, false]⟩),
  (⟨true, [false, true, false, false]⟩, ⟨true, [false, false, true, true]⟩),
  (⟨true, [false, true, false, true]⟩, ⟨true, [false, false, true, false]⟩),
  (⟨true, [false, true, false, true]⟩, ⟨true, [false, false, true, true]⟩),
  (⟨true, [false, true, true, false]⟩, ⟨true, [true, true, true, false]⟩),
  (⟨true, [false, true, true, false]⟩, ⟨true, [true, true, true, true]⟩),
  (⟨true, [false, true, true, true]⟩, ⟨true, [true, true, true, false]⟩),
  (⟨true, [false, true, true, true]⟩, ⟨true, [true, true, true, true]⟩)]

def inV18221 (β β' : CL) : Bool := Vlist.any (fun p => beqCL p.1 β && beqCL p.2 β')

theorem vtor18221 : ∀ s t : Bool, inV18221 (tcA P18221 td18221 s t) (tcB P18221 td18221 s t) = true
  | false, false => rfl
  | true, false => rfl
  | false, true => rfl
  | true, true => rfl

def invChk (c c' : CL) : Bool :=
  allCL 4 (fun β => allCL 4 (fun β' => beqB (inV18221 (cxor β c) (cxor β' c')) (inV18221 β β')))

theorem inv_of_chk (c c' : CL) (h : invChk c c' = true) :
    ∀ β β' : CL, WF P18221 β → WF P18221 β' → inV18221 (cxor β c) (cxor β' c') = inV18221 β β' := fun β β' w w' =>
  beqB_eq _ _ (allCL_app P18221 _ (allCL_app P18221 _ h β w) β' w')

theorem ne_ofNat (k : Nat) : Int.ofNat (k + 1) ≠ 0 := fun h => Nat.noConfusion (Int.ofNat.inj h)

-- point 1: x = -171
def tp1 : TP := ⟨PtCert.mkQ (-171) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (238260) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨true, [false, false, true, false]⟩, ⟨true, [true, false, true, false]⟩⟩
theorem ok1 : TPok n18221 P18221 inV18221 tp1 :=
  ⟨onE_of_intZ 18221 _ _ rfl, nd_ofZ 18221 _ rfl rfl rfl,
   hc_of_intZ 18221 P18221 _ (PtCert.mkQ (3) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (22) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 2: x = 525532
def tp2 : TP := ⟨PtCert.mkQ (525532) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (380747934) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨false, [false, true, false, false]⟩, ⟨false, [false, true, false, true]⟩⟩
theorem ok2 : TPok n18221 P18221 inV18221 tp2 :=
  ⟨onE_of_intZ 18221 _ _ rfl, nd_ofZ 18221 _ rfl rfl rfl,
   hc_of_intZ 18221 P18221 _ (PtCert.mkQ (274) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (23) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 3: x = -2527/4
def tp3 : TP := ⟨PtCert.mkQ (-2527) 4 (Nat.succ_pos 3) (-1) (632) rfl, PtCert.mkQ (3661623) 8 (Nat.succ_pos 7) (-1) (457703) rfl, ⟨true, [false, true, false, false]⟩, ⟨true, [false, false, true, false]⟩⟩
theorem ok3 : TPok n18221 P18221 inV18221 tp3 :=
  ⟨onE_of_intZ 18221 _ _ rfl, nd_ofZ 18221 _ rfl rfl rfl,
   hc_of_intZ 18221 P18221 _ (PtCert.mkQ (19) 2 (Nat.succ_pos 1) (1) (-9) rfl) (PtCert.mkQ (63) 2 (Nat.succ_pos 1) (1) (-31) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 4: x = 464156/25
def tp4 : TP := ⟨PtCert.mkQ (464156) 25 (Nat.succ_pos 24) (-4) (74265) rfl, PtCert.mkQ (-60698946) 125 (Nat.succ_pos 124) (-44) (21366029) rfl, ⟨false, [false, true, false, true]⟩, ⟨false, [false, true, false, true]⟩⟩
theorem ok4 : TPok n18221 P18221 inV18221 tp4 :=
  ⟨onE_of_intZ 18221 _ _ rfl, nd_ofZ 18221 _ rfl rfl rfl,
   hc_of_intZ 18221 P18221 _ (PtCert.mkQ (22) 5 (Nat.succ_pos 4) (-2) (9) rfl) (PtCert.mkQ (3) 5 (Nat.succ_pos 4) (2) (-1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

end TP18221

#print axioms TP18221.beqB_eq
#print axioms TP18221.vtor18221
#print axioms TP18221.inv_of_chk
#print axioms TP18221.ne_ofNat
#print axioms TP18221.ok1
#print axioms TP18221.ok2
#print axioms TP18221.ok3
#print axioms TP18221.ok4
