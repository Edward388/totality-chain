/-
  bsd/TP21414.lean — T39 (goal G289f-4h-5e2/5e3): the image V of E_21414 (32 classes: three Rank3Cert points and E[2])
  and five translation points away from E[2] whose first coordinates span all 32 sign/prime classes, with their
  certificates (points and square roots from tools/g289f4h_tp.py, a computation tool; everything is rechecked here by rfl).
    beqB, beqL, beqCL, inV21414    V-membership by Boolean comparison (no decidability instances)
    vtor21414                       the classes of E[2] lie in V
    tp1 … tp5, ok1 … ok5           the translation points and AssembleN.TPok for each
  Lean 4 core plus bsd/AssembleN, bsd/Tor21414, bsd/PtCertZ.
-/
import bsd.AssembleN
import bsd.Tor21414
import bsd.PtCertZ

set_option maxRecDepth 100000

namespace TP21414
open DetChain LibRing LibRat LibInt QModel QCls SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN
  QModelZ TorGen Tor21414 AssembleN PtCertZ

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
  (⟨false, [false, false, false, true]⟩, ⟨false, [true, true, false, false]⟩),
  (⟨false, [false, false, true, false]⟩, ⟨false, [true, false, false, true]⟩),
  (⟨false, [false, false, true, true]⟩, ⟨false, [false, true, false, true]⟩),
  (⟨false, [false, true, false, false]⟩, ⟨false, [true, false, true, false]⟩),
  (⟨false, [false, true, false, true]⟩, ⟨false, [false, true, true, false]⟩),
  (⟨false, [false, true, true, false]⟩, ⟨false, [false, false, true, true]⟩),
  (⟨false, [false, true, true, true]⟩, ⟨false, [true, true, true, true]⟩),
  (⟨false, [true, false, false, false]⟩, ⟨false, [false, true, true, true]⟩),
  (⟨false, [true, false, false, true]⟩, ⟨false, [true, false, true, true]⟩),
  (⟨false, [true, false, true, false]⟩, ⟨false, [true, true, true, false]⟩),
  (⟨false, [true, false, true, true]⟩, ⟨false, [false, false, true, false]⟩),
  (⟨false, [true, true, false, false]⟩, ⟨false, [true, true, false, true]⟩),
  (⟨false, [true, true, false, true]⟩, ⟨false, [false, false, false, true]⟩),
  (⟨false, [true, true, true, false]⟩, ⟨false, [false, true, false, false]⟩),
  (⟨false, [true, true, true, true]⟩, ⟨false, [true, false, false, false]⟩),
  (⟨true, [false, false, false, false]⟩, ⟨true, [true, true, true, true]⟩),
  (⟨true, [false, false, false, true]⟩, ⟨true, [false, false, true, true]⟩),
  (⟨true, [false, false, true, false]⟩, ⟨true, [false, true, true, false]⟩),
  (⟨true, [false, false, true, true]⟩, ⟨true, [true, false, true, false]⟩),
  (⟨true, [false, true, false, false]⟩, ⟨true, [false, true, false, true]⟩),
  (⟨true, [false, true, false, true]⟩, ⟨true, [true, false, false, true]⟩),
  (⟨true, [false, true, true, false]⟩, ⟨true, [true, true, false, false]⟩),
  (⟨true, [false, true, true, true]⟩, ⟨true, [false, false, false, false]⟩),
  (⟨true, [true, false, false, false]⟩, ⟨true, [true, false, false, false]⟩),
  (⟨true, [true, false, false, true]⟩, ⟨true, [false, true, false, false]⟩),
  (⟨true, [true, false, true, false]⟩, ⟨true, [false, false, false, true]⟩),
  (⟨true, [true, false, true, true]⟩, ⟨true, [true, true, false, true]⟩),
  (⟨true, [true, true, false, false]⟩, ⟨true, [false, false, true, false]⟩),
  (⟨true, [true, true, false, true]⟩, ⟨true, [true, true, true, false]⟩),
  (⟨true, [true, true, true, false]⟩, ⟨true, [true, false, true, true]⟩),
  (⟨true, [true, true, true, true]⟩, ⟨true, [false, true, true, true]⟩)]

def inV21414 (β β' : CL) : Bool := Vlist.any (fun p => beqCL p.1 β && beqCL p.2 β')

theorem vtor21414 : ∀ s t : Bool, inV21414 (tcA P21414 td21414 s t) (tcB P21414 td21414 s t) = true
  | false, false => rfl
  | true, false => rfl
  | false, true => rfl
  | true, true => rfl

def invChk (c c' : CL) : Bool :=
  allCL 4 (fun β => allCL 4 (fun β' => beqB (inV21414 (cxor β c) (cxor β' c')) (inV21414 β β')))

theorem inv_of_chk (c c' : CL) (h : invChk c c' = true) :
    ∀ β β' : CL, WF P21414 β → WF P21414 β' → inV21414 (cxor β c) (cxor β' c') = inV21414 β β' := fun β β' w w' =>
  beqB_eq _ _ (allCL_app P21414 _ (allCL_app P21414 _ h β w) β' w')

theorem ne_ofNat (k : Nat) : Int.ofNat (k + 1) ≠ 0 := fun h => Nat.noConfusion (Int.ofNat.inj h)

-- point 1: x = 22188
def tp1 : TP := ⟨PtCert.mkQ (22188) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (865332) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨false, [false, true, false, false]⟩, ⟨false, [true, false, true, false]⟩⟩
theorem ok1 : TPok n21414 P21414 inV21414 tp1 :=
  ⟨onE_of_intZ 21414 _ _ rfl, nd_ofZ 21414 _ rfl rfl rfl,
   hc_of_intZ 21414 P21414 _ (PtCert.mkQ (86) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (3) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 2: x = -21218
def tp2 : TP := ⟨PtCert.mkQ (-21218) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (421064) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨true, [true, false, false, false]⟩, ⟨true, [true, false, false, false]⟩⟩
theorem ok2 : TPok n21414 P21414 inV21414 tp2 :=
  ⟨onE_of_intZ 21414 _ _ rfl, nd_ofZ 21414 _ rfl rfl rfl,
   hc_of_intZ 21414 P21414 _ (PtCert.mkQ (103) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (146) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 3: x = -20667
def tp3 : TP := ⟨PtCert.mkQ (-20667) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (806013) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨true, [false, true, false, false]⟩, ⟨true, [false, true, false, true]⟩⟩
theorem ok3 : TPok n21414 P21414 inV21414 tp3 :=
  ⟨onE_of_intZ 21414 _ _ rfl, nd_ofZ 21414 _ rfl rfl rfl,
   hc_of_intZ 21414 P21414 _ (PtCert.mkQ (83) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (13) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 4: x = 1206322
def tp4 : TP := ⟨PtCert.mkQ (1206322) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (-1324727144) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨false, [true, false, true, true]⟩, ⟨false, [false, false, true, false]⟩⟩
theorem ok4 : TPok n21414 P21414 inV21414 tp4 :=
  ⟨onE_of_intZ 21414 _ _ rfl, nd_ofZ 21414 _ rfl rfl rfl,
   hc_of_intZ 21414 P21414 _ (PtCert.mkQ (13) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (166) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 5: x = -825600/49
def tp5 : TP := ⟨PtCert.mkQ (-825600) 49 (Nat.succ_pos 48) (-1) (16849) rfl, PtCert.mkQ (588425760) 343 (Nat.succ_pos 342) (-1) (1715527) rfl, ⟨true, [false, true, true, false]⟩, ⟨true, [true, true, false, false]⟩⟩
theorem ok5 : TPok n21414 P21414 inV21414 tp5 :=
  ⟨onE_of_intZ 21414 _ _ rfl, nd_ofZ 21414 _ rfl rfl rfl,
   hc_of_intZ 21414 P21414 _ (PtCert.mkQ (80) 7 (Nat.succ_pos 6) (-2) (23) rfl) (PtCert.mkQ (559) 7 (Nat.succ_pos 6) (-1) (80) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

end TP21414

#print axioms TP21414.beqB_eq
#print axioms TP21414.vtor21414
#print axioms TP21414.inv_of_chk
#print axioms TP21414.ne_ofNat
#print axioms TP21414.ok1
#print axioms TP21414.ok2
#print axioms TP21414.ok3
#print axioms TP21414.ok4
#print axioms TP21414.ok5
