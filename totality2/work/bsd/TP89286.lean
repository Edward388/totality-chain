/-
  bsd/TP89286.lean — T39 (goal G289f-4h-5e2/5e3): the image V of E_89286 (32 classes: three Rank3Cert points and E[2])
  and five translation points away from E[2] whose first coordinates span all 32 sign/prime classes, with their
  certificates (points and square roots from tools/g289f4h_tp.py, a computation tool; everything is rechecked here by rfl).
    beqB, beqL, beqCL, inV89286    V-membership by Boolean comparison (no decidability instances)
    vtor89286                       the classes of E[2] lie in V
    tp1 … tp5, ok1 … ok5           the translation points and AssembleN.TPok for each
  Lean 4 core plus bsd/AssembleN, bsd/Tor89286, bsd/PtCertZ.
-/
import bsd.AssembleN
import bsd.Tor89286
import bsd.PtCertZ

set_option maxRecDepth 100000

namespace TP89286
open DetChain LibRing LibRat LibInt QModel QCls SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN
  QModelZ TorGen Tor89286 AssembleN PtCertZ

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
  (⟨false, [false, false, false, true]⟩, ⟨false, [true, true, false, true]⟩),
  (⟨false, [false, false, true, false]⟩, ⟨false, [true, true, false, true]⟩),
  (⟨false, [false, false, true, true]⟩, ⟨false, [false, false, false, false]⟩),
  (⟨false, [false, true, false, false]⟩, ⟨false, [true, true, false, false]⟩),
  (⟨false, [false, true, false, true]⟩, ⟨false, [false, false, false, true]⟩),
  (⟨false, [false, true, true, false]⟩, ⟨false, [false, false, false, true]⟩),
  (⟨false, [false, true, true, true]⟩, ⟨false, [true, true, false, false]⟩),
  (⟨false, [true, false, false, false]⟩, ⟨false, [false, true, false, false]⟩),
  (⟨false, [true, false, false, true]⟩, ⟨false, [true, false, false, true]⟩),
  (⟨false, [true, false, true, false]⟩, ⟨false, [true, false, false, true]⟩),
  (⟨false, [true, false, true, true]⟩, ⟨false, [false, true, false, false]⟩),
  (⟨false, [true, true, false, false]⟩, ⟨false, [true, false, false, false]⟩),
  (⟨false, [true, true, false, true]⟩, ⟨false, [false, true, false, true]⟩),
  (⟨false, [true, true, true, false]⟩, ⟨false, [false, true, false, true]⟩),
  (⟨false, [true, true, true, true]⟩, ⟨false, [true, false, false, false]⟩),
  (⟨true, [false, false, false, false]⟩, ⟨true, [true, true, true, true]⟩),
  (⟨true, [false, false, false, true]⟩, ⟨true, [false, false, true, false]⟩),
  (⟨true, [false, false, true, false]⟩, ⟨true, [false, false, true, false]⟩),
  (⟨true, [false, false, true, true]⟩, ⟨true, [true, true, true, true]⟩),
  (⟨true, [false, true, false, false]⟩, ⟨true, [false, false, true, true]⟩),
  (⟨true, [false, true, false, true]⟩, ⟨true, [true, true, true, false]⟩),
  (⟨true, [false, true, true, false]⟩, ⟨true, [true, true, true, false]⟩),
  (⟨true, [false, true, true, true]⟩, ⟨true, [false, false, true, true]⟩),
  (⟨true, [true, false, false, false]⟩, ⟨true, [true, false, true, true]⟩),
  (⟨true, [true, false, false, true]⟩, ⟨true, [false, true, true, false]⟩),
  (⟨true, [true, false, true, false]⟩, ⟨true, [false, true, true, false]⟩),
  (⟨true, [true, false, true, true]⟩, ⟨true, [true, false, true, true]⟩),
  (⟨true, [true, true, false, false]⟩, ⟨true, [false, true, true, true]⟩),
  (⟨true, [true, true, false, true]⟩, ⟨true, [true, false, true, false]⟩),
  (⟨true, [true, true, true, false]⟩, ⟨true, [true, false, true, false]⟩),
  (⟨true, [true, true, true, true]⟩, ⟨true, [false, true, true, true]⟩)]

def inV89286 (β β' : CL) : Bool := Vlist.any (fun p => beqCL p.1 β && beqCL p.2 β')

theorem vtor89286 : ∀ s t : Bool, inV89286 (tcA P89286 td89286 s t) (tcB P89286 td89286 s t) = true
  | false, false => rfl
  | true, false => rfl
  | false, true => rfl
  | true, true => rfl

def invChk (c c' : CL) : Bool :=
  allCL 4 (fun β => allCL 4 (fun β' => beqB (inV89286 (cxor β c) (cxor β' c')) (inV89286 β β')))

theorem inv_of_chk (c c' : CL) (h : invChk c c' = true) :
    ∀ β β' : CL, WF P89286 β → WF P89286 β' → inV89286 (cxor β c) (cxor β' c') = inV89286 β β' := fun β β' w w' =>
  beqB_eq _ _ (allCL_app P89286 _ (allCL_app P89286 _ h β w) β' w')

theorem ne_ofNat (k : Nat) : Int.ofNat (k + 1) ≠ 0 := fun h => Nat.noConfusion (Int.ofNat.inj h)

-- point 1: x = -79764
def tp1 : TP := ⟨PtCert.mkQ (-79764) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (11331180) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨true, [false, true, true, false]⟩, ⟨true, [true, true, true, false]⟩⟩
theorem ok1 : TPok n89286 P89286 inV89286 tp1 :=
  ⟨onE_of_intZ 89286 _ _ rfl, nd_ofZ 89286 _ rfl rfl rfl,
   hc_of_intZ 89286 P89286 _ (PtCert.mkQ (34) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (35) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 2: x = 348486
def tp2 : TP := ⟨PtCert.mkQ (348486) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (198853920) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨false, [true, true, false, false]⟩, ⟨false, [true, false, false, false]⟩⟩
theorem ok2 : TPok n89286 P89286 inV89286 tp2 :=
  ⟨onE_of_intZ 89286 _ _ rfl, nd_ofZ 89286 _ rfl rfl rfl,
   hc_of_intZ 89286 P89286 _ (PtCert.mkQ (241) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (360) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 3: x = 786258
def tp3 : TP := ⟨PtCert.mkQ (786258) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (692674488) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨false, [true, false, false, false]⟩, ⟨false, [false, true, false, false]⟩⟩
theorem ok3 : TPok n89286 P89286 inV89286 tp3 :=
  ⟨onE_of_intZ 89286 _ _ rfl, nd_ofZ 89286 _ rfl rfl rfl,
   hc_of_intZ 89286 P89286 _ (PtCert.mkQ (627) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (482) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 4: x = 1585150
def tp4 : TP := ⟨PtCert.mkQ (1585150) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (-1992578840) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨false, [true, false, false, true]⟩, ⟨false, [true, false, false, true]⟩⟩
theorem ok4 : TPok n89286 P89286 inV89286 tp4 :=
  ⟨onE_of_intZ 89286 _ _ rfl, nd_ofZ 89286 _ rfl rfl rfl,
   hc_of_intZ 89286 P89286 _ (PtCert.mkQ (35) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (34) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 5: x = 28884021/289
def tp5 : TP := ⟨PtCert.mkQ (28884021) 289 (Nat.succ_pos 288) (86) (-8595245) rfl, PtCert.mkQ (69754910715) 4913 (Nat.succ_pos 4912) (1140) (-16185751723) rfl, ⟨false, [false, true, true, false]⟩, ⟨false, [false, false, false, true]⟩⟩
theorem ok5 : TPok n89286 P89286 inV89286 tp5 :=
  ⟨onE_of_intZ 89286 _ _ rfl, nd_ofZ 89286 _ rfl rfl rfl,
   hc_of_intZ 89286 P89286 _ (PtCert.mkQ (647) 17 (Nat.succ_pos 16) (1) (-38) rfl) (PtCert.mkQ (69) 17 (Nat.succ_pos 16) (1) (-4) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

end TP89286

#print axioms TP89286.beqB_eq
#print axioms TP89286.vtor89286
#print axioms TP89286.inv_of_chk
#print axioms TP89286.ne_ofNat
#print axioms TP89286.ok1
#print axioms TP89286.ok2
#print axioms TP89286.ok3
#print axioms TP89286.ok4
#print axioms TP89286.ok5
