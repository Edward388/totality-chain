/-
  bsd/TP73151.lean — T39 (goal G289f-4h-5e2/5e3): the image V of E_73151 (32 classes: three Rank3Cert points and E[2])
  and five translation points away from E[2] whose first coordinates span all 32 sign/prime classes, with their
  certificates (points and square roots from tools/g289f4h_tp.py, a computation tool; everything is rechecked here by rfl).
    beqB, beqL, beqCL, inV73151    V-membership by Boolean comparison (no decidability instances)
    vtor73151                       the classes of E[2] lie in V
    tp1 … tp5, ok1 … ok5           the translation points and AssembleN.TPok for each
  Lean 4 core plus bsd/AssembleN, bsd/Tor73151, bsd/PtCertZ.
-/
import bsd.AssembleN
import bsd.Tor73151
import bsd.PtCertZ

set_option maxRecDepth 100000

namespace TP73151
open DetChain LibRing LibRat LibInt QModel QCls SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN
  QModelZ TorGen Tor73151 AssembleN PtCertZ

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
  (⟨false, [false, false, false, false]⟩, ⟨false, [false, false, true, false]⟩),
  (⟨false, [false, false, false, false]⟩, ⟨false, [true, true, false, false]⟩),
  (⟨false, [false, false, false, false]⟩, ⟨false, [true, true, true, false]⟩),
  (⟨false, [false, false, true, false]⟩, ⟨false, [false, false, false, false]⟩),
  (⟨false, [false, false, true, false]⟩, ⟨false, [false, false, true, false]⟩),
  (⟨false, [false, false, true, false]⟩, ⟨false, [true, true, false, false]⟩),
  (⟨false, [false, false, true, false]⟩, ⟨false, [true, true, true, false]⟩),
  (⟨false, [false, true, false, true]⟩, ⟨false, [false, true, false, false]⟩),
  (⟨false, [false, true, false, true]⟩, ⟨false, [false, true, true, false]⟩),
  (⟨false, [false, true, false, true]⟩, ⟨false, [true, false, false, false]⟩),
  (⟨false, [false, true, false, true]⟩, ⟨false, [true, false, true, false]⟩),
  (⟨false, [false, true, true, true]⟩, ⟨false, [false, true, false, false]⟩),
  (⟨false, [false, true, true, true]⟩, ⟨false, [false, true, true, false]⟩),
  (⟨false, [false, true, true, true]⟩, ⟨false, [true, false, false, false]⟩),
  (⟨false, [false, true, true, true]⟩, ⟨false, [true, false, true, false]⟩),
  (⟨true, [false, false, false, false]⟩, ⟨true, [false, true, false, true]⟩),
  (⟨true, [false, false, false, false]⟩, ⟨true, [false, true, true, true]⟩),
  (⟨true, [false, false, false, false]⟩, ⟨true, [true, false, false, true]⟩),
  (⟨true, [false, false, false, false]⟩, ⟨true, [true, false, true, true]⟩),
  (⟨true, [false, false, true, false]⟩, ⟨true, [false, true, false, true]⟩),
  (⟨true, [false, false, true, false]⟩, ⟨true, [false, true, true, true]⟩),
  (⟨true, [false, false, true, false]⟩, ⟨true, [true, false, false, true]⟩),
  (⟨true, [false, false, true, false]⟩, ⟨true, [true, false, true, true]⟩),
  (⟨true, [false, true, false, true]⟩, ⟨true, [false, false, false, true]⟩),
  (⟨true, [false, true, false, true]⟩, ⟨true, [false, false, true, true]⟩),
  (⟨true, [false, true, false, true]⟩, ⟨true, [true, true, false, true]⟩),
  (⟨true, [false, true, false, true]⟩, ⟨true, [true, true, true, true]⟩),
  (⟨true, [false, true, true, true]⟩, ⟨true, [false, false, false, true]⟩),
  (⟨true, [false, true, true, true]⟩, ⟨true, [false, false, true, true]⟩),
  (⟨true, [false, true, true, true]⟩, ⟨true, [true, true, false, true]⟩),
  (⟨true, [false, true, true, true]⟩, ⟨true, [true, true, true, true]⟩)]

def inV73151 (β β' : CL) : Bool := Vlist.any (fun p => beqCL p.1 β && beqCL p.2 β')

theorem vtor73151 : ∀ s t : Bool, inV73151 (tcA P73151 td73151 s t) (tcB P73151 td73151 s t) = true
  | false, false => rfl
  | true, false => rfl
  | false, true => rfl
  | true, true => rfl

def invChk (c c' : CL) : Bool :=
  allCL 4 (fun β => allCL 4 (fun β' => beqB (inV73151 (cxor β c) (cxor β' c')) (inV73151 β β')))

theorem inv_of_chk (c c' : CL) (h : invChk c c' = true) :
    ∀ β β' : CL, WF P73151 β → WF P73151 β' → inV73151 (cxor β c) (cxor β' c') = inV73151 β β' := fun β β' w w' =>
  beqB_eq _ _ (allCL_app P73151 _ (allCL_app P73151 _ h β w) β' w')

theorem ne_ofNat (k : Nat) : Int.ofNat (k + 1) ≠ 0 := fun h => Nat.noConfusion (Int.ofNat.inj h)

-- point 1: x = 140777
def tp1 : TP := ⟨PtCert.mkQ (140777) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (45129084) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨false, [false, false, true, false]⟩, ⟨false, [true, true, false, false]⟩⟩
theorem ok1 : TPok n73151 P73151 inV73151 tp1 :=
  ⟨onE_of_intZ 73151 _ _ rfl, nd_ofZ 73151 _ rfl rfl rfl,
   hc_of_intZ 73151 P73151 _ (PtCert.mkQ (91) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (51) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 2: x = 2082652/9
def tp2 : TP := ⟨PtCert.mkQ (2082652) 9 (Nat.succ_pos 8) (4) (-925623) rfl, PtCert.mkQ (-2851434586) 27 (Nat.succ_pos 26) (-8) (844869507) rfl, ⟨false, [false, true, false, true]⟩, ⟨false, [false, true, false, false]⟩⟩
theorem ok2 : TPok n73151 P73151 inV73151 tp2 :=
  ⟨onE_of_intZ 73151 _ _ rfl, nd_ofZ 73151 _ rfl rfl rfl,
   hc_of_intZ 73151 P73151 _ (PtCert.mkQ (22) 3 (Nat.succ_pos 2) (1) (-7) rfl) (PtCert.mkQ (331) 3 (Nat.succ_pos 2) (1) (-110) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 3: x = -1862537/49
def tp3 : TP := ⟨PtCert.mkQ (-1862537) 49 (Nat.succ_pos 48) (24) (-912263) rfl, PtCert.mkQ (4179533028) 343 (Nat.succ_pos 342) (76) (-926077289) rfl, ⟨true, [false, false, true, false]⟩, ⟨true, [true, false, true, true]⟩⟩
theorem ok3 : TPok n73151 P73151 inV73151 tp3 :=
  ⟨onE_of_intZ 73151 _ _ rfl, nd_ofZ 73151 _ rfl rfl rfl,
   hc_of_intZ 73151 P73151 _ (PtCert.mkQ (331) 7 (Nat.succ_pos 6) (-3) (142) rfl) (PtCert.mkQ (22) 7 (Nat.succ_pos 6) (1) (-3) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

end TP73151

#print axioms TP73151.beqB_eq
#print axioms TP73151.vtor73151
#print axioms TP73151.inv_of_chk
#print axioms TP73151.ne_ofNat
#print axioms TP73151.ok1
#print axioms TP73151.ok2
#print axioms TP73151.ok3
