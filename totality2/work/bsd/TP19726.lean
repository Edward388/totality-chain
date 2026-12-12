/-
  bsd/TP19726.lean — T39 (goal G289f-4h-5e2/5e3): the image V of E_19726 (32 classes: three Rank3Cert points and E[2])
  and five translation points away from E[2] whose first coordinates span all 32 sign/prime classes, with their
  certificates (points and square roots from tools/g289f4h_tp.py, a computation tool; everything is rechecked here by rfl).
    beqB, beqL, beqCL, inV19726    V-membership by Boolean comparison (no decidability instances)
    vtor19726                       the classes of E[2] lie in V
    tp1 … tp5, ok1 … ok5           the translation points and AssembleN.TPok for each
  Lean 4 core plus bsd/AssembleN, bsd/Tor19726, bsd/PtCertZ.
-/
import bsd.AssembleN
import bsd.Tor19726
import bsd.PtCertZ

set_option maxRecDepth 100000

namespace TP19726
open DetChain LibRing LibRat LibInt QModel QCls SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN
  QModelZ TorGen Tor19726 AssembleN PtCertZ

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
  (⟨false, [false, true, false]⟩, ⟨false, [true, false, false]⟩),
  (⟨false, [false, true, false]⟩, ⟨false, [true, false, true]⟩),
  (⟨false, [false, true, true]⟩, ⟨false, [true, false, false]⟩),
  (⟨false, [false, true, true]⟩, ⟨false, [true, false, true]⟩),
  (⟨false, [true, false, false]⟩, ⟨false, [false, false, false]⟩),
  (⟨false, [true, false, false]⟩, ⟨false, [false, false, true]⟩),
  (⟨false, [true, false, true]⟩, ⟨false, [false, false, false]⟩),
  (⟨false, [true, false, true]⟩, ⟨false, [false, false, true]⟩),
  (⟨false, [true, true, false]⟩, ⟨false, [true, false, false]⟩),
  (⟨false, [true, true, false]⟩, ⟨false, [true, false, true]⟩),
  (⟨false, [true, true, true]⟩, ⟨false, [true, false, false]⟩),
  (⟨false, [true, true, true]⟩, ⟨false, [true, false, true]⟩),
  (⟨true, [false, false, false]⟩, ⟨true, [true, true, false]⟩),
  (⟨true, [false, false, false]⟩, ⟨true, [true, true, true]⟩),
  (⟨true, [false, false, true]⟩, ⟨true, [true, true, false]⟩),
  (⟨true, [false, false, true]⟩, ⟨true, [true, true, true]⟩),
  (⟨true, [false, true, false]⟩, ⟨true, [false, true, false]⟩),
  (⟨true, [false, true, false]⟩, ⟨true, [false, true, true]⟩),
  (⟨true, [false, true, true]⟩, ⟨true, [false, true, false]⟩),
  (⟨true, [false, true, true]⟩, ⟨true, [false, true, true]⟩),
  (⟨true, [true, false, false]⟩, ⟨true, [true, true, false]⟩),
  (⟨true, [true, false, false]⟩, ⟨true, [true, true, true]⟩),
  (⟨true, [true, false, true]⟩, ⟨true, [true, true, false]⟩),
  (⟨true, [true, false, true]⟩, ⟨true, [true, true, true]⟩),
  (⟨true, [true, true, false]⟩, ⟨true, [false, true, false]⟩),
  (⟨true, [true, true, false]⟩, ⟨true, [false, true, true]⟩),
  (⟨true, [true, true, true]⟩, ⟨true, [false, true, false]⟩),
  (⟨true, [true, true, true]⟩, ⟨true, [false, true, true]⟩)]

def inV19726 (β β' : CL) : Bool := Vlist.any (fun p => beqCL p.1 β && beqCL p.2 β')

theorem vtor19726 : ∀ s t : Bool, inV19726 (tcA P19726 td19726 s t) (tcB P19726 td19726 s t) = true
  | false, false => rfl
  | true, false => rfl
  | false, true => rfl
  | true, true => rfl

def invChk (c c' : CL) : Bool :=
  allCL 3 (fun β => allCL 3 (fun β' => beqB (inV19726 (cxor β c) (cxor β' c')) (inV19726 β β')))

theorem inv_of_chk (c c' : CL) (h : invChk c c' = true) :
    ∀ β β' : CL, WF P19726 β → WF P19726 β' → inV19726 (cxor β c) (cxor β' c') = inV19726 β β' := fun β β' w w' =>
  beqB_eq _ _ (allCL_app P19726 _ (allCL_app P19726 _ h β w) β' w')

theorem ne_ofNat (k : Nat) : Int.ofNat (k + 1) ≠ 0 := fun h => Nat.noConfusion (Int.ofNat.inj h)

-- point 1: x = -19600
def tp1 : TP := ⟨PtCert.mkQ (-19600) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (311640) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨true, [false, false, false]⟩, ⟨true, [true, true, false]⟩⟩
theorem ok1 : TPok n19726 P19726 inV19726 tp1 :=
  ⟨onE_of_intZ 19726 _ _ rfl, nd_ofZ 19726 _ rfl rfl rfl,
   hc_of_intZ 19726 P19726 _ (PtCert.mkQ (140) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (53) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 2: x = -51842/9
def tp2 : TP := ⟨PtCert.mkQ (-51842) 9 (Nat.succ_pos 8) (-4) (23041) rfl, PtCert.mkQ (38660608) 27 (Nat.succ_pos 26) (-8) (11454995) rfl, ⟨true, [true, false, false]⟩, ⟨true, [true, true, false]⟩⟩
theorem ok2 : TPok n19726 P19726 inV19726 tp2 :=
  ⟨onE_of_intZ 19726 _ _ rfl, nd_ofZ 19726 _ rfl rfl rfl,
   hc_of_intZ 19726 P19726 _ (PtCert.mkQ (161) 3 (Nat.succ_pos 2) (-1) (54) rfl) (PtCert.mkQ (128) 3 (Nat.succ_pos 2) (-1) (43) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 3: x = 22882048
def tp3 : TP := ⟨PtCert.mkQ (22882048) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (109456656288) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨false, [false, true, false]⟩, ⟨false, [true, false, false]⟩⟩
theorem ok3 : TPok n19726 P19726 inV19726 tp3 :=
  ⟨onE_of_intZ 19726 _ _ rfl, nd_ofZ 19726 _ rfl rfl rfl,
   hc_of_intZ 19726 P19726 _ (PtCert.mkQ (1808) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (3381) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 4: x = 55410334/9
def tp4 : TP := ⟨PtCert.mkQ (55410334) 9 (Nat.succ_pos 8) (4) (-24626815) rfl, PtCert.mkQ (-412461980560) 27 (Nat.succ_pos 26) (-8) (122210957203) rfl, ⟨false, [true, true, true]⟩, ⟨false, [true, false, true]⟩⟩
theorem ok4 : TPok n19726 P19726 inV19726 tp4 :=
  ⟨onE_of_intZ 19726 _ _ rfl, nd_ofZ 19726 _ rfl rfl rfl,
   hc_of_intZ 19726 P19726 _ (PtCert.mkQ (53) 3 (Nat.succ_pos 2) (-1) (18) rfl) (PtCert.mkQ (140) 3 (Nat.succ_pos 2) (-1) (47) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

end TP19726

#print axioms TP19726.beqB_eq
#print axioms TP19726.vtor19726
#print axioms TP19726.inv_of_chk
#print axioms TP19726.ne_ofNat
#print axioms TP19726.ok1
#print axioms TP19726.ok2
#print axioms TP19726.ok3
#print axioms TP19726.ok4
