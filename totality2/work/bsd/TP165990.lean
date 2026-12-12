/-
  bsd/TP165990.lean — T39 (goal G289f-4h-5e2/5e3): the image V of E_165990 (32 classes: three Rank3Cert points and E[2])
  and five translation points away from E[2] whose first coordinates span all 32 sign/prime classes, with their
  certificates (points and square roots from tools/g289f4h_tp.py, a computation tool; everything is rechecked here by rfl).
    beqB, beqL, beqCL, inV165990    V-membership by Boolean comparison (no decidability instances)
    vtor165990                       the classes of E[2] lie in V
    tp1 … tp5, ok1 … ok5           the translation points and AssembleN.TPok for each
  Lean 4 core plus bsd/AssembleN, bsd/Tor165990, bsd/PtCertZ.
-/
import bsd.AssembleN
import bsd.Tor165990
import bsd.PtCertZ

set_option maxRecDepth 100000

namespace TP165990
open DetChain LibRing LibRat LibInt QModel QCls SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN
  QModelZ TorGen Tor165990 AssembleN PtCertZ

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
  (⟨false, [false, false, false, true, false]⟩, ⟨false, [true, true, false, false, false]⟩),
  (⟨false, [false, false, true, false, true]⟩, ⟨false, [true, false, false, true, false]⟩),
  (⟨false, [false, false, true, true, true]⟩, ⟨false, [false, true, false, true, false]⟩),
  (⟨false, [false, true, false, false, true]⟩, ⟨false, [false, true, false, true, true]⟩),
  (⟨false, [false, true, false, true, true]⟩, ⟨false, [true, false, false, true, true]⟩),
  (⟨false, [false, true, true, false, false]⟩, ⟨false, [true, true, false, false, true]⟩),
  (⟨false, [false, true, true, true, false]⟩, ⟨false, [false, false, false, false, true]⟩),
  (⟨false, [true, false, false, false, true]⟩, ⟨false, [true, false, false, false, true]⟩),
  (⟨false, [true, false, false, true, true]⟩, ⟨false, [false, true, false, false, true]⟩),
  (⟨false, [true, false, true, false, false]⟩, ⟨false, [false, false, false, true, true]⟩),
  (⟨false, [true, false, true, true, false]⟩, ⟨false, [true, true, false, true, true]⟩),
  (⟨false, [true, true, false, false, false]⟩, ⟨false, [true, true, false, true, false]⟩),
  (⟨false, [true, true, false, true, false]⟩, ⟨false, [false, false, false, true, false]⟩),
  (⟨false, [true, true, true, false, true]⟩, ⟨false, [false, true, false, false, false]⟩),
  (⟨false, [true, true, true, true, true]⟩, ⟨false, [true, false, false, false, false]⟩),
  (⟨true, [false, false, false, false, false]⟩, ⟨true, [true, true, true, true, true]⟩),
  (⟨true, [false, false, false, true, false]⟩, ⟨true, [false, false, true, true, true]⟩),
  (⟨true, [false, false, true, false, true]⟩, ⟨true, [false, true, true, false, true]⟩),
  (⟨true, [false, false, true, true, true]⟩, ⟨true, [true, false, true, false, true]⟩),
  (⟨true, [false, true, false, false, true]⟩, ⟨true, [true, false, true, false, false]⟩),
  (⟨true, [false, true, false, true, true]⟩, ⟨true, [false, true, true, false, false]⟩),
  (⟨true, [false, true, true, false, false]⟩, ⟨true, [false, false, true, true, false]⟩),
  (⟨true, [false, true, true, true, false]⟩, ⟨true, [true, true, true, true, false]⟩),
  (⟨true, [true, false, false, false, true]⟩, ⟨true, [false, true, true, true, false]⟩),
  (⟨true, [true, false, false, true, true]⟩, ⟨true, [true, false, true, true, false]⟩),
  (⟨true, [true, false, true, false, false]⟩, ⟨true, [true, true, true, false, false]⟩),
  (⟨true, [true, false, true, true, false]⟩, ⟨true, [false, false, true, false, false]⟩),
  (⟨true, [true, true, false, false, false]⟩, ⟨true, [false, false, true, false, true]⟩),
  (⟨true, [true, true, false, true, false]⟩, ⟨true, [true, true, true, false, true]⟩),
  (⟨true, [true, true, true, false, true]⟩, ⟨true, [true, false, true, true, true]⟩),
  (⟨true, [true, true, true, true, true]⟩, ⟨true, [false, true, true, true, true]⟩)]

def inV165990 (β β' : CL) : Bool := Vlist.any (fun p => beqCL p.1 β && beqCL p.2 β')

theorem vtor165990 : ∀ s t : Bool, inV165990 (tcA P165990 td165990 s t) (tcB P165990 td165990 s t) = true
  | false, false => rfl
  | true, false => rfl
  | false, true => rfl
  | true, true => rfl

def invChk (c c' : CL) : Bool :=
  allCL 5 (fun β => allCL 5 (fun β' => beqB (inV165990 (cxor β c) (cxor β' c')) (inV165990 β β')))

theorem inv_of_chk (c c' : CL) (h : invChk c c' = true) :
    ∀ β β' : CL, WF P165990 β → WF P165990 β' → inV165990 (cxor β c) (cxor β' c') = inV165990 β β' := fun β β' w w' =>
  beqB_eq _ _ (allCL_app P165990 _ (allCL_app P165990 _ h β w) β' w')

theorem ne_ofNat (k : Nat) : Int.ofNat (k + 1) ≠ 0 := fun h => Nat.noConfusion (Int.ofNat.inj h)

-- point 1: x = -7290
def tp1 : TP := ⟨PtCert.mkQ (-7290) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (14158800) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨true, [true, false, true, false, false]⟩, ⟨true, [true, true, true, false, false]⟩⟩
theorem ok1 : TPok n165990 P165990 inV165990 tp1 :=
  ⟨onE_of_intZ 165990 _ _ rfl, nd_ofZ 165990 _ rfl rfl rfl,
   hc_of_intZ 165990 P165990 _ (PtCert.mkQ (27) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (76) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 2: x = 185394
def tp2 : TP := ⟨PtCert.mkQ (185394) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (35553672) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨false, [true, true, false, true, false]⟩, ⟨false, [false, false, false, true, false]⟩⟩
theorem ok2 : TPok n165990 P165990 inV165990 tp2 :=
  ⟨onE_of_intZ 165990 _ _ rfl, nd_ofZ 165990 _ rfl rfl rfl,
   hc_of_intZ 165990 P165990 _ (PtCert.mkQ (53) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (42) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 3: x = 288684
def tp3 : TP := ⟨PtCert.mkQ (288684) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (126903348) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨false, [false, false, false, true, false]⟩, ⟨false, [true, true, false, false, false]⟩⟩
theorem ok3 : TPok n165990 P165990 inV165990 tp3 :=
  ⟨onE_of_intZ 165990 _ _ rfl, nd_ofZ 165990 _ rfl rfl rfl,
   hc_of_intZ 165990 P165990 _ (PtCert.mkQ (162) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (143) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 4: x = -1109115/121
def tp4 : TP := ⟨PtCert.mkQ (-1109115) 121 (Nat.succ_pos 120) (-25) (229156) rfl, PtCert.mkQ (-21119926275) 1331 (Nat.succ_pos 1330) (-367) (5823450746) rfl, ⟨true, [false, false, true, false, true]⟩, ⟨true, [false, true, true, false, true]⟩⟩
theorem ok4 : TPok n165990 P165990 inV165990 tp4 :=
  ⟨onE_of_intZ 165990 _ _ rfl, nd_ofZ 165990 _ rfl rfl rfl,
   hc_of_intZ 165990 P165990 _ (PtCert.mkQ (21) 11 (Nat.succ_pos 10) (-1) (2) rfl) (PtCert.mkQ (53) 11 (Nat.succ_pos 10) (5) (-24) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 5: x = 306140890/81
def tp5 : TP := ⟨PtCert.mkQ (306140890) 81 (Nat.succ_pos 80) (25) (-94487929) rfl, PtCert.mkQ (5351342757200) 729 (Nat.succ_pos 728) (-118) (866198141769) rfl, ⟨false, [true, false, true, false, false]⟩, ⟨false, [false, false, false, true, true]⟩⟩
theorem ok5 : TPok n165990 P165990 inV165990 tp5 :=
  ⟨onE_of_intZ 165990 _ _ rfl, nd_ofZ 165990 _ rfl rfl rfl,
   hc_of_intZ 165990 P165990 _ (PtCert.mkQ (5533) 9 (Nat.succ_pos 8) (4) (-2459) rfl) (PtCert.mkQ (230) 9 (Nat.succ_pos 8) (2) (-51) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

end TP165990

#print axioms TP165990.beqB_eq
#print axioms TP165990.vtor165990
#print axioms TP165990.inv_of_chk
#print axioms TP165990.ne_ofNat
#print axioms TP165990.ok1
#print axioms TP165990.ok2
#print axioms TP165990.ok3
#print axioms TP165990.ok4
#print axioms TP165990.ok5
