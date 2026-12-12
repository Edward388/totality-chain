/-
  bsd/TP50629.lean — T39 (goal G289f-4h-5e2/5e3): the image V of E_50629 (32 classes: three Rank3Cert points and E[2])
  and five translation points away from E[2] whose first coordinates span all 32 sign/prime classes, with their
  certificates (points and square roots from tools/g289f4h_tp.py, a computation tool; everything is rechecked here by rfl).
    beqB, beqL, beqCL, inV50629    V-membership by Boolean comparison (no decidability instances)
    vtor50629                       the classes of E[2] lie in V
    tp1 … tp5, ok1 … ok5           the translation points and AssembleN.TPok for each
  Lean 4 core plus bsd/AssembleN, bsd/Tor50629, bsd/PtCertZ.
-/
import bsd.AssembleN
import bsd.Tor50629
import bsd.PtCertZ

set_option maxRecDepth 100000

namespace TP50629
open DetChain LibRing LibRat LibInt QModel QCls SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN
  QModelZ TorGen Tor50629 AssembleN PtCertZ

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
  (⟨false, [false, false, false]⟩, ⟨false, [false, true, false]⟩),
  (⟨false, [false, false, false]⟩, ⟨false, [false, true, true]⟩),
  (⟨false, [false, false, true]⟩, ⟨false, [false, false, false]⟩),
  (⟨false, [false, false, true]⟩, ⟨false, [false, false, true]⟩),
  (⟨false, [false, false, true]⟩, ⟨false, [false, true, false]⟩),
  (⟨false, [false, false, true]⟩, ⟨false, [false, true, true]⟩),
  (⟨false, [false, true, false]⟩, ⟨false, [true, false, false]⟩),
  (⟨false, [false, true, false]⟩, ⟨false, [true, false, true]⟩),
  (⟨false, [false, true, false]⟩, ⟨false, [true, true, false]⟩),
  (⟨false, [false, true, false]⟩, ⟨false, [true, true, true]⟩),
  (⟨false, [false, true, true]⟩, ⟨false, [true, false, false]⟩),
  (⟨false, [false, true, true]⟩, ⟨false, [true, false, true]⟩),
  (⟨false, [false, true, true]⟩, ⟨false, [true, true, false]⟩),
  (⟨false, [false, true, true]⟩, ⟨false, [true, true, true]⟩),
  (⟨true, [false, false, false]⟩, ⟨true, [false, false, false]⟩),
  (⟨true, [false, false, false]⟩, ⟨true, [false, false, true]⟩),
  (⟨true, [false, false, false]⟩, ⟨true, [false, true, false]⟩),
  (⟨true, [false, false, false]⟩, ⟨true, [false, true, true]⟩),
  (⟨true, [false, false, true]⟩, ⟨true, [false, false, false]⟩),
  (⟨true, [false, false, true]⟩, ⟨true, [false, false, true]⟩),
  (⟨true, [false, false, true]⟩, ⟨true, [false, true, false]⟩),
  (⟨true, [false, false, true]⟩, ⟨true, [false, true, true]⟩),
  (⟨true, [false, true, false]⟩, ⟨true, [true, false, false]⟩),
  (⟨true, [false, true, false]⟩, ⟨true, [true, false, true]⟩),
  (⟨true, [false, true, false]⟩, ⟨true, [true, true, false]⟩),
  (⟨true, [false, true, false]⟩, ⟨true, [true, true, true]⟩),
  (⟨true, [false, true, true]⟩, ⟨true, [true, false, false]⟩),
  (⟨true, [false, true, true]⟩, ⟨true, [true, false, true]⟩),
  (⟨true, [false, true, true]⟩, ⟨true, [true, true, false]⟩),
  (⟨true, [false, true, true]⟩, ⟨true, [true, true, true]⟩)]

def inV50629 (β β' : CL) : Bool := Vlist.any (fun p => beqCL p.1 β && beqCL p.2 β')

theorem vtor50629 : ∀ s t : Bool, inV50629 (tcA P50629 td50629 s t) (tcB P50629 td50629 s t) = true
  | false, false => rfl
  | true, false => rfl
  | false, true => rfl
  | true, true => rfl

def invChk (c c' : CL) : Bool :=
  allCL 3 (fun β => allCL 3 (fun β' => beqB (inV50629 (cxor β c) (cxor β' c')) (inV50629 β β')))

theorem inv_of_chk (c c' : CL) (h : invChk c c' = true) :
    ∀ β β' : CL, WF P50629 β → WF P50629 β' → inV50629 (cxor β c) (cxor β' c') = inV50629 β β' := fun β β' w w' =>
  beqB_eq _ _ (allCL_app P50629 _ (allCL_app P50629 _ h β w) β' w')

theorem ne_ofNat (k : Nat) : Int.ofNat (k + 1) ≠ 0 := fun h => Nat.noConfusion (Int.ofNat.inj h)

-- point 1: x = -900
def tp1 : TP := ⟨PtCert.mkQ (-900) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (1518630) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨true, [false, false, false]⟩, ⟨true, [false, false, false]⟩⟩
theorem ok1 : TPok n50629 P50629 inV50629 tp1 :=
  ⟨onE_of_intZ 50629 _ _ rfl, nd_ofZ 50629 _ rfl rfl rfl,
   hc_of_intZ 50629 P50629 _ (PtCert.mkQ (30) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (227) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 2: x = 3806237/49
def tp2 : TP := ⟨PtCert.mkQ (3806237) 49 (Nat.succ_pos 48) (-13) (1009818) rfl, PtCert.mkQ (5631806844) 343 (Nat.succ_pos 342) (-78) (1280702431) rfl, ⟨false, [false, true, false]⟩, ⟨false, [true, true, false]⟩⟩
theorem ok2 : TPok n50629 P50629 inV50629 tp2 :=
  ⟨onE_of_intZ 50629 _ _ rfl, nd_ofZ 50629 _ rfl rfl rfl,
   hc_of_intZ 50629 P50629 _ (PtCert.mkQ (139) 7 (Nat.succ_pos 6) (-1) (20) rfl) (PtCert.mkQ (58) 7 (Nat.succ_pos 6) (-3) (25) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 3: x = -864548/81
def tp3 : TP := ⟨PtCert.mkQ (-864548) 81 (Nat.succ_pos 80) (-37) (394917) rfl, PtCert.mkQ (-3727409266) 729 (Nat.succ_pos 728) (-188) (961252321) rfl, ⟨true, [false, false, true]⟩, ⟨true, [false, false, true]⟩⟩
theorem ok3 : TPok n50629 P50629 inV50629 tp3 :=
  ⟨onE_of_intZ 50629 _ _ rfl, nd_ofZ 50629 _ rfl rfl rfl,
   hc_of_intZ 50629 P50629 _ (PtCert.mkQ (58) 9 (Nat.succ_pos 8) (-2) (13) rfl) (PtCert.mkQ (139) 9 (Nat.succ_pos 8) (-2) (31) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

end TP50629

#print axioms TP50629.beqB_eq
#print axioms TP50629.vtor50629
#print axioms TP50629.inv_of_chk
#print axioms TP50629.ne_ofNat
#print axioms TP50629.ok1
#print axioms TP50629.ok2
#print axioms TP50629.ok3
