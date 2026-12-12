/-
  bsd/TP136830.lean — T39 (goal G289f-4h-5e2/5e3): the image V of E_136830 (32 classes: three Rank3Cert points and E[2])
  and five translation points away from E[2] whose first coordinates span all 32 sign/prime classes, with their
  certificates (points and square roots from tools/g289f4h_tp.py, a computation tool; everything is rechecked here by rfl).
    beqB, beqL, beqCL, inV136830    V-membership by Boolean comparison (no decidability instances)
    vtor136830                       the classes of E[2] lie in V
    tp1 … tp5, ok1 … ok5           the translation points and AssembleN.TPok for each
  Lean 4 core plus bsd/AssembleN, bsd/Tor136830, bsd/PtCertZ.
-/
import bsd.AssembleN
import bsd.Tor136830
import bsd.PtCertZ

set_option maxRecDepth 100000

namespace TP136830
open DetChain LibRing LibRat LibInt QModel QCls SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN
  QModelZ TorGen Tor136830 AssembleN PtCertZ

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
  (⟨false, [false, false, true, false]⟩, ⟨false, [false, true, true, false]⟩),
  (⟨false, [false, false, true, false]⟩, ⟨false, [false, true, true, true]⟩),
  (⟨false, [false, false, true, true]⟩, ⟨false, [false, true, true, false]⟩),
  (⟨false, [false, false, true, true]⟩, ⟨false, [false, true, true, true]⟩),
  (⟨false, [true, true, false, false]⟩, ⟨false, [true, true, true, false]⟩),
  (⟨false, [true, true, false, false]⟩, ⟨false, [true, true, true, true]⟩),
  (⟨false, [true, true, false, true]⟩, ⟨false, [true, true, true, false]⟩),
  (⟨false, [true, true, false, true]⟩, ⟨false, [true, true, true, true]⟩),
  (⟨false, [true, true, true, false]⟩, ⟨false, [true, false, false, false]⟩),
  (⟨false, [true, true, true, false]⟩, ⟨false, [true, false, false, true]⟩),
  (⟨false, [true, true, true, true]⟩, ⟨false, [true, false, false, false]⟩),
  (⟨false, [true, true, true, true]⟩, ⟨false, [true, false, false, true]⟩),
  (⟨true, [false, false, false, false]⟩, ⟨true, [true, true, true, false]⟩),
  (⟨true, [false, false, false, false]⟩, ⟨true, [true, true, true, true]⟩),
  (⟨true, [false, false, false, true]⟩, ⟨true, [true, true, true, false]⟩),
  (⟨true, [false, false, false, true]⟩, ⟨true, [true, true, true, true]⟩),
  (⟨true, [false, false, true, false]⟩, ⟨true, [true, false, false, false]⟩),
  (⟨true, [false, false, true, false]⟩, ⟨true, [true, false, false, true]⟩),
  (⟨true, [false, false, true, true]⟩, ⟨true, [true, false, false, false]⟩),
  (⟨true, [false, false, true, true]⟩, ⟨true, [true, false, false, true]⟩),
  (⟨true, [true, true, false, false]⟩, ⟨true, [false, false, false, false]⟩),
  (⟨true, [true, true, false, false]⟩, ⟨true, [false, false, false, true]⟩),
  (⟨true, [true, true, false, true]⟩, ⟨true, [false, false, false, false]⟩),
  (⟨true, [true, true, false, true]⟩, ⟨true, [false, false, false, true]⟩),
  (⟨true, [true, true, true, false]⟩, ⟨true, [false, true, true, false]⟩),
  (⟨true, [true, true, true, false]⟩, ⟨true, [false, true, true, true]⟩),
  (⟨true, [true, true, true, true]⟩, ⟨true, [false, true, true, false]⟩),
  (⟨true, [true, true, true, true]⟩, ⟨true, [false, true, true, true]⟩)]

def inV136830 (β β' : CL) : Bool := Vlist.any (fun p => beqCL p.1 β && beqCL p.2 β')

theorem vtor136830 : ∀ s t : Bool, inV136830 (tcA P136830 td136830 s t) (tcB P136830 td136830 s t) = true
  | false, false => rfl
  | true, false => rfl
  | false, true => rfl
  | true, true => rfl

def invChk (c c' : CL) : Bool :=
  allCL 4 (fun β => allCL 4 (fun β' => beqB (inV136830 (cxor β c) (cxor β' c')) (inV136830 β β')))

theorem inv_of_chk (c c' : CL) (h : invChk c c' = true) :
    ∀ β β' : CL, WF P136830 β → WF P136830 β' → inV136830 (cxor β c) (cxor β' c') = inV136830 β β' := fun β β' w w' =>
  beqB_eq _ _ (allCL_app P136830 _ (allCL_app P136830 _ h β w) β' w')

theorem ne_ofNat (k : Nat) : Int.ofNat (k + 1) ≠ 0 := fun h => Nat.noConfusion (Int.ofNat.inj h)

-- point 1: x = -72030
def tp1 : TP := ⟨PtCert.mkQ (-72030) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (31222800) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨true, [true, true, true, false]⟩, ⟨true, [false, true, true, false]⟩⟩
theorem ok1 : TPok n136830 P136830 inV136830 tp1 :=
  ⟨onE_of_intZ 136830 _ _ rfl, nd_ofZ 136830 _ rfl rfl rfl,
   hc_of_intZ 136830 P136830 _ (PtCert.mkQ (49) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (118) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 2: x = -74420
def tp2 : TP := ⟨PtCert.mkQ (-74420) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (31323500) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨true, [false, false, true, false]⟩, ⟨true, [true, false, false, false]⟩⟩
theorem ok2 : TPok n136830 P136830 inV136830 tp2 :=
  ⟨onE_of_intZ 136830 _ _ rfl, nd_ofZ 136830 _ rfl rfl rfl,
   hc_of_intZ 136830 P136830 _ (PtCert.mkQ (122) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (325) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 3: x = 15876841/36
def tp3 : TP := ⟨PtCert.mkQ (15876841) 36 (Nat.succ_pos 35) (-11) (4851257) rfl, PtCert.mkQ (-60140666411) 216 (Nat.succ_pos 215) (-37) (10301873413) rfl, ⟨false, [false, false, false, true]⟩, ⟨false, [false, false, false, true]⟩⟩
theorem ok3 : TPok n136830 P136830 inV136830 tp3 :=
  ⟨onE_of_intZ 136830 _ _ rfl, nd_ofZ 136830 _ rfl rfl rfl,
   hc_of_intZ 136830 P136830 _ (PtCert.mkQ (59) 6 (Nat.succ_pos 5) (-1) (10) rfl) (PtCert.mkQ (49) 6 (Nat.succ_pos 5) (1) (-8) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 4: x = -187142400/1369
def tp4 : TP := ⟨PtCert.mkQ (-187142400) 1369 (Nat.succ_pos 1368) (-397) (54269929) rfl, PtCert.mkQ (111645626400) 50653 (Nat.succ_pos 50652) (-10551) (23255740117) rfl, ⟨true, [false, false, false, false]⟩, ⟨true, [true, true, true, false]⟩⟩
theorem ok4 : TPok n136830 P136830 inV136830 tp4 :=
  ⟨onE_of_intZ 136830 _ _ rfl, nd_ofZ 136830 _ rfl rfl rfl,
   hc_of_intZ 136830 P136830 _ (PtCert.mkQ (13680) 37 (Nat.succ_pos 36) (11) (-4067) rfl) (PtCert.mkQ (3533) 37 (Nat.succ_pos 36) (-2) (191) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

end TP136830

#print axioms TP136830.beqB_eq
#print axioms TP136830.vtor136830
#print axioms TP136830.inv_of_chk
#print axioms TP136830.ne_ofNat
#print axioms TP136830.ok1
#print axioms TP136830.ok2
#print axioms TP136830.ok3
#print axioms TP136830.ok4
