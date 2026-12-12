/-
  bsd/TP103309.lean — T39 (goal G289f-4h-5e2/5e3): the image V of E_103309 (32 classes: three Rank3Cert points and E[2])
  and five translation points away from E[2] whose first coordinates span all 32 sign/prime classes, with their
  certificates (points and square roots from tools/g289f4h_tp.py, a computation tool; everything is rechecked here by rfl).
    beqB, beqL, beqCL, inV103309    V-membership by Boolean comparison (no decidability instances)
    vtor103309                       the classes of E[2] lie in V
    tp1 … tp5, ok1 … ok5           the translation points and AssembleN.TPok for each
  Lean 4 core plus bsd/AssembleN, bsd/Tor103309, bsd/PtCertZ.
-/
import bsd.AssembleN
import bsd.Tor103309
import bsd.PtCertZ

set_option maxRecDepth 100000

namespace TP103309
open DetChain LibRing LibRat LibInt QModel QCls SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN
  QModelZ TorGen Tor103309 AssembleN PtCertZ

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
  (⟨false, [false, false, false, false]⟩, ⟨false, [false, true, false, false]⟩),
  (⟨false, [false, false, false, true]⟩, ⟨false, [false, false, true, false]⟩),
  (⟨false, [false, false, false, true]⟩, ⟨false, [false, true, true, false]⟩),
  (⟨false, [false, false, true, false]⟩, ⟨false, [true, false, true, false]⟩),
  (⟨false, [false, false, true, false]⟩, ⟨false, [true, true, true, false]⟩),
  (⟨false, [false, false, true, true]⟩, ⟨false, [true, false, false, false]⟩),
  (⟨false, [false, false, true, true]⟩, ⟨false, [true, true, false, false]⟩),
  (⟨false, [false, true, false, false]⟩, ⟨false, [false, false, false, false]⟩),
  (⟨false, [false, true, false, false]⟩, ⟨false, [false, true, false, false]⟩),
  (⟨false, [false, true, false, true]⟩, ⟨false, [false, false, true, false]⟩),
  (⟨false, [false, true, false, true]⟩, ⟨false, [false, true, true, false]⟩),
  (⟨false, [false, true, true, false]⟩, ⟨false, [true, false, true, false]⟩),
  (⟨false, [false, true, true, false]⟩, ⟨false, [true, true, true, false]⟩),
  (⟨false, [false, true, true, true]⟩, ⟨false, [true, false, false, false]⟩),
  (⟨false, [false, true, true, true]⟩, ⟨false, [true, true, false, false]⟩),
  (⟨true, [false, false, false, false]⟩, ⟨true, [false, false, true, true]⟩),
  (⟨true, [false, false, false, false]⟩, ⟨true, [false, true, true, true]⟩),
  (⟨true, [false, false, false, true]⟩, ⟨true, [false, false, false, true]⟩),
  (⟨true, [false, false, false, true]⟩, ⟨true, [false, true, false, true]⟩),
  (⟨true, [false, false, true, false]⟩, ⟨true, [true, false, false, true]⟩),
  (⟨true, [false, false, true, false]⟩, ⟨true, [true, true, false, true]⟩),
  (⟨true, [false, false, true, true]⟩, ⟨true, [true, false, true, true]⟩),
  (⟨true, [false, false, true, true]⟩, ⟨true, [true, true, true, true]⟩),
  (⟨true, [false, true, false, false]⟩, ⟨true, [false, false, true, true]⟩),
  (⟨true, [false, true, false, false]⟩, ⟨true, [false, true, true, true]⟩),
  (⟨true, [false, true, false, true]⟩, ⟨true, [false, false, false, true]⟩),
  (⟨true, [false, true, false, true]⟩, ⟨true, [false, true, false, true]⟩),
  (⟨true, [false, true, true, false]⟩, ⟨true, [true, false, false, true]⟩),
  (⟨true, [false, true, true, false]⟩, ⟨true, [true, true, false, true]⟩),
  (⟨true, [false, true, true, true]⟩, ⟨true, [true, false, true, true]⟩),
  (⟨true, [false, true, true, true]⟩, ⟨true, [true, true, true, true]⟩)]

def inV103309 (β β' : CL) : Bool := Vlist.any (fun p => beqCL p.1 β && beqCL p.2 β')

theorem vtor103309 : ∀ s t : Bool, inV103309 (tcA P103309 td103309 s t) (tcB P103309 td103309 s t) = true
  | false, false => rfl
  | true, false => rfl
  | false, true => rfl
  | true, true => rfl

def invChk (c c' : CL) : Bool :=
  allCL 4 (fun β => allCL 4 (fun β' => beqB (inV103309 (cxor β c) (cxor β' c')) (inV103309 β β')))

theorem inv_of_chk (c c' : CL) (h : invChk c c' = true) :
    ∀ β β' : CL, WF P103309 β → WF P103309 β' → inV103309 (cxor β c) (cxor β' c') = inV103309 β β' := fun β β' w w' =>
  beqB_eq _ _ (allCL_app P103309 _ (allCL_app P103309 _ h β w) β' w')

theorem ne_ofNat (k : Nat) : Int.ofNat (k + 1) ≠ 0 := fun h => Nat.noConfusion (Int.ofNat.inj h)

-- point 1: x = 5736688
def tp1 : TP := ⟨PtCert.mkQ (5736688) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (13737933588) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨false, [false, false, false, true]⟩, ⟨false, [false, false, true, false]⟩⟩
theorem ok1 : TPok n103309 P103309 inV103309 tp1 :=
  ⟨onE_of_intZ 103309 _ _ rfl, nd_ofZ 103309 _ rfl rfl rfl,
   hc_of_intZ 103309 P103309 _ (PtCert.mkQ (236) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (309) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 2: x = -29767/16
def tp2 : TP := ⟨PtCert.mkQ (-29767) 16 (Nat.succ_pos 15) (7) (-13023) rfl, PtCert.mkQ (285138093) 64 (Nat.succ_pos 63) (-27) (120292633) rfl, ⟨true, [false, false, false, true]⟩, ⟨true, [false, true, false, true]⟩⟩
theorem ok2 : TPok n103309 P103309 inV103309 tp2 :=
  ⟨onE_of_intZ 103309 _ _ rfl, nd_ofZ 103309 _ rfl rfl rfl,
   hc_of_intZ 103309 P103309 _ (PtCert.mkQ (17) 4 (Nat.succ_pos 3) (1) (-4) rfl) (PtCert.mkQ (31) 4 (Nat.succ_pos 3) (-1) (8) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 3: x = 963883/9
def tp3 : TP := ⟨PtCert.mkQ (963883) 9 (Nat.succ_pos 8) (1) (-107098) rfl, PtCert.mkQ (-249490232) 27 (Nat.succ_pos 26) (-1) (9240379) rfl, ⟨false, [false, true, true, false]⟩, ⟨false, [true, false, true, false]⟩⟩
theorem ok3 : TPok n103309 P103309 inV103309 tp3 :=
  ⟨onE_of_intZ 103309 _ _ rfl, nd_ofZ 103309 _ rfl rfl rfl,
   hc_of_intZ 103309 P103309 _ (PtCert.mkQ (31) 3 (Nat.succ_pos 2) (1) (-10) rfl) (PtCert.mkQ (17) 3 (Nat.succ_pos 2) (-1) (6) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 4: x = 3771297/16
def tp4 : TP := ⟨PtCert.mkQ (3771297) 16 (Nat.succ_pos 15) (1) (-235706) rfl, PtCert.mkQ (6582850959) 64 (Nat.succ_pos 63) (-17) (1748569786) rfl, ⟨false, [false, true, false, false]⟩, ⟨false, [false, true, false, false]⟩⟩
theorem ok4 : TPok n103309 P103309 inV103309 tp4 :=
  ⟨onE_of_intZ 103309 _ _ rfl, nd_ofZ 103309 _ rfl rfl rfl,
   hc_of_intZ 103309 P103309 _ (PtCert.mkQ (471) 4 (Nat.succ_pos 3) (-1) (118) rfl) (PtCert.mkQ (353) 4 (Nat.succ_pos 3) (1) (-88) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

end TP103309

#print axioms TP103309.beqB_eq
#print axioms TP103309.vtor103309
#print axioms TP103309.inv_of_chk
#print axioms TP103309.ne_ofNat
#print axioms TP103309.ok1
#print axioms TP103309.ok2
#print axioms TP103309.ok3
#print axioms TP103309.ok4
