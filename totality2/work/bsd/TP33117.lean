/-
  bsd/TP33117.lean — T39 (goal G289f-4h-5e2/5e3): the image V of E_33117 (32 classes: three Rank3Cert points and E[2])
  and five translation points away from E[2] whose first coordinates span all 32 sign/prime classes, with their
  certificates (points and square roots from tools/g289f4h_tp.py, a computation tool; everything is rechecked here by rfl).
    beqB, beqL, beqCL, inV33117    V-membership by Boolean comparison (no decidability instances)
    vtor33117                       the classes of E[2] lie in V
    tp1 … tp5, ok1 … ok5           the translation points and AssembleN.TPok for each
  Lean 4 core plus bsd/AssembleN, bsd/Tor33117, bsd/PtCertZ.
-/
import bsd.AssembleN
import bsd.Tor33117
import bsd.PtCertZ

set_option maxRecDepth 100000

namespace TP33117
open DetChain LibRing LibRat LibInt QModel QCls SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN
  QModelZ TorGen Tor33117 AssembleN PtCertZ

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
  (⟨false, [false, false, false, false, true]⟩, ⟨false, [true, true, true, false, true]⟩),
  (⟨false, [false, false, false, true, false]⟩, ⟨false, [true, false, true, true, true]⟩),
  (⟨false, [false, false, false, true, true]⟩, ⟨false, [false, true, false, true, false]⟩),
  (⟨false, [false, false, true, false, false]⟩, ⟨false, [false, false, true, false, false]⟩),
  (⟨false, [false, false, true, false, true]⟩, ⟨false, [true, true, false, false, true]⟩),
  (⟨false, [false, false, true, true, false]⟩, ⟨false, [true, false, false, true, true]⟩),
  (⟨false, [false, false, true, true, true]⟩, ⟨false, [false, true, true, true, false]⟩),
  (⟨false, [false, true, false, false, false]⟩, ⟨false, [true, true, true, true, false]⟩),
  (⟨false, [false, true, false, false, true]⟩, ⟨false, [false, false, false, true, true]⟩),
  (⟨false, [false, true, false, true, false]⟩, ⟨false, [false, true, false, false, true]⟩),
  (⟨false, [false, true, false, true, true]⟩, ⟨false, [true, false, true, false, false]⟩),
  (⟨false, [false, true, true, false, false]⟩, ⟨false, [true, true, false, true, false]⟩),
  (⟨false, [false, true, true, false, true]⟩, ⟨false, [false, false, true, true, true]⟩),
  (⟨false, [false, true, true, true, false]⟩, ⟨false, [false, true, true, false, true]⟩),
  (⟨false, [false, true, true, true, true]⟩, ⟨false, [true, false, false, false, false]⟩),
  (⟨true, [false, false, false, false, false]⟩, ⟨true, [false, true, true, true, true]⟩),
  (⟨true, [false, false, false, false, true]⟩, ⟨true, [true, false, false, true, false]⟩),
  (⟨true, [false, false, false, true, false]⟩, ⟨true, [true, true, false, false, false]⟩),
  (⟨true, [false, false, false, true, true]⟩, ⟨true, [false, false, true, false, true]⟩),
  (⟨true, [false, false, true, false, false]⟩, ⟨true, [false, true, false, true, true]⟩),
  (⟨true, [false, false, true, false, true]⟩, ⟨true, [true, false, true, true, false]⟩),
  (⟨true, [false, false, true, true, false]⟩, ⟨true, [true, true, true, false, false]⟩),
  (⟨true, [false, false, true, true, true]⟩, ⟨true, [false, false, false, false, true]⟩),
  (⟨true, [false, true, false, false, false]⟩, ⟨true, [true, false, false, false, true]⟩),
  (⟨true, [false, true, false, false, true]⟩, ⟨true, [false, true, true, false, false]⟩),
  (⟨true, [false, true, false, true, false]⟩, ⟨true, [false, false, true, true, false]⟩),
  (⟨true, [false, true, false, true, true]⟩, ⟨true, [true, true, false, true, true]⟩),
  (⟨true, [false, true, true, false, false]⟩, ⟨true, [true, false, true, false, true]⟩),
  (⟨true, [false, true, true, false, true]⟩, ⟨true, [false, true, false, false, false]⟩),
  (⟨true, [false, true, true, true, false]⟩, ⟨true, [false, false, false, true, false]⟩),
  (⟨true, [false, true, true, true, true]⟩, ⟨true, [true, true, true, true, true]⟩)]

def inV33117 (β β' : CL) : Bool := Vlist.any (fun p => beqCL p.1 β && beqCL p.2 β')

theorem vtor33117 : ∀ s t : Bool, inV33117 (tcA P33117 td33117 s t) (tcB P33117 td33117 s t) = true
  | false, false => rfl
  | true, false => rfl
  | false, true => rfl
  | true, true => rfl

def invChk (c c' : CL) : Bool :=
  allCL 5 (fun β => allCL 5 (fun β' => beqB (inV33117 (cxor β c) (cxor β' c')) (inV33117 β β')))

theorem inv_of_chk (c c' : CL) (h : invChk c c' = true) :
    ∀ β β' : CL, WF P33117 β → WF P33117 β' → inV33117 (cxor β c) (cxor β' c') = inV33117 β β' := fun β β' w w' =>
  beqB_eq _ _ (allCL_app P33117 _ (allCL_app P33117 _ h β w) β' w')

theorem ne_ofNat (k : Nat) : Int.ofNat (k + 1) ≠ 0 := fun h => Nat.noConfusion (Int.ofNat.inj h)

-- point 1: x = 53067
def tp1 : TP := ⟨PtCert.mkQ (53067) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (9552060) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨false, [false, true, false, false, false]⟩, ⟨false, [true, true, true, true, false]⟩⟩
theorem ok1 : TPok n33117 P33117 inV33117 tp1 :=
  ⟨onE_of_intZ 33117 _ _ rfl, nd_ofZ 33117 _ rfl rfl rfl,
   hc_of_intZ 33117 P33117 _ (PtCert.mkQ (133) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (5) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 2: x = -20667
def tp2 : TP := ⟨PtCert.mkQ (-20667) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (3720060) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨true, [false, true, false, false, false]⟩, ⟨true, [true, false, false, false, true]⟩⟩
theorem ok2 : TPok n33117 P33117 inV33117 tp2 :=
  ⟨onE_of_intZ 33117 _ _ rfl, nd_ofZ 33117 _ rfl rfl rfl,
   hc_of_intZ 33117 P33117 _ (PtCert.mkQ (83) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (18) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 3: x = 621628/9
def tp3 : TP := ⟨PtCert.mkQ (621628) 9 (Nat.succ_pos 8) (4) (-276279) rfl, PtCert.mkQ (430101910) 27 (Nat.succ_pos 26) (-8) (127437603) rfl, ⟨false, [false, false, true, false, false]⟩, ⟨false, [false, false, true, false, false]⟩⟩
theorem ok3 : TPok n33117 P33117 inV33117 tp3 :=
  ⟨onE_of_intZ 33117 _ _ rfl, nd_ofZ 33117 _ rfl rfl rfl,
   hc_of_intZ 33117 P33117 _ (PtCert.mkQ (298) 3 (Nat.succ_pos 2) (1) (-99) rfl) (PtCert.mkQ (215) 3 (Nat.succ_pos 2) (-1) (72) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 4: x = -636291/25
def tp4 : TP := ⟨PtCert.mkQ (-636291) 25 (Nat.succ_pos 24) (11) (-279968) rfl, PtCert.mkQ (422538948) 125 (Nat.succ_pos 124) (12) (-40563739) rfl, ⟨true, [false, false, false, true, false]⟩, ⟨true, [true, true, false, false, false]⟩⟩
theorem ok4 : TPok n33117 P33117 inV33117 tp4 :=
  ⟨onE_of_intZ 33117 _ _ rfl, nd_ofZ 33117 _ rfl rfl rfl,
   hc_of_intZ 33117 P33117 _ (PtCert.mkQ (183) 5 (Nat.succ_pos 4) (2) (-73) rfl) (PtCert.mkQ (494) 5 (Nat.succ_pos 4) (-1) (99) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 5: x = -275975/36
def tp5 : TP := ⟨PtCert.mkQ (-275975) 36 (Nat.succ_pos 35) (-1) (7666) rfl, PtCert.mkQ (-609297605) 216 (Nat.succ_pos 215) (53) (-149503579) rfl, ⟨true, [false, false, true, true, true]⟩, ⟨true, [false, false, false, false, true]⟩⟩
theorem ok5 : TPok n33117 P33117 inV33117 tp5 :=
  ⟨onE_of_intZ 33117 _ _ rfl, nd_ofZ 33117 _ rfl rfl rfl,
   hc_of_intZ 33117 P33117 _ (PtCert.mkQ (5) 6 (Nat.succ_pos 5) (-1) (1) rfl) (PtCert.mkQ (133) 6 (Nat.succ_pos 5) (1) (-22) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

end TP33117

#print axioms TP33117.beqB_eq
#print axioms TP33117.vtor33117
#print axioms TP33117.inv_of_chk
#print axioms TP33117.ne_ofNat
#print axioms TP33117.ok1
#print axioms TP33117.ok2
#print axioms TP33117.ok3
#print axioms TP33117.ok4
#print axioms TP33117.ok5
