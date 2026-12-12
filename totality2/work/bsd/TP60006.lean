/-
  bsd/TP60006.lean — T39 (goal G289f-4h-5e2/5e3): the image V of E_60006 (32 classes: three Rank3Cert points and E[2])
  and five translation points away from E[2] whose first coordinates span all 32 sign/prime classes, with their
  certificates (points and square roots from tools/g289f4h_tp.py, a computation tool; everything is rechecked here by rfl).
    beqB, beqL, beqCL, inV60006    V-membership by Boolean comparison (no decidability instances)
    vtor60006                       the classes of E[2] lie in V
    tp1 … tp5, ok1 … ok5           the translation points and AssembleN.TPok for each
  Lean 4 core plus bsd/AssembleN, bsd/Tor60006, bsd/PtCertZ.
-/
import bsd.AssembleN
import bsd.Tor60006
import bsd.PtCertZ

set_option maxRecDepth 100000

namespace TP60006
open DetChain LibRing LibRat LibInt QModel QCls SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN
  QModelZ TorGen Tor60006 AssembleN PtCertZ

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
  (⟨false, [false, false, true, false]⟩, ⟨false, [false, false, false, false]⟩),
  (⟨false, [false, false, true, false]⟩, ⟨false, [false, false, true, false]⟩),
  (⟨false, [false, true, false, true]⟩, ⟨false, [true, true, false, true]⟩),
  (⟨false, [false, true, false, true]⟩, ⟨false, [true, true, true, true]⟩),
  (⟨false, [false, true, true, true]⟩, ⟨false, [true, true, false, true]⟩),
  (⟨false, [false, true, true, true]⟩, ⟨false, [true, true, true, true]⟩),
  (⟨false, [true, false, false, false]⟩, ⟨false, [false, true, false, true]⟩),
  (⟨false, [true, false, false, false]⟩, ⟨false, [false, true, true, true]⟩),
  (⟨false, [true, false, true, false]⟩, ⟨false, [false, true, false, true]⟩),
  (⟨false, [true, false, true, false]⟩, ⟨false, [false, true, true, true]⟩),
  (⟨false, [true, true, false, true]⟩, ⟨false, [true, false, false, false]⟩),
  (⟨false, [true, true, false, true]⟩, ⟨false, [true, false, true, false]⟩),
  (⟨false, [true, true, true, true]⟩, ⟨false, [true, false, false, false]⟩),
  (⟨false, [true, true, true, true]⟩, ⟨false, [true, false, true, false]⟩),
  (⟨true, [false, false, false, false]⟩, ⟨true, [true, true, false, true]⟩),
  (⟨true, [false, false, false, false]⟩, ⟨true, [true, true, true, true]⟩),
  (⟨true, [false, false, true, false]⟩, ⟨true, [true, true, false, true]⟩),
  (⟨true, [false, false, true, false]⟩, ⟨true, [true, true, true, true]⟩),
  (⟨true, [false, true, false, true]⟩, ⟨true, [false, false, false, false]⟩),
  (⟨true, [false, true, false, true]⟩, ⟨true, [false, false, true, false]⟩),
  (⟨true, [false, true, true, true]⟩, ⟨true, [false, false, false, false]⟩),
  (⟨true, [false, true, true, true]⟩, ⟨true, [false, false, true, false]⟩),
  (⟨true, [true, false, false, false]⟩, ⟨true, [true, false, false, false]⟩),
  (⟨true, [true, false, false, false]⟩, ⟨true, [true, false, true, false]⟩),
  (⟨true, [true, false, true, false]⟩, ⟨true, [true, false, false, false]⟩),
  (⟨true, [true, false, true, false]⟩, ⟨true, [true, false, true, false]⟩),
  (⟨true, [true, true, false, true]⟩, ⟨true, [false, true, false, true]⟩),
  (⟨true, [true, true, false, true]⟩, ⟨true, [false, true, true, true]⟩),
  (⟨true, [true, true, true, true]⟩, ⟨true, [false, true, false, true]⟩),
  (⟨true, [true, true, true, true]⟩, ⟨true, [false, true, true, true]⟩)]

def inV60006 (β β' : CL) : Bool := Vlist.any (fun p => beqCL p.1 β && beqCL p.2 β')

theorem vtor60006 : ∀ s t : Bool, inV60006 (tcA P60006 td60006 s t) (tcB P60006 td60006 s t) = true
  | false, false => rfl
  | true, false => rfl
  | false, true => rfl
  | true, true => rfl

def invChk (c c' : CL) : Bool :=
  allCL 4 (fun β => allCL 4 (fun β' => beqB (inV60006 (cxor β c) (cxor β' c')) (inV60006 β β')))

theorem inv_of_chk (c c' : CL) (h : invChk c c' = true) :
    ∀ β β' : CL, WF P60006 β → WF P60006 β' → inV60006 (cxor β c) (cxor β' c') = inV60006 β β' := fun β β' w w' =>
  beqB_eq _ _ (allCL_app P60006 _ (allCL_app P60006 _ h β w) β' w')

theorem ne_ofNat (k : Nat) : Int.ofNat (k + 1) ≠ 0 := fun h => Nat.noConfusion (Int.ofNat.inj h)

-- point 1: x = -3362
def tp1 : TP := ⟨PtCert.mkQ (-3362) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (3473848) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨true, [true, false, false, false]⟩, ⟨true, [true, false, false, false]⟩⟩
theorem ok1 : TPok n60006 P60006 inV60006 tp1 :=
  ⟨onE_of_intZ 60006 _ _ rfl, nd_ofZ 60006 _ rfl rfl rfl,
   hc_of_intZ 60006 P60006 _ (PtCert.mkQ (41) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (178) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 2: x = 337842
def tp2 : TP := ⟨PtCert.mkQ (337842) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (193245624) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨false, [true, false, false, false]⟩, ⟨false, [false, true, false, true]⟩⟩
theorem ok2 : TPok n60006 P60006 inV60006 tp2 :=
  ⟨onE_of_intZ 60006 _ _ rfl, nd_ofZ 60006 _ rfl rfl rfl,
   hc_of_intZ 60006 P60006 _ (PtCert.mkQ (411) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (26) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 3: x = 5361193/4
def tp3 : TP := ⟨PtCert.mkQ (5361193) 4 (Nat.succ_pos 3) (1) (-1340298) rfl, PtCert.mkQ (12400993333) 8 (Nat.succ_pos 7) (-3) (4650372500) rfl, ⟨false, [false, false, true, false]⟩, ⟨false, [false, false, false, false]⟩⟩
theorem ok3 : TPok n60006 P60006 inV60006 tp3 :=
  ⟨onE_of_intZ 60006 _ _ rfl, nd_ofZ 60006 _ rfl rfl rfl,
   hc_of_intZ 60006 P60006 _ (PtCert.mkQ (271) 2 (Nat.succ_pos 1) (1) (-135) rfl) (PtCert.mkQ (2263) 2 (Nat.succ_pos 1) (1) (-1131) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 4: x = 14521452/169
def tp4 : TP := ⟨PtCert.mkQ (14521452) 169 (Nat.succ_pos 168) (4) (-343703) rfl, PtCert.mkQ (-39607920396) 2197 (Nat.succ_pos 2196) (-668) (12042826957) rfl, ⟨false, [false, true, true, true]⟩, ⟨false, [true, true, false, true]⟩⟩
theorem ok4 : TPok n60006 P60006 inV60006 tp4 :=
  ⟨onE_of_intZ 60006 _ _ rfl, nd_ofZ 60006 _ rfl rfl rfl,
   hc_of_intZ 60006 P60006 _ (PtCert.mkQ (22) 13 (Nat.succ_pos 12) (3) (-5) rfl) (PtCert.mkQ (73) 13 (Nat.succ_pos 12) (5) (-28) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

end TP60006

#print axioms TP60006.beqB_eq
#print axioms TP60006.vtor60006
#print axioms TP60006.inv_of_chk
#print axioms TP60006.ne_ofNat
#print axioms TP60006.ok1
#print axioms TP60006.ok2
#print axioms TP60006.ok3
#print axioms TP60006.ok4
