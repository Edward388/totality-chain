/-
  bsd/TP90597.lean — T39 (goal G289f-4h-5e2/5e3): the image V of E_90597 (32 classes: three Rank3Cert points and E[2])
  and five translation points away from E[2] whose first coordinates span all 32 sign/prime classes, with their
  certificates (points and square roots from tools/g289f4h_tp.py, a computation tool; everything is rechecked here by rfl).
    beqB, beqL, beqCL, inV90597    V-membership by Boolean comparison (no decidability instances)
    vtor90597                       the classes of E[2] lie in V
    tp1 … tp5, ok1 … ok5           the translation points and AssembleN.TPok for each
  Lean 4 core plus bsd/AssembleN, bsd/Tor90597, bsd/PtCertZ.
-/
import bsd.AssembleN
import bsd.Tor90597
import bsd.PtCertZ

set_option maxRecDepth 100000

namespace TP90597
open DetChain LibRing LibRat LibInt QModel QCls SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN
  QModelZ TorGen Tor90597 AssembleN PtCertZ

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
  (⟨false, [false, false, false, false, false]⟩, ⟨false, [false, false, true, false, false]⟩),
  (⟨false, [false, false, false, true, false]⟩, ⟨false, [false, true, false, false, true]⟩),
  (⟨false, [false, false, false, true, false]⟩, ⟨false, [false, true, true, false, true]⟩),
  (⟨false, [false, false, true, false, false]⟩, ⟨false, [true, false, false, false, true]⟩),
  (⟨false, [false, false, true, false, false]⟩, ⟨false, [true, false, true, false, true]⟩),
  (⟨false, [false, false, true, true, false]⟩, ⟨false, [true, true, false, false, false]⟩),
  (⟨false, [false, false, true, true, false]⟩, ⟨false, [true, true, true, false, false]⟩),
  (⟨false, [false, true, false, false, true]⟩, ⟨false, [false, true, false, false, false]⟩),
  (⟨false, [false, true, false, false, true]⟩, ⟨false, [false, true, true, false, false]⟩),
  (⟨false, [false, true, false, true, true]⟩, ⟨false, [false, false, false, false, true]⟩),
  (⟨false, [false, true, false, true, true]⟩, ⟨false, [false, false, true, false, true]⟩),
  (⟨false, [false, true, true, false, true]⟩, ⟨false, [true, true, false, false, true]⟩),
  (⟨false, [false, true, true, false, true]⟩, ⟨false, [true, true, true, false, true]⟩),
  (⟨false, [false, true, true, true, true]⟩, ⟨false, [true, false, false, false, false]⟩),
  (⟨false, [false, true, true, true, true]⟩, ⟨false, [true, false, true, false, false]⟩),
  (⟨true, [false, false, false, false, false]⟩, ⟨true, [false, true, false, true, true]⟩),
  (⟨true, [false, false, false, false, false]⟩, ⟨true, [false, true, true, true, true]⟩),
  (⟨true, [false, false, false, true, false]⟩, ⟨true, [false, false, false, true, false]⟩),
  (⟨true, [false, false, false, true, false]⟩, ⟨true, [false, false, true, true, false]⟩),
  (⟨true, [false, false, true, false, false]⟩, ⟨true, [true, true, false, true, false]⟩),
  (⟨true, [false, false, true, false, false]⟩, ⟨true, [true, true, true, true, false]⟩),
  (⟨true, [false, false, true, true, false]⟩, ⟨true, [true, false, false, true, true]⟩),
  (⟨true, [false, false, true, true, false]⟩, ⟨true, [true, false, true, true, true]⟩),
  (⟨true, [false, true, false, false, true]⟩, ⟨true, [false, false, false, true, true]⟩),
  (⟨true, [false, true, false, false, true]⟩, ⟨true, [false, false, true, true, true]⟩),
  (⟨true, [false, true, false, true, true]⟩, ⟨true, [false, true, false, true, false]⟩),
  (⟨true, [false, true, false, true, true]⟩, ⟨true, [false, true, true, true, false]⟩),
  (⟨true, [false, true, true, false, true]⟩, ⟨true, [true, false, false, true, false]⟩),
  (⟨true, [false, true, true, false, true]⟩, ⟨true, [true, false, true, true, false]⟩),
  (⟨true, [false, true, true, true, true]⟩, ⟨true, [true, true, false, true, true]⟩),
  (⟨true, [false, true, true, true, true]⟩, ⟨true, [true, true, true, true, true]⟩)]

def inV90597 (β β' : CL) : Bool := Vlist.any (fun p => beqCL p.1 β && beqCL p.2 β')

theorem vtor90597 : ∀ s t : Bool, inV90597 (tcA P90597 td90597 s t) (tcB P90597 td90597 s t) = true
  | false, false => rfl
  | true, false => rfl
  | false, true => rfl
  | true, true => rfl

def invChk (c c' : CL) : Bool :=
  allCL 5 (fun β => allCL 5 (fun β' => beqB (inV90597 (cxor β c) (cxor β' c')) (inV90597 β β')))

theorem inv_of_chk (c c' : CL) (h : invChk c c' = true) :
    ∀ β β' : CL, WF P90597 β → WF P90597 β' → inV90597 (cxor β c) (cxor β' c') = inV90597 β β' := fun β β' w w' =>
  beqB_eq _ _ (allCL_app P90597 _ (allCL_app P90597 _ h β w) β' w')

theorem ne_ofNat (k : Nat) : Int.ofNat (k + 1) ≠ 0 := fun h => Nat.noConfusion (Int.ofNat.inj h)

-- point 1: x = -190463/4
def tp1 : TP := ⟨PtCert.mkQ (-190463) 4 (Nat.succ_pos 3) (-1) (47616) rfl, PtCert.mkQ (134548505) 8 (Nat.succ_pos 7) (1) (-16818563) rfl, ⟨true, [false, false, false, true, false]⟩, ⟨true, [false, false, true, true, false]⟩⟩
theorem ok1 : TPok n90597 P90597 inV90597 tp1 :=
  ⟨onE_of_intZ 90597 _ _ rfl, nd_ofZ 90597 _ rfl rfl rfl,
   hc_of_intZ 90597 P90597 _ (PtCert.mkQ (91) 2 (Nat.succ_pos 1) (1) (-45) rfl) (PtCert.mkQ (43) 2 (Nat.succ_pos 1) (1) (-21) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 2: x = 496412475
def tp2 : TP := ⟨PtCert.mkQ (496412475) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (-11060226557640) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨false, [false, true, true, false, true]⟩, ⟨false, [true, true, true, false, true]⟩⟩
theorem ok2 : TPok n90597 P90597 inV90597 tp2 :=
  ⟨onE_of_intZ 90597 _ _ rfl, nd_ofZ 90597 _ rfl rfl rfl,
   hc_of_intZ 90597 P90597 _ (PtCert.mkQ (355) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (251) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 3: x = 8446428/49
def tp3 : TP := ⟨PtCert.mkQ (8446428) 49 (Nat.succ_pos 48) (-12) (2068513) rfl, PtCert.mkQ (20883793230) 343 (Nat.succ_pos 342) (104) (-6332112233) rfl, ⟨false, [false, false, false, true, false]⟩, ⟨false, [false, true, false, false, true]⟩⟩
theorem ok3 : TPok n90597 P90597 inV90597 tp3 :=
  ⟨onE_of_intZ 90597 _ _ rfl, nd_ofZ 90597 _ rfl rfl rfl,
   hc_of_intZ 90597 P90597 _ (PtCert.mkQ (606) 7 (Nat.succ_pos 6) (2) (-173) rfl) (PtCert.mkQ (115) 7 (Nat.succ_pos 6) (-2) (33) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 4: x = -17887077/841
def tp4 : TP := ⟨PtCert.mkQ (-17887077) 841 (Nat.succ_pos 840) (-83) (1765312) rfl, PtCert.mkQ (313234283700) 24389 (Nat.succ_pos 24388) (12055) (-154825506991) rfl, ⟨true, [false, false, true, false, false]⟩, ⟨true, [true, true, true, true, false]⟩⟩
theorem ok4 : TPok n90597 P90597 inV90597 tp4 :=
  ⟨onE_of_intZ 90597 _ _ rfl, nd_ofZ 90597 _ rfl rfl rfl,
   hc_of_intZ 90597 P90597 _ (PtCert.mkQ (1173) 29 (Nat.succ_pos 28) (9) (-364) rfl) (PtCert.mkQ (229) 29 (Nat.succ_pos 28) (-10) (79) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

end TP90597

#print axioms TP90597.beqB_eq
#print axioms TP90597.vtor90597
#print axioms TP90597.inv_of_chk
#print axioms TP90597.ne_ofNat
#print axioms TP90597.ok1
#print axioms TP90597.ok2
#print axioms TP90597.ok3
#print axioms TP90597.ok4
