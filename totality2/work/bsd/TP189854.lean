/-
  bsd/TP189854.lean — T39 (goal G289f-4h-5e2/5e3): the image V of E_189854 (32 classes: three Rank3Cert points and E[2])
  and five translation points away from E[2] whose first coordinates span all 32 sign/prime classes, with their
  certificates (points and square roots from tools/g289f4h_tp.py, a computation tool; everything is rechecked here by rfl).
    beqB, beqL, beqCL, inV189854    V-membership by Boolean comparison (no decidability instances)
    vtor189854                       the classes of E[2] lie in V
    tp1 … tp5, ok1 … ok5           the translation points and AssembleN.TPok for each
  Lean 4 core plus bsd/AssembleN, bsd/Tor189854, bsd/PtCertZ.
-/
import bsd.AssembleN
import bsd.Tor189854
import bsd.PtCertZ

set_option maxRecDepth 100000

namespace TP189854
open DetChain LibRing LibRat LibInt QModel QCls SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN
  QModelZ TorGen Tor189854 AssembleN PtCertZ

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
  (⟨false, [false, false, false, true]⟩, ⟨false, [true, false, false, false]⟩),
  (⟨false, [false, false, true, false]⟩, ⟨false, [true, false, true, true]⟩),
  (⟨false, [false, false, true, true]⟩, ⟨false, [false, false, true, true]⟩),
  (⟨false, [false, true, false, false]⟩, ⟨false, [true, false, true, true]⟩),
  (⟨false, [false, true, false, true]⟩, ⟨false, [false, false, true, true]⟩),
  (⟨false, [false, true, true, false]⟩, ⟨false, [false, false, false, false]⟩),
  (⟨false, [false, true, true, true]⟩, ⟨false, [true, false, false, false]⟩),
  (⟨false, [true, false, false, false]⟩, ⟨false, [false, false, false, false]⟩),
  (⟨false, [true, false, false, true]⟩, ⟨false, [true, false, false, false]⟩),
  (⟨false, [true, false, true, false]⟩, ⟨false, [true, false, true, true]⟩),
  (⟨false, [true, false, true, true]⟩, ⟨false, [false, false, true, true]⟩),
  (⟨false, [true, true, false, false]⟩, ⟨false, [true, false, true, true]⟩),
  (⟨false, [true, true, false, true]⟩, ⟨false, [false, false, true, true]⟩),
  (⟨false, [true, true, true, false]⟩, ⟨false, [false, false, false, false]⟩),
  (⟨false, [true, true, true, true]⟩, ⟨false, [true, false, false, false]⟩),
  (⟨true, [false, false, false, false]⟩, ⟨true, [true, true, true, true]⟩),
  (⟨true, [false, false, false, true]⟩, ⟨true, [false, true, true, true]⟩),
  (⟨true, [false, false, true, false]⟩, ⟨true, [false, true, false, false]⟩),
  (⟨true, [false, false, true, true]⟩, ⟨true, [true, true, false, false]⟩),
  (⟨true, [false, true, false, false]⟩, ⟨true, [false, true, false, false]⟩),
  (⟨true, [false, true, false, true]⟩, ⟨true, [true, true, false, false]⟩),
  (⟨true, [false, true, true, false]⟩, ⟨true, [true, true, true, true]⟩),
  (⟨true, [false, true, true, true]⟩, ⟨true, [false, true, true, true]⟩),
  (⟨true, [true, false, false, false]⟩, ⟨true, [true, true, true, true]⟩),
  (⟨true, [true, false, false, true]⟩, ⟨true, [false, true, true, true]⟩),
  (⟨true, [true, false, true, false]⟩, ⟨true, [false, true, false, false]⟩),
  (⟨true, [true, false, true, true]⟩, ⟨true, [true, true, false, false]⟩),
  (⟨true, [true, true, false, false]⟩, ⟨true, [false, true, false, false]⟩),
  (⟨true, [true, true, false, true]⟩, ⟨true, [true, true, false, false]⟩),
  (⟨true, [true, true, true, false]⟩, ⟨true, [true, true, true, true]⟩),
  (⟨true, [true, true, true, true]⟩, ⟨true, [false, true, true, true]⟩)]

def inV189854 (β β' : CL) : Bool := Vlist.any (fun p => beqCL p.1 β && beqCL p.2 β')

theorem vtor189854 : ∀ s t : Bool, inV189854 (tcA P189854 td189854 s t) (tcB P189854 td189854 s t) = true
  | false, false => rfl
  | true, false => rfl
  | false, true => rfl
  | true, true => rfl

def invChk (c c' : CL) : Bool :=
  allCL 4 (fun β => allCL 4 (fun β' => beqB (inV189854 (cxor β c) (cxor β' c')) (inV189854 β β')))

theorem inv_of_chk (c c' : CL) (h : invChk c c' = true) :
    ∀ β β' : CL, WF P189854 β → WF P189854 β' → inV189854 (cxor β c) (cxor β' c') = inV189854 β β' := fun β β' w w' =>
  beqB_eq _ _ (allCL_app P189854 _ (allCL_app P189854 _ h β w) β' w')

theorem ne_ofNat (k : Nat) : Int.ofNat (k + 1) ≠ 0 := fun h => Nat.noConfusion (Int.ofNat.inj h)

-- point 1: x = -62846
def tp1 : TP := ⟨PtCert.mkQ (-62846) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (44911440) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨true, [true, true, false, false]⟩, ⟨true, [false, true, false, false]⟩⟩
theorem ok1 : TPok n189854 P189854 inV189854 tp1 :=
  ⟨onE_of_intZ 189854 _ _ rfl, nd_ofZ 189854 _ rfl rfl rfl,
   hc_of_intZ 189854 P189854 _ (PtCert.mkQ (67) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (190) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 2: x = 801378
def tp2 : TP := ⟨PtCert.mkQ (801378) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (696968448) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨false, [true, false, false, false]⟩, ⟨false, [false, false, false, false]⟩⟩
theorem ok2 : TPok n189854 P189854 inV189854 tp2 :=
  ⟨onE_of_intZ 189854 _ _ rfl, nd_ofZ 189854 _ rfl rfl rfl,
   hc_of_intZ 189854 P189854 _ (PtCert.mkQ (633) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (782) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 3: x = 72145017/4
def tp3 : TP := ⟨PtCert.mkQ (72145017) 4 (Nat.succ_pos 3) (1) (-18036254) rfl, PtCert.mkQ (612753003219) 8 (Nat.succ_pos 7) (3) (-229782376207) rfl, ⟨false, [false, true, true, false]⟩, ⟨false, [false, false, false, false]⟩⟩
theorem ok3 : TPok n189854 P189854 inV189854 tp3 :=
  ⟨onE_of_intZ 189854 _ _ rfl, nd_ofZ 189854 _ rfl rfl rfl,
   hc_of_intZ 189854 P189854 _ (PtCert.mkQ (381) 2 (Nat.succ_pos 1) (1) (-190) rfl) (PtCert.mkQ (8449) 2 (Nat.succ_pos 1) (1) (-4224) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 4: x = -601650/169
def tp4 : TP := ⟨PtCert.mkQ (-601650) 169 (Nat.succ_pos 168) (17) (-60521) rfl, PtCert.mkQ (-24882960480) 2197 (Nat.succ_pos 2196) (-428) (4847477053) rfl, ⟨true, [true, true, false, true]⟩, ⟨true, [true, true, false, false]⟩⟩
theorem ok4 : TPok n189854 P189854 inV189854 tp4 :=
  ⟨onE_of_intZ 189854 _ _ rfl, nd_ofZ 189854 _ rfl rfl rfl,
   hc_of_intZ 189854 P189854 _ (PtCert.mkQ (15) 13 (Nat.succ_pos 12) (-6) (7) rfl) (PtCert.mkQ (1528) 13 (Nat.succ_pos 12) (2) (-235) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 5: x = 165769664/841
def tp5 : TP := ⟨PtCert.mkQ (165769664) 841 (Nat.succ_pos 840) (71) (-13994823) rfl, PtCert.mkQ (573770249520) 24389 (Nat.succ_pos 24388) (6452) (-151788332851) rfl, ⟨false, [false, false, true, false]⟩, ⟨false, [true, false, true, true]⟩⟩
theorem ok5 : TPok n189854 P189854 inV189854 tp5 :=
  ⟨onE_of_intZ 189854 _ _ rfl, nd_ofZ 189854 _ rfl rfl rfl,
   hc_of_intZ 189854 P189854 _ (PtCert.mkQ (1528) 29 (Nat.succ_pos 28) (-13) (685) rfl) (PtCert.mkQ (15) 29 (Nat.succ_pos 28) (2) (-1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

end TP189854

#print axioms TP189854.beqB_eq
#print axioms TP189854.vtor189854
#print axioms TP189854.inv_of_chk
#print axioms TP189854.ne_ofNat
#print axioms TP189854.ok1
#print axioms TP189854.ok2
#print axioms TP189854.ok3
#print axioms TP189854.ok4
#print axioms TP189854.ok5
