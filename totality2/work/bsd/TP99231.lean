/-
  bsd/TP99231.lean — T39 (goal G289f-4h-5e2/5e3): the image V of E_99231 (32 classes: three Rank3Cert points and E[2])
  and five translation points away from E[2] whose first coordinates span all 32 sign/prime classes, with their
  certificates (points and square roots from tools/g289f4h_tp.py, a computation tool; everything is rechecked here by rfl).
    beqB, beqL, beqCL, inV99231    V-membership by Boolean comparison (no decidability instances)
    vtor99231                       the classes of E[2] lie in V
    tp1 … tp5, ok1 … ok5           the translation points and AssembleN.TPok for each
  Lean 4 core plus bsd/AssembleN, bsd/Tor99231, bsd/PtCertZ.
-/
import bsd.AssembleN
import bsd.Tor99231
import bsd.PtCertZ

set_option maxRecDepth 100000

namespace TP99231
open DetChain LibRing LibRat LibInt QModel QCls SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN
  QModelZ TorGen Tor99231 AssembleN PtCertZ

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
  (⟨false, [false, false, false, false, false]⟩, ⟨false, [false, false, false, false, true]⟩),
  (⟨false, [false, false, false, false, true]⟩, ⟨false, [false, false, false, false, false]⟩),
  (⟨false, [false, false, false, false, true]⟩, ⟨false, [false, false, false, false, true]⟩),
  (⟨false, [false, false, false, true, false]⟩, ⟨false, [false, false, false, false, false]⟩),
  (⟨false, [false, false, false, true, false]⟩, ⟨false, [false, false, false, false, true]⟩),
  (⟨false, [false, false, false, true, true]⟩, ⟨false, [false, false, false, false, false]⟩),
  (⟨false, [false, false, false, true, true]⟩, ⟨false, [false, false, false, false, true]⟩),
  (⟨false, [false, true, true, false, false]⟩, ⟨false, [true, false, false, false, false]⟩),
  (⟨false, [false, true, true, false, false]⟩, ⟨false, [true, false, false, false, true]⟩),
  (⟨false, [false, true, true, false, true]⟩, ⟨false, [true, false, false, false, false]⟩),
  (⟨false, [false, true, true, false, true]⟩, ⟨false, [true, false, false, false, true]⟩),
  (⟨false, [false, true, true, true, false]⟩, ⟨false, [true, false, false, false, false]⟩),
  (⟨false, [false, true, true, true, false]⟩, ⟨false, [true, false, false, false, true]⟩),
  (⟨false, [false, true, true, true, true]⟩, ⟨false, [true, false, false, false, false]⟩),
  (⟨false, [false, true, true, true, true]⟩, ⟨false, [true, false, false, false, true]⟩),
  (⟨true, [false, false, false, false, false]⟩, ⟨true, [false, true, true, true, false]⟩),
  (⟨true, [false, false, false, false, false]⟩, ⟨true, [false, true, true, true, true]⟩),
  (⟨true, [false, false, false, false, true]⟩, ⟨true, [false, true, true, true, false]⟩),
  (⟨true, [false, false, false, false, true]⟩, ⟨true, [false, true, true, true, true]⟩),
  (⟨true, [false, false, false, true, false]⟩, ⟨true, [false, true, true, true, false]⟩),
  (⟨true, [false, false, false, true, false]⟩, ⟨true, [false, true, true, true, true]⟩),
  (⟨true, [false, false, false, true, true]⟩, ⟨true, [false, true, true, true, false]⟩),
  (⟨true, [false, false, false, true, true]⟩, ⟨true, [false, true, true, true, true]⟩),
  (⟨true, [false, true, true, false, false]⟩, ⟨true, [true, true, true, true, false]⟩),
  (⟨true, [false, true, true, false, false]⟩, ⟨true, [true, true, true, true, true]⟩),
  (⟨true, [false, true, true, false, true]⟩, ⟨true, [true, true, true, true, false]⟩),
  (⟨true, [false, true, true, false, true]⟩, ⟨true, [true, true, true, true, true]⟩),
  (⟨true, [false, true, true, true, false]⟩, ⟨true, [true, true, true, true, false]⟩),
  (⟨true, [false, true, true, true, false]⟩, ⟨true, [true, true, true, true, true]⟩),
  (⟨true, [false, true, true, true, true]⟩, ⟨true, [true, true, true, true, false]⟩),
  (⟨true, [false, true, true, true, true]⟩, ⟨true, [true, true, true, true, true]⟩)]

def inV99231 (β β' : CL) : Bool := Vlist.any (fun p => beqCL p.1 β && beqCL p.2 β')

theorem vtor99231 : ∀ s t : Bool, inV99231 (tcA P99231 td99231 s t) (tcB P99231 td99231 s t) = true
  | false, false => rfl
  | true, false => rfl
  | false, true => rfl
  | true, true => rfl

def invChk (c c' : CL) : Bool :=
  allCL 5 (fun β => allCL 5 (fun β' => beqB (inV99231 (cxor β c) (cxor β' c')) (inV99231 β β')))

theorem inv_of_chk (c c' : CL) (h : invChk c c' = true) :
    ∀ β β' : CL, WF P99231 β → WF P99231 β' → inV99231 (cxor β c) (cxor β' c') = inV99231 β β' := fun β β' w w' =>
  beqB_eq _ _ (allCL_app P99231 _ (allCL_app P99231 _ h β w) β' w')

theorem ne_ofNat (k : Nat) : Int.ofNat (k + 1) ≠ 0 := fun h => Nat.noConfusion (Int.ofNat.inj h)

-- point 1: x = -31713
def tp1 : TP := ⟨PtCert.mkQ (-31713) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (16744464) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨true, [false, true, true, false, false]⟩, ⟨true, [true, true, true, true, false]⟩⟩
theorem ok1 : TPok n99231 P99231 inV99231 tp1 :=
  ⟨onE_of_intZ 99231 _ _ rfl, nd_ofZ 99231 _ rfl rfl rfl,
   hc_of_intZ 99231 P99231 _ (PtCert.mkQ (31) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (8) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 2: x = 205953
def tp2 : TP := ⟨PtCert.mkQ (205953) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (81901512) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨false, [false, true, true, false, false]⟩, ⟨false, [true, false, false, false, false]⟩⟩
theorem ok2 : TPok n99231 P99231 inV99231 tp2 :=
  ⟨onE_of_intZ 99231 _ _ rfl, nd_ofZ 99231 _ rfl rfl rfl,
   hc_of_intZ 99231 P99231 _ (PtCert.mkQ (79) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (231) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 3: x = 192448
def tp3 : TP := ⟨PtCert.mkQ (192448) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (-72336392) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨false, [false, false, false, true, true]⟩, ⟨false, [false, false, false, false, true]⟩⟩
theorem ok3 : TPok n99231 P99231 inV99231 tp3 :=
  ⟨onE_of_intZ 99231 _ _ rfl, nd_ofZ 99231 _ rfl rfl rfl,
   hc_of_intZ 99231 P99231 _ (PtCert.mkQ (8) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (31) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 4: x = 607600
def tp4 : TP := ⟨PtCert.mkQ (607600) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (467257420) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨false, [false, false, false, true, false]⟩, ⟨false, [false, false, false, false, false]⟩⟩
theorem ok4 : TPok n99231 P99231 inV99231 tp4 :=
  ⟨onE_of_intZ 99231 _ _ rfl, nd_ofZ 99231 _ rfl rfl rfl,
   hc_of_intZ 99231 P99231 _ (PtCert.mkQ (140) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (713) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

end TP99231

#print axioms TP99231.beqB_eq
#print axioms TP99231.vtor99231
#print axioms TP99231.inv_of_chk
#print axioms TP99231.ne_ofNat
#print axioms TP99231.ok1
#print axioms TP99231.ok2
#print axioms TP99231.ok3
#print axioms TP99231.ok4
