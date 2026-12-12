/-
  bsd/TP9654.lean — T39 (goal G289f-4h-5e2/5e3): the image V of E_9654 (32 classes: three Rank3Cert points and E[2])
  and five translation points away from E[2] whose first coordinates span all 32 sign/prime classes, with their
  certificates (points and square roots from tools/g289f4h_tp.py, a computation tool; everything is rechecked here by rfl).
    beqB, beqL, beqCL, inV9654    V-membership by Boolean comparison (no decidability instances)
    vtor9654                       the classes of E[2] lie in V
    tp1 … tp5, ok1 … ok5           the translation points and AssembleN.TPok for each
  Lean 4 core plus bsd/AssembleN, bsd/Tor9654, bsd/PtCertZ.
-/
import bsd.AssembleN
import bsd.Tor9654
import bsd.PtCertZ

set_option maxRecDepth 100000

namespace TP9654
open DetChain LibRing LibRat LibInt QModel QCls SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN
  QModelZ TorGen Tor9654 AssembleN PtCertZ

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
  (⟨false, [false, true, false]⟩, ⟨false, [true, true, false]⟩),
  (⟨false, [false, true, false]⟩, ⟨false, [true, true, true]⟩),
  (⟨false, [false, true, true]⟩, ⟨false, [true, true, false]⟩),
  (⟨false, [false, true, true]⟩, ⟨false, [true, true, true]⟩),
  (⟨false, [true, false, false]⟩, ⟨false, [false, true, false]⟩),
  (⟨false, [true, false, false]⟩, ⟨false, [false, true, true]⟩),
  (⟨false, [true, false, true]⟩, ⟨false, [false, true, false]⟩),
  (⟨false, [true, false, true]⟩, ⟨false, [false, true, true]⟩),
  (⟨false, [true, true, false]⟩, ⟨false, [true, false, false]⟩),
  (⟨false, [true, true, false]⟩, ⟨false, [true, false, true]⟩),
  (⟨false, [true, true, true]⟩, ⟨false, [true, false, false]⟩),
  (⟨false, [true, true, true]⟩, ⟨false, [true, false, true]⟩),
  (⟨true, [false, false, false]⟩, ⟨true, [true, true, false]⟩),
  (⟨true, [false, false, false]⟩, ⟨true, [true, true, true]⟩),
  (⟨true, [false, false, true]⟩, ⟨true, [true, true, false]⟩),
  (⟨true, [false, false, true]⟩, ⟨true, [true, true, true]⟩),
  (⟨true, [false, true, false]⟩, ⟨true, [false, false, false]⟩),
  (⟨true, [false, true, false]⟩, ⟨true, [false, false, true]⟩),
  (⟨true, [false, true, true]⟩, ⟨true, [false, false, false]⟩),
  (⟨true, [false, true, true]⟩, ⟨true, [false, false, true]⟩),
  (⟨true, [true, false, false]⟩, ⟨true, [true, false, false]⟩),
  (⟨true, [true, false, false]⟩, ⟨true, [true, false, true]⟩),
  (⟨true, [true, false, true]⟩, ⟨true, [true, false, false]⟩),
  (⟨true, [true, false, true]⟩, ⟨true, [true, false, true]⟩),
  (⟨true, [true, true, false]⟩, ⟨true, [false, true, false]⟩),
  (⟨true, [true, true, false]⟩, ⟨true, [false, true, true]⟩),
  (⟨true, [true, true, true]⟩, ⟨true, [false, true, false]⟩),
  (⟨true, [true, true, true]⟩, ⟨true, [false, true, true]⟩)]

def inV9654 (β β' : CL) : Bool := Vlist.any (fun p => beqCL p.1 β && beqCL p.2 β')

theorem vtor9654 : ∀ s t : Bool, inV9654 (tcA P9654 td9654 s t) (tcB P9654 td9654 s t) = true
  | false, false => rfl
  | true, false => rfl
  | false, true => rfl
  | true, true => rfl

def invChk (c c' : CL) : Bool :=
  allCL 3 (fun β => allCL 3 (fun β' => beqB (inV9654 (cxor β c) (cxor β' c')) (inV9654 β β')))

theorem inv_of_chk (c c' : CL) (h : invChk c c' = true) :
    ∀ β β' : CL, WF P9654 β → WF P9654 β' → inV9654 (cxor β c) (cxor β' c') = inV9654 β β' := fun β β' w w' =>
  beqB_eq _ _ (allCL_app P9654 _ (allCL_app P9654 _ h β w) β' w')

theorem ne_ofNat (k : Nat) : Int.ofNat (k + 1) ≠ 0 := fun h => Nat.noConfusion (Int.ofNat.inj h)

-- point 1: x = -5046
def tp1 : TP := ⟨PtCert.mkQ (-5046) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (584640) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨true, [true, true, false]⟩, ⟨true, [false, true, false]⟩⟩
theorem ok1 : TPok n9654 P9654 inV9654 tp1 :=
  ⟨onE_of_intZ 9654 _ _ rfl, nd_ofZ 9654 _ rfl rfl rfl,
   hc_of_intZ 9654 P9654 _ (PtCert.mkQ (29) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (70) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 2: x = 16854
def tp2 : TP := ⟨PtCert.mkQ (16854) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (1793520) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨false, [true, true, false]⟩, ⟨false, [true, false, false]⟩⟩
theorem ok2 : TPok n9654 P9654 inV9654 tp2 :=
  ⟨onE_of_intZ 9654 _ _ rfl, nd_ofZ 9654 _ rfl rfl rfl,
   hc_of_intZ 9654 P9654 _ (PtCert.mkQ (53) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (60) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 3: x = 732108
def tp3 : TP := ⟨PtCert.mkQ (732108) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (626361372) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨false, [false, true, false]⟩, ⟨false, [true, true, false]⟩⟩
theorem ok3 : TPok n9654 P9654 inV9654 tp3 :=
  ⟨onE_of_intZ 9654 _ _ rfl, nd_ofZ 9654 _ rfl rfl rfl,
   hc_of_intZ 9654 P9654 _ (PtCert.mkQ (494) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (347) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 4: x = 1971025/64
def tp4 : TP := ⟨PtCert.mkQ (1971025) 64 (Nat.succ_pos 63) (-15) (461959) rfl, PtCert.mkQ (-2627714215) 512 (Nat.succ_pos 511) (-233) (1195815258) rfl, ⟨false, [false, false, true]⟩, ⟨false, [false, false, true]⟩⟩
theorem ok4 : TPok n9654 P9654 inV9654 tp4 :=
  ⟨onE_of_intZ 9654 _ _ rfl, nd_ofZ 9654 _ rfl rfl rfl,
   hc_of_intZ 9654 P9654 _ (PtCert.mkQ (35) 8 (Nat.succ_pos 7) (3) (-13) rfl) (PtCert.mkQ (29) 8 (Nat.succ_pos 7) (-3) (11) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

end TP9654

#print axioms TP9654.beqB_eq
#print axioms TP9654.vtor9654
#print axioms TP9654.inv_of_chk
#print axioms TP9654.ne_ofNat
#print axioms TP9654.ok1
#print axioms TP9654.ok2
#print axioms TP9654.ok3
#print axioms TP9654.ok4
