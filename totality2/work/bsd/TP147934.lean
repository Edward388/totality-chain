/-
  bsd/TP147934.lean — T39 (goal G289f-4h-5e2/5e3): the image V of E_147934 (32 classes: three Rank3Cert points and E[2])
  and five translation points away from E[2] whose first coordinates span all 32 sign/prime classes, with their
  certificates (points and square roots from tools/g289f4h_tp.py, a computation tool; everything is rechecked here by rfl).
    beqB, beqL, beqCL, inV147934    V-membership by Boolean comparison (no decidability instances)
    vtor147934                       the classes of E[2] lie in V
    tp1 … tp5, ok1 … ok5           the translation points and AssembleN.TPok for each
  Lean 4 core plus bsd/AssembleN, bsd/Tor147934, bsd/PtCertZ.
-/
import bsd.AssembleN
import bsd.Tor147934
import bsd.PtCertZ

set_option maxRecDepth 100000

namespace TP147934
open DetChain LibRing LibRat LibInt QModel QCls SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN
  QModelZ TorGen Tor147934 AssembleN PtCertZ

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
  (⟨false, [false, false, true, false]⟩, ⟨false, [true, false, true, true]⟩),
  (⟨false, [false, false, true, false]⟩, ⟨false, [true, true, true, true]⟩),
  (⟨false, [false, true, false, false]⟩, ⟨false, [false, false, false, false]⟩),
  (⟨false, [false, true, false, false]⟩, ⟨false, [false, true, false, false]⟩),
  (⟨false, [false, true, true, false]⟩, ⟨false, [true, false, true, true]⟩),
  (⟨false, [false, true, true, false]⟩, ⟨false, [true, true, true, true]⟩),
  (⟨false, [true, false, false, true]⟩, ⟨false, [false, false, true, true]⟩),
  (⟨false, [true, false, false, true]⟩, ⟨false, [false, true, true, true]⟩),
  (⟨false, [true, false, true, true]⟩, ⟨false, [true, false, false, false]⟩),
  (⟨false, [true, false, true, true]⟩, ⟨false, [true, true, false, false]⟩),
  (⟨false, [true, true, false, true]⟩, ⟨false, [false, false, true, true]⟩),
  (⟨false, [true, true, false, true]⟩, ⟨false, [false, true, true, true]⟩),
  (⟨false, [true, true, true, true]⟩, ⟨false, [true, false, false, false]⟩),
  (⟨false, [true, true, true, true]⟩, ⟨false, [true, true, false, false]⟩),
  (⟨true, [false, false, false, false]⟩, ⟨true, [true, false, true, true]⟩),
  (⟨true, [false, false, false, false]⟩, ⟨true, [true, true, true, true]⟩),
  (⟨true, [false, false, true, false]⟩, ⟨true, [false, false, false, false]⟩),
  (⟨true, [false, false, true, false]⟩, ⟨true, [false, true, false, false]⟩),
  (⟨true, [false, true, false, false]⟩, ⟨true, [true, false, true, true]⟩),
  (⟨true, [false, true, false, false]⟩, ⟨true, [true, true, true, true]⟩),
  (⟨true, [false, true, true, false]⟩, ⟨true, [false, false, false, false]⟩),
  (⟨true, [false, true, true, false]⟩, ⟨true, [false, true, false, false]⟩),
  (⟨true, [true, false, false, true]⟩, ⟨true, [true, false, false, false]⟩),
  (⟨true, [true, false, false, true]⟩, ⟨true, [true, true, false, false]⟩),
  (⟨true, [true, false, true, true]⟩, ⟨true, [false, false, true, true]⟩),
  (⟨true, [true, false, true, true]⟩, ⟨true, [false, true, true, true]⟩),
  (⟨true, [true, true, false, true]⟩, ⟨true, [true, false, false, false]⟩),
  (⟨true, [true, true, false, true]⟩, ⟨true, [true, true, false, false]⟩),
  (⟨true, [true, true, true, true]⟩, ⟨true, [false, false, true, true]⟩),
  (⟨true, [true, true, true, true]⟩, ⟨true, [false, true, true, true]⟩)]

def inV147934 (β β' : CL) : Bool := Vlist.any (fun p => beqCL p.1 β && beqCL p.2 β')

theorem vtor147934 : ∀ s t : Bool, inV147934 (tcA P147934 td147934 s t) (tcB P147934 td147934 s t) = true
  | false, false => rfl
  | true, false => rfl
  | false, true => rfl
  | true, true => rfl

def invChk (c c' : CL) : Bool :=
  allCL 4 (fun β => allCL 4 (fun β' => beqB (inV147934 (cxor β c) (cxor β' c')) (inV147934 β β')))

theorem inv_of_chk (c c' : CL) (h : invChk c c' = true) :
    ∀ β β' : CL, WF P147934 β → WF P147934 β' → inV147934 (cxor β c) (cxor β' c') = inV147934 β β' := fun β β' w w' =>
  beqB_eq _ _ (allCL_app P147934 _ (allCL_app P147934 _ h β w) β' w')

theorem ne_ofNat (k : Nat) : Int.ofNat (k + 1) ≠ 0 := fun h => Nat.noConfusion (Int.ofNat.inj h)

-- point 1: x = -5491
def tp1 : TP := ⟨PtCert.mkQ (-5491) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (10954545) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨true, [false, false, true, false]⟩, ⟨true, [false, true, false, false]⟩⟩
theorem ok1 : TPok n147934 P147934 inV147934 tp1 :=
  ⟨onE_of_intZ 147934 _ _ rfl, nd_ofZ 147934 _ rfl rfl rfl,
   hc_of_intZ 147934 P147934 _ (PtCert.mkQ (17) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (95) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 2: x = 3985516
def tp2 : TP := ⟨PtCert.mkQ (3985516) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (7951104420) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨false, [false, false, true, false]⟩, ⟨false, [true, false, true, true]⟩⟩
theorem ok2 : TPok n147934 P147934 inV147934 tp2 :=
  ⟨onE_of_intZ 147934 _ _ rfl, nd_ofZ 147934 _ rfl rfl rfl,
   hc_of_intZ 147934 P147934 _ (PtCert.mkQ (458) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (21) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 3: x = 1211913/4
def tp3 : TP := ⟨PtCert.mkQ (1211913) 4 (Nat.succ_pos 3) (1) (-302978) rfl, PtCert.mkQ (1164312507) 8 (Nat.succ_pos 7) (3) (-436617190) rfl, ⟨false, [false, true, false, false]⟩, ⟨false, [false, true, false, false]⟩⟩
theorem ok3 : TPok n147934 P147934 inV147934 tp3 :=
  ⟨onE_of_intZ 147934 _ _ rfl, nd_ofZ 147934 _ rfl rfl rfl,
   hc_of_intZ 147934 P147934 _ (PtCert.mkQ (267) 2 (Nat.succ_pos 1) (1) (-133) rfl) (PtCert.mkQ (191) 2 (Nat.succ_pos 1) (1) (-95) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 4: x = -3433626/25
def tp4 : TP := ⟨PtCert.mkQ (-3433626) 25 (Nat.succ_pos 24) (1) (-137345) rfl, PtCert.mkQ (-2546115432) 125 (Nat.succ_pos 124) (-57) (1161028637) rfl, ⟨true, [true, true, false, true]⟩, ⟨true, [true, true, false, false]⟩⟩
theorem ok4 : TPok n147934 P147934 inV147934 tp4 :=
  ⟨onE_of_intZ 147934 _ _ rfl, nd_ofZ 147934 _ rfl rfl rfl,
   hc_of_intZ 147934 P147934 _ (PtCert.mkQ (21) 5 (Nat.succ_pos 4) (1) (-4) rfl) (PtCert.mkQ (458) 5 (Nat.succ_pos 4) (2) (-183) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

end TP147934

#print axioms TP147934.beqB_eq
#print axioms TP147934.vtor147934
#print axioms TP147934.inv_of_chk
#print axioms TP147934.ne_ofNat
#print axioms TP147934.ok1
#print axioms TP147934.ok2
#print axioms TP147934.ok3
#print axioms TP147934.ok4
