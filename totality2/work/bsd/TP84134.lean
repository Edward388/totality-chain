/-
  bsd/TP84134.lean — T39 (goal G289f-4h-5e2/5e3): the image V of E_84134 (32 classes: three Rank3Cert points and E[2])
  and five translation points away from E[2] whose first coordinates span all 32 sign/prime classes, with their
  certificates (points and square roots from tools/g289f4h_tp.py, a computation tool; everything is rechecked here by rfl).
    beqB, beqL, beqCL, inV84134    V-membership by Boolean comparison (no decidability instances)
    vtor84134                       the classes of E[2] lie in V
    tp1 … tp5, ok1 … ok5           the translation points and AssembleN.TPok for each
  Lean 4 core plus bsd/AssembleN, bsd/Tor84134, bsd/PtCertZ.
-/
import bsd.AssembleN
import bsd.Tor84134
import bsd.PtCertZ

set_option maxRecDepth 100000

namespace TP84134
open DetChain LibRing LibRat LibInt QModel QCls SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN
  QModelZ TorGen Tor84134 AssembleN PtCertZ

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
  (⟨false, [false, false, false, true]⟩, ⟨false, [true, false, false, true]⟩),
  (⟨false, [false, false, true, false]⟩, ⟨false, [true, false, true, true]⟩),
  (⟨false, [false, false, true, true]⟩, ⟨false, [false, false, true, false]⟩),
  (⟨false, [false, true, false, false]⟩, ⟨false, [true, false, true, true]⟩),
  (⟨false, [false, true, false, true]⟩, ⟨false, [false, false, true, false]⟩),
  (⟨false, [false, true, true, false]⟩, ⟨false, [false, false, false, false]⟩),
  (⟨false, [false, true, true, true]⟩, ⟨false, [true, false, false, true]⟩),
  (⟨false, [true, false, false, false]⟩, ⟨false, [false, false, false, true]⟩),
  (⟨false, [true, false, false, true]⟩, ⟨false, [true, false, false, false]⟩),
  (⟨false, [true, false, true, false]⟩, ⟨false, [true, false, true, false]⟩),
  (⟨false, [true, false, true, true]⟩, ⟨false, [false, false, true, true]⟩),
  (⟨false, [true, true, false, false]⟩, ⟨false, [true, false, true, false]⟩),
  (⟨false, [true, true, false, true]⟩, ⟨false, [false, false, true, true]⟩),
  (⟨false, [true, true, true, false]⟩, ⟨false, [false, false, false, true]⟩),
  (⟨false, [true, true, true, true]⟩, ⟨false, [true, false, false, false]⟩),
  (⟨true, [false, false, false, false]⟩, ⟨true, [true, true, true, true]⟩),
  (⟨true, [false, false, false, true]⟩, ⟨true, [false, true, true, false]⟩),
  (⟨true, [false, false, true, false]⟩, ⟨true, [false, true, false, false]⟩),
  (⟨true, [false, false, true, true]⟩, ⟨true, [true, true, false, true]⟩),
  (⟨true, [false, true, false, false]⟩, ⟨true, [false, true, false, false]⟩),
  (⟨true, [false, true, false, true]⟩, ⟨true, [true, true, false, true]⟩),
  (⟨true, [false, true, true, false]⟩, ⟨true, [true, true, true, true]⟩),
  (⟨true, [false, true, true, true]⟩, ⟨true, [false, true, true, false]⟩),
  (⟨true, [true, false, false, false]⟩, ⟨true, [true, true, true, false]⟩),
  (⟨true, [true, false, false, true]⟩, ⟨true, [false, true, true, true]⟩),
  (⟨true, [true, false, true, false]⟩, ⟨true, [false, true, false, true]⟩),
  (⟨true, [true, false, true, true]⟩, ⟨true, [true, true, false, false]⟩),
  (⟨true, [true, true, false, false]⟩, ⟨true, [false, true, false, true]⟩),
  (⟨true, [true, true, false, true]⟩, ⟨true, [true, true, false, false]⟩),
  (⟨true, [true, true, true, false]⟩, ⟨true, [true, true, true, false]⟩),
  (⟨true, [true, true, true, true]⟩, ⟨true, [false, true, true, true]⟩)]

def inV84134 (β β' : CL) : Bool := Vlist.any (fun p => beqCL p.1 β && beqCL p.2 β')

theorem vtor84134 : ∀ s t : Bool, inV84134 (tcA P84134 td84134 s t) (tcB P84134 td84134 s t) = true
  | false, false => rfl
  | true, false => rfl
  | false, true => rfl
  | true, true => rfl

def invChk (c c' : CL) : Bool :=
  allCL 4 (fun β => allCL 4 (fun β' => beqB (inV84134 (cxor β c) (cxor β' c')) (inV84134 β β')))

theorem inv_of_chk (c c' : CL) (h : invChk c c' = true) :
    ∀ β β' : CL, WF P84134 β → WF P84134 β' → inV84134 (cxor β c) (cxor β' c') = inV84134 β β' := fun β β' w w' =>
  beqB_eq _ _ (allCL_app P84134 _ (allCL_app P84134 _ h β w) β' w')

theorem ne_ofNat (k : Nat) : Int.ofNat (k + 1) ≠ 0 := fun h => Nat.noConfusion (Int.ofNat.inj h)

-- point 1: x = 104222
def tp1 : TP := ⟨PtCert.mkQ (104222) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (19858104) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨false, [true, false, true, false]⟩, ⟨false, [true, false, true, false]⟩⟩
theorem ok1 : TPok n84134 P84134 inV84134 tp1 :=
  ⟨onE_of_intZ 84134 _ _ rfl, nd_ofZ 84134 _ rfl rfl rfl,
   hc_of_intZ 84134 P84134 _ (PtCert.mkQ (41) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (18) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 2: x = 529702
def tp2 : TP := ⟨PtCert.mkQ (529702) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (380626464) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨false, [true, false, false, true]⟩, ⟨false, [true, false, false, false]⟩⟩
theorem ok2 : TPok n84134 P84134 inV84134 tp2 :=
  ⟨onE_of_intZ 84134 _ _ rfl, nd_ofZ 84134 _ rfl rfl rfl,
   hc_of_intZ 84134 P84134 _ (PtCert.mkQ (67) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (472) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 3: x = 15958366
def tp3 : TP := ⟨PtCert.mkQ (15958366) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (63749472600) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨false, [true, true, false, false]⟩, ⟨false, [true, false, true, false]⟩⟩
theorem ok3 : TPok n84134 P84134 inV84134 tp3 :=
  ⟨onE_of_intZ 84134 _ _ rfl, nd_ofZ 84134 _ rfl rfl rfl,
   hc_of_intZ 84134 P84134 _ (PtCert.mkQ (589) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (506) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 4: x = -1328319/16
def tp4 : TP := ⟨PtCert.mkQ (-1328319) 16 (Nat.succ_pos 15) (-1) (83020) rfl, PtCert.mkQ (251642655) 64 (Nat.succ_pos 63) (31) (-121889411) rfl, ⟨true, [false, false, true, false]⟩, ⟨true, [false, true, false, false]⟩⟩
theorem ok4 : TPok n84134 P84134 inV84134 tp4 :=
  ⟨onE_of_intZ 84134 _ _ rfl, nd_ofZ 84134 _ rfl rfl rfl,
   hc_of_intZ 84134 P84134 _ (PtCert.mkQ (207) 4 (Nat.succ_pos 3) (-1) (52) rfl) (PtCert.mkQ (341) 4 (Nat.succ_pos 3) (1) (-85) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 5: x = 6906304/81
def tp5 : TP := ⟨PtCert.mkQ (6906304) 81 (Nat.succ_pos 80) (1) (-85263) rfl, PtCert.mkQ (2943812080) 729 (Nat.succ_pos 728) (1) (-4038151) rfl, ⟨false, [false, false, true, false]⟩, ⟨false, [true, false, true, true]⟩⟩
theorem ok5 : TPok n84134 P84134 inV84134 tp5 :=
  ⟨onE_of_intZ 84134 _ _ rfl, nd_ofZ 84134 _ rfl rfl rfl,
   hc_of_intZ 84134 P84134 _ (PtCert.mkQ (472) 9 (Nat.succ_pos 8) (-2) (105) rfl) (PtCert.mkQ (5) 9 (Nat.succ_pos 8) (2) (-1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

end TP84134

#print axioms TP84134.beqB_eq
#print axioms TP84134.vtor84134
#print axioms TP84134.inv_of_chk
#print axioms TP84134.ne_ofNat
#print axioms TP84134.ok1
#print axioms TP84134.ok2
#print axioms TP84134.ok3
#print axioms TP84134.ok4
#print axioms TP84134.ok5
