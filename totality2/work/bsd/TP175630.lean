/-
  bsd/TP175630.lean — T39 (goal G289f-4h-5e2/5e3): the image V of E_175630 (32 classes: three Rank3Cert points and E[2])
  and five translation points away from E[2] whose first coordinates span all 32 sign/prime classes, with their
  certificates (points and square roots from tools/g289f4h_tp.py, a computation tool; everything is rechecked here by rfl).
    beqB, beqL, beqCL, inV175630    V-membership by Boolean comparison (no decidability instances)
    vtor175630                       the classes of E[2] lie in V
    tp1 … tp5, ok1 … ok5           the translation points and AssembleN.TPok for each
  Lean 4 core plus bsd/AssembleN, bsd/Tor175630, bsd/PtCertZ.
-/
import bsd.AssembleN
import bsd.Tor175630
import bsd.PtCertZ

set_option maxRecDepth 100000

namespace TP175630
open DetChain LibRing LibRat LibInt QModel QCls SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN
  QModelZ TorGen Tor175630 AssembleN PtCertZ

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
  (⟨false, [false, false, false, false, false]⟩, ⟨false, [false, true, false, true, true]⟩),
  (⟨false, [false, false, true, false, true]⟩, ⟨false, [true, false, false, false, true]⟩),
  (⟨false, [false, false, true, false, true]⟩, ⟨false, [true, true, false, true, false]⟩),
  (⟨false, [false, true, false, true, true]⟩, ⟨false, [false, false, false, false, true]⟩),
  (⟨false, [false, true, false, true, true]⟩, ⟨false, [false, true, false, true, false]⟩),
  (⟨false, [false, true, true, true, false]⟩, ⟨false, [true, false, false, false, false]⟩),
  (⟨false, [false, true, true, true, false]⟩, ⟨false, [true, true, false, true, true]⟩),
  (⟨false, [true, false, false, false, true]⟩, ⟨false, [false, false, false, false, false]⟩),
  (⟨false, [true, false, false, false, true]⟩, ⟨false, [false, true, false, true, true]⟩),
  (⟨false, [true, false, true, false, false]⟩, ⟨false, [true, false, false, false, true]⟩),
  (⟨false, [true, false, true, false, false]⟩, ⟨false, [true, true, false, true, false]⟩),
  (⟨false, [true, true, false, true, false]⟩, ⟨false, [false, false, false, false, true]⟩),
  (⟨false, [true, true, false, true, false]⟩, ⟨false, [false, true, false, true, false]⟩),
  (⟨false, [true, true, true, true, true]⟩, ⟨false, [true, false, false, false, false]⟩),
  (⟨false, [true, true, true, true, true]⟩, ⟨false, [true, true, false, true, true]⟩),
  (⟨true, [false, false, false, false, false]⟩, ⟨true, [true, false, true, false, false]⟩),
  (⟨true, [false, false, false, false, false]⟩, ⟨true, [true, true, true, true, true]⟩),
  (⟨true, [false, false, true, false, true]⟩, ⟨true, [false, false, true, false, true]⟩),
  (⟨true, [false, false, true, false, true]⟩, ⟨true, [false, true, true, true, false]⟩),
  (⟨true, [false, true, false, true, true]⟩, ⟨true, [true, false, true, false, true]⟩),
  (⟨true, [false, true, false, true, true]⟩, ⟨true, [true, true, true, true, false]⟩),
  (⟨true, [false, true, true, true, false]⟩, ⟨true, [false, false, true, false, false]⟩),
  (⟨true, [false, true, true, true, false]⟩, ⟨true, [false, true, true, true, true]⟩),
  (⟨true, [true, false, false, false, true]⟩, ⟨true, [true, false, true, false, false]⟩),
  (⟨true, [true, false, false, false, true]⟩, ⟨true, [true, true, true, true, true]⟩),
  (⟨true, [true, false, true, false, false]⟩, ⟨true, [false, false, true, false, true]⟩),
  (⟨true, [true, false, true, false, false]⟩, ⟨true, [false, true, true, true, false]⟩),
  (⟨true, [true, true, false, true, false]⟩, ⟨true, [true, false, true, false, true]⟩),
  (⟨true, [true, true, false, true, false]⟩, ⟨true, [true, true, true, true, false]⟩),
  (⟨true, [true, true, true, true, true]⟩, ⟨true, [false, false, true, false, false]⟩),
  (⟨true, [true, true, true, true, true]⟩, ⟨true, [false, true, true, true, true]⟩)]

def inV175630 (β β' : CL) : Bool := Vlist.any (fun p => beqCL p.1 β && beqCL p.2 β')

theorem vtor175630 : ∀ s t : Bool, inV175630 (tcA P175630 td175630 s t) (tcB P175630 td175630 s t) = true
  | false, false => rfl
  | true, false => rfl
  | false, true => rfl
  | true, true => rfl

def invChk (c c' : CL) : Bool :=
  allCL 5 (fun β => allCL 5 (fun β' => beqB (inV175630 (cxor β c) (cxor β' c')) (inV175630 β β')))

theorem inv_of_chk (c c' : CL) (h : invChk c c' = true) :
    ∀ β β' : CL, WF P175630 β → WF P175630 β' → inV175630 (cxor β c) (cxor β' c') = inV175630 β β' := fun β β' w w' =>
  beqB_eq _ _ (allCL_app P175630 _ (allCL_app P175630 _ h β w) β' w')

theorem ne_ofNat (k : Nat) : Int.ofNat (k + 1) ≠ 0 := fun h => Nat.noConfusion (Int.ofNat.inj h)

-- point 1: x = -3136
def tp1 : TP := ⟨PtCert.mkQ (-3136) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (9833712) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨true, [false, false, false, false, false]⟩, ⟨true, [true, false, true, false, false]⟩⟩
theorem ok1 : TPok n175630 P175630 inV175630 tp1 :=
  ⟨onE_of_intZ 175630 _ _ rfl, nd_ofZ 175630 _ rfl rfl rfl,
   hc_of_intZ 175630 P175630 _ (PtCert.mkQ (56) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (113) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 2: x = 324626
def tp2 : TP := ⟨PtCert.mkQ (324626) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (155551824) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨false, [true, false, false, false, true]⟩, ⟨false, [false, false, false, false, false]⟩⟩
theorem ok2 : TPok n175630 P175630 inV175630 tp2 :=
  ⟨onE_of_intZ 175630 _ _ rfl, nd_ofZ 175630 _ rfl rfl rfl,
   hc_of_intZ 175630 P175630 _ (PtCert.mkQ (29) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (386) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 3: x = 365170
def tp3 : TP := ⟨PtCert.mkQ (365170) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (193471200) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨false, [true, true, false, true, false]⟩, ⟨false, [false, true, false, true, false]⟩⟩
theorem ok3 : TPok n175630 P175630 inV175630 tp3 :=
  ⟨onE_of_intZ 175630 _ _ rfl, nd_ofZ 175630 _ rfl rfl rfl,
   hc_of_intZ 175630 P175630 _ (PtCert.mkQ (53) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (54) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 4: x = 589680
def tp4 : TP := ⟨PtCert.mkQ (589680) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (-432268200) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨false, [false, true, true, true, false]⟩, ⟨false, [true, false, false, false, false]⟩⟩
theorem ok4 : TPok n175630 P175630 inV175630 tp4 :=
  ⟨onE_of_intZ 175630 _ _ rfl, nd_ofZ 175630 _ rfl rfl rfl,
   hc_of_intZ 175630 P175630 _ (PtCert.mkQ (36) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (455) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

end TP175630

#print axioms TP175630.beqB_eq
#print axioms TP175630.vtor175630
#print axioms TP175630.inv_of_chk
#print axioms TP175630.ne_ofNat
#print axioms TP175630.ok1
#print axioms TP175630.ok2
#print axioms TP175630.ok3
#print axioms TP175630.ok4
