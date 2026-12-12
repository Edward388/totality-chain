/-
  bsd/TP57310.lean — T39 (goal G289f-4h-5e2/5e3): the image V of E_57310 (32 classes: three Rank3Cert points and E[2])
  and five translation points away from E[2] whose first coordinates span all 32 sign/prime classes, with their
  certificates (points and square roots from tools/g289f4h_tp.py, a computation tool; everything is rechecked here by rfl).
    beqB, beqL, beqCL, inV57310    V-membership by Boolean comparison (no decidability instances)
    vtor57310                       the classes of E[2] lie in V
    tp1 … tp5, ok1 … ok5           the translation points and AssembleN.TPok for each
  Lean 4 core plus bsd/AssembleN, bsd/Tor57310, bsd/PtCertZ.
-/
import bsd.AssembleN
import bsd.Tor57310
import bsd.PtCertZ

set_option maxRecDepth 100000

namespace TP57310
open DetChain LibRing LibRat LibInt QModel QCls SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN
  QModelZ TorGen Tor57310 AssembleN PtCertZ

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
  (⟨false, [false, false, false, false]⟩, ⟨false, [false, false, false, true]⟩),
  (⟨false, [false, false, false, true]⟩, ⟨false, [false, false, false, false]⟩),
  (⟨false, [false, false, false, true]⟩, ⟨false, [false, false, false, true]⟩),
  (⟨false, [false, false, true, false]⟩, ⟨false, [true, true, true, false]⟩),
  (⟨false, [false, false, true, false]⟩, ⟨false, [true, true, true, true]⟩),
  (⟨false, [false, false, true, true]⟩, ⟨false, [true, true, true, false]⟩),
  (⟨false, [false, false, true, true]⟩, ⟨false, [true, true, true, true]⟩),
  (⟨false, [true, true, false, false]⟩, ⟨false, [false, true, true, false]⟩),
  (⟨false, [true, true, false, false]⟩, ⟨false, [false, true, true, true]⟩),
  (⟨false, [true, true, false, true]⟩, ⟨false, [false, true, true, false]⟩),
  (⟨false, [true, true, false, true]⟩, ⟨false, [false, true, true, true]⟩),
  (⟨false, [true, true, true, false]⟩, ⟨false, [true, false, false, false]⟩),
  (⟨false, [true, true, true, false]⟩, ⟨false, [true, false, false, true]⟩),
  (⟨false, [true, true, true, true]⟩, ⟨false, [true, false, false, false]⟩),
  (⟨false, [true, true, true, true]⟩, ⟨false, [true, false, false, true]⟩),
  (⟨true, [false, false, false, false]⟩, ⟨true, [true, true, true, false]⟩),
  (⟨true, [false, false, false, false]⟩, ⟨true, [true, true, true, true]⟩),
  (⟨true, [false, false, false, true]⟩, ⟨true, [true, true, true, false]⟩),
  (⟨true, [false, false, false, true]⟩, ⟨true, [true, true, true, true]⟩),
  (⟨true, [false, false, true, false]⟩, ⟨true, [false, false, false, false]⟩),
  (⟨true, [false, false, true, false]⟩, ⟨true, [false, false, false, true]⟩),
  (⟨true, [false, false, true, true]⟩, ⟨true, [false, false, false, false]⟩),
  (⟨true, [false, false, true, true]⟩, ⟨true, [false, false, false, true]⟩),
  (⟨true, [true, true, false, false]⟩, ⟨true, [true, false, false, false]⟩),
  (⟨true, [true, true, false, false]⟩, ⟨true, [true, false, false, true]⟩),
  (⟨true, [true, true, false, true]⟩, ⟨true, [true, false, false, false]⟩),
  (⟨true, [true, true, false, true]⟩, ⟨true, [true, false, false, true]⟩),
  (⟨true, [true, true, true, false]⟩, ⟨true, [false, true, true, false]⟩),
  (⟨true, [true, true, true, false]⟩, ⟨true, [false, true, true, true]⟩),
  (⟨true, [true, true, true, true]⟩, ⟨true, [false, true, true, false]⟩),
  (⟨true, [true, true, true, true]⟩, ⟨true, [false, true, true, true]⟩)]

def inV57310 (β β' : CL) : Bool := Vlist.any (fun p => beqCL p.1 β && beqCL p.2 β')

theorem vtor57310 : ∀ s t : Bool, inV57310 (tcA P57310 td57310 s t) (tcB P57310 td57310 s t) = true
  | false, false => rfl
  | true, false => rfl
  | false, true => rfl
  | true, true => rfl

def invChk (c c' : CL) : Bool :=
  allCL 4 (fun β => allCL 4 (fun β' => beqB (inV57310 (cxor β c) (cxor β' c')) (inV57310 β β')))

theorem inv_of_chk (c c' : CL) (h : invChk c c' = true) :
    ∀ β β' : CL, WF P57310 β → WF P57310 β' → inV57310 (cxor β c) (cxor β' c') = inV57310 β β' := fun β β' w w' =>
  beqB_eq _ _ (allCL_app P57310 _ (allCL_app P57310 _ h β w) β' w')

theorem ne_ofNat (k : Nat) : Int.ofNat (k + 1) ≠ 0 := fun h => Nat.noConfusion (Int.ofNat.inj h)

-- point 1: x = -48400
def tp1 : TP := ⟨PtCert.mkQ (-48400) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (6751800) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨true, [false, false, false, false]⟩, ⟨true, [true, true, true, false]⟩⟩
theorem ok1 : TPok n57310 P57310 inV57310 tp1 :=
  ⟨onE_of_intZ 57310 _ _ rfl, nd_ofZ 57310 _ rfl rfl rfl,
   hc_of_intZ 57310 P57310 _ (PtCert.mkQ (220) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (31) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 2: x = 89100
def tp2 : TP := ⟨PtCert.mkQ (89100) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (20364300) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨false, [false, false, true, false]⟩, ⟨false, [true, true, true, false]⟩⟩
theorem ok2 : TPok n57310 P57310 inV57310 tp2 :=
  ⟨onE_of_intZ 57310 _ _ rfl, nd_ofZ 57310 _ rfl rfl rfl,
   hc_of_intZ 57310 P57310 _ (PtCert.mkQ (90) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (17) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 3: x = 55074910/81
def tp3 : TP := ⟨PtCert.mkQ (55074910) 81 (Nat.succ_pos 80) (25) (-16998429) rfl, PtCert.mkQ (-407270076400) 729 (Nat.succ_pos 728) (-125) (69833689369) rfl, ⟨false, [true, true, true, true]⟩, ⟨false, [true, false, false, true]⟩⟩
theorem ok3 : TPok n57310 P57310 inV57310 tp3 :=
  ⟨onE_of_intZ 57310 _ _ rfl, nd_ofZ 57310 _ rfl rfl rfl,
   hc_of_intZ 57310 P57310 _ (PtCert.mkQ (31) 9 (Nat.succ_pos 8) (-2) (7) rfl) (PtCert.mkQ (220) 9 (Nat.succ_pos 8) (-2) (49) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 4: x = 95753790/529
def tp4 : TP := ⟨PtCert.mkQ (95753790) 529 (Nat.succ_pos 528) (73) (-13213661) rfl, PtCert.mkQ (888784010400) 12167 (Nat.succ_pos 12166) (-3389) (247562177303) rfl, ⟨false, [true, true, true, false]⟩, ⟨false, [true, false, false, false]⟩⟩
theorem ok4 : TPok n57310 P57310 inV57310 tp4 :=
  ⟨onE_of_intZ 57310 _ _ rfl, nd_ofZ 57310 _ rfl rfl rfl,
   hc_of_intZ 57310 P57310 _ (PtCert.mkQ (933) 23 (Nat.succ_pos 22) (-7) (284) rfl) (PtCert.mkQ (5720) 23 (Nat.succ_pos 22) (-10) (2487) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

end TP57310

#print axioms TP57310.beqB_eq
#print axioms TP57310.vtor57310
#print axioms TP57310.inv_of_chk
#print axioms TP57310.ne_ofNat
#print axioms TP57310.ok1
#print axioms TP57310.ok2
#print axioms TP57310.ok3
#print axioms TP57310.ok4
