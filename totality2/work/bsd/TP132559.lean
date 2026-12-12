/-
  bsd/TP132559.lean — T39 (goal G289f-4h-5e2/5e3): the image V of E_132559 (32 classes: three Rank3Cert points and E[2])
  and five translation points away from E[2] whose first coordinates span all 32 sign/prime classes, with their
  certificates (points and square roots from tools/g289f4h_tp.py, a computation tool; everything is rechecked here by rfl).
    beqB, beqL, beqCL, inV132559    V-membership by Boolean comparison (no decidability instances)
    vtor132559                       the classes of E[2] lie in V
    tp1 … tp5, ok1 … ok5           the translation points and AssembleN.TPok for each
  Lean 4 core plus bsd/AssembleN, bsd/Tor132559, bsd/PtCertZ.
-/
import bsd.AssembleN
import bsd.Tor132559
import bsd.PtCertZ

set_option maxRecDepth 100000

namespace TP132559
open DetChain LibRing LibRat LibInt QModel QCls SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN
  QModelZ TorGen Tor132559 AssembleN PtCertZ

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
  (⟨false, [false, false, false, false]⟩, ⟨false, [false, false, true, true]⟩),
  (⟨false, [false, false, false, false]⟩, ⟨false, [true, false, false, true]⟩),
  (⟨false, [false, false, false, false]⟩, ⟨false, [true, false, true, false]⟩),
  (⟨false, [false, false, true, true]⟩, ⟨false, [false, false, false, true]⟩),
  (⟨false, [false, false, true, true]⟩, ⟨false, [false, false, true, false]⟩),
  (⟨false, [false, false, true, true]⟩, ⟨false, [true, false, false, false]⟩),
  (⟨false, [false, false, true, true]⟩, ⟨false, [true, false, true, true]⟩),
  (⟨false, [false, true, false, false]⟩, ⟨false, [false, false, false, false]⟩),
  (⟨false, [false, true, false, false]⟩, ⟨false, [false, false, true, true]⟩),
  (⟨false, [false, true, false, false]⟩, ⟨false, [true, false, false, true]⟩),
  (⟨false, [false, true, false, false]⟩, ⟨false, [true, false, true, false]⟩),
  (⟨false, [false, true, true, true]⟩, ⟨false, [false, false, false, true]⟩),
  (⟨false, [false, true, true, true]⟩, ⟨false, [false, false, true, false]⟩),
  (⟨false, [false, true, true, true]⟩, ⟨false, [true, false, false, false]⟩),
  (⟨false, [false, true, true, true]⟩, ⟨false, [true, false, true, true]⟩),
  (⟨true, [false, false, false, false]⟩, ⟨true, [false, true, false, false]⟩),
  (⟨true, [false, false, false, false]⟩, ⟨true, [false, true, true, true]⟩),
  (⟨true, [false, false, false, false]⟩, ⟨true, [true, true, false, true]⟩),
  (⟨true, [false, false, false, false]⟩, ⟨true, [true, true, true, false]⟩),
  (⟨true, [false, false, true, true]⟩, ⟨true, [false, true, false, true]⟩),
  (⟨true, [false, false, true, true]⟩, ⟨true, [false, true, true, false]⟩),
  (⟨true, [false, false, true, true]⟩, ⟨true, [true, true, false, false]⟩),
  (⟨true, [false, false, true, true]⟩, ⟨true, [true, true, true, true]⟩),
  (⟨true, [false, true, false, false]⟩, ⟨true, [false, true, false, false]⟩),
  (⟨true, [false, true, false, false]⟩, ⟨true, [false, true, true, true]⟩),
  (⟨true, [false, true, false, false]⟩, ⟨true, [true, true, false, true]⟩),
  (⟨true, [false, true, false, false]⟩, ⟨true, [true, true, true, false]⟩),
  (⟨true, [false, true, true, true]⟩, ⟨true, [false, true, false, true]⟩),
  (⟨true, [false, true, true, true]⟩, ⟨true, [false, true, true, false]⟩),
  (⟨true, [false, true, true, true]⟩, ⟨true, [true, true, false, false]⟩),
  (⟨true, [false, true, true, true]⟩, ⟨true, [true, true, true, true]⟩)]

def inV132559 (β β' : CL) : Bool := Vlist.any (fun p => beqCL p.1 β && beqCL p.2 β')

theorem vtor132559 : ∀ s t : Bool, inV132559 (tcA P132559 td132559 s t) (tcB P132559 td132559 s t) = true
  | false, false => rfl
  | true, false => rfl
  | false, true => rfl
  | true, true => rfl

def invChk (c c' : CL) : Bool :=
  allCL 4 (fun β => allCL 4 (fun β' => beqB (inV132559 (cxor β c) (cxor β' c')) (inV132559 β β')))

theorem inv_of_chk (c c' : CL) (h : invChk c c' = true) :
    ∀ β β' : CL, WF P132559 β → WF P132559 β' → inV132559 (cxor β c) (cxor β' c') = inV132559 β β' := fun β β' w w' =>
  beqB_eq _ _ (allCL_app P132559 _ (allCL_app P132559 _ h β w) β' w')

theorem ne_ofNat (k : Nat) : Int.ofNat (k + 1) ≠ 0 := fun h => Nat.noConfusion (Int.ofNat.inj h)

-- point 1: x = 3114223/9
def tp1 : TP := ⟨PtCert.mkQ (3114223) 9 (Nat.succ_pos 8) (4) (-1384099) rfl, PtCert.mkQ (5076454292) 27 (Nat.succ_pos 26) (8) (-1504134605) rfl, ⟨false, [false, true, false, false]⟩, ⟨false, [true, false, true, false]⟩⟩
theorem ok1 : TPok n132559 P132559 inV132559 tp1 :=
  ⟨onE_of_intZ 132559 _ _ rfl, nd_ofZ 132559 _ rfl rfl rfl,
   hc_of_intZ 132559 P132559 _ (PtCert.mkQ (667) 3 (Nat.succ_pos 2) (1) (-222) rfl) (PtCert.mkQ (182) 3 (Nat.succ_pos 2) (-1) (61) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 2: x = -26863767/529
def tp2 : TP := ⟨PtCert.mkQ (-26863767) 529 (Nat.succ_pos 528) (107) (-5433692) rfl, PtCert.mkQ (335725450788) 12167 (Nat.succ_pos 12166) (3714) (-102480835393) rfl, ⟨true, [false, true, false, false]⟩, ⟨true, [true, true, false, true]⟩⟩
theorem ok2 : TPok n132559 P132559 inV132559 tp2 :=
  ⟨onE_of_intZ 132559 _ _ rfl, nd_ofZ 132559 _ rfl rfl rfl,
   hc_of_intZ 132559 P132559 _ (PtCert.mkQ (1959) 23 (Nat.succ_pos 22) (6) (-511) rfl) (PtCert.mkQ (103) 23 (Nat.succ_pos 22) (-2) (9) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 3: x = 200902633/676
def tp3 : TP := ⟨PtCert.mkQ (200902633) 676 (Nat.succ_pos 675) (-127) (37743542) rfl, PtCert.mkQ (-2548641049683) 17576 (Nat.succ_pos 17575) (7723) (-1119888189958) rfl, ⟨false, [false, false, true, true]⟩, ⟨false, [false, false, true, false]⟩⟩
theorem ok3 : TPok n132559 P132559 inV132559 tp3 :=
  ⟨onE_of_intZ 132559 _ _ rfl, nd_ofZ 132559 _ rfl rfl rfl,
   hc_of_intZ 132559 P132559 _ (PtCert.mkQ (103) 26 (Nat.succ_pos 25) (-1) (4) rfl) (PtCert.mkQ (1959) 26 (Nat.succ_pos 25) (3) (-226) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

end TP132559

#print axioms TP132559.beqB_eq
#print axioms TP132559.vtor132559
#print axioms TP132559.inv_of_chk
#print axioms TP132559.ne_ofNat
#print axioms TP132559.ok1
#print axioms TP132559.ok2
#print axioms TP132559.ok3
