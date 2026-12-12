/-
  bsd/TP51359.lean — T39 (goal G289f-4h-5e2/5e3): the image V of E_51359 (32 classes: three Rank3Cert points and E[2])
  and five translation points away from E[2] whose first coordinates span all 32 sign/prime classes, with their
  certificates (points and square roots from tools/g289f4h_tp.py, a computation tool; everything is rechecked here by rfl).
    beqB, beqL, beqCL, inV51359    V-membership by Boolean comparison (no decidability instances)
    vtor51359                       the classes of E[2] lie in V
    tp1 … tp5, ok1 … ok5           the translation points and AssembleN.TPok for each
  Lean 4 core plus bsd/AssembleN, bsd/Tor51359, bsd/PtCertZ.
-/
import bsd.AssembleN
import bsd.Tor51359
import bsd.PtCertZ

set_option maxRecDepth 100000

namespace TP51359
open DetChain LibRing LibRat LibInt QModel QCls SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN
  QModelZ TorGen Tor51359 AssembleN PtCertZ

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
  (⟨false, [false, false, false, false, false]⟩, ⟨false, [true, false, false, false, true]⟩),
  (⟨false, [false, false, false, true, false]⟩, ⟨false, [false, false, false, false, false]⟩),
  (⟨false, [false, false, false, true, false]⟩, ⟨false, [true, false, false, false, true]⟩),
  (⟨false, [false, false, true, false, true]⟩, ⟨false, [false, false, true, true, false]⟩),
  (⟨false, [false, false, true, false, true]⟩, ⟨false, [true, false, true, true, true]⟩),
  (⟨false, [false, false, true, true, true]⟩, ⟨false, [false, false, true, true, false]⟩),
  (⟨false, [false, false, true, true, true]⟩, ⟨false, [true, false, true, true, true]⟩),
  (⟨false, [false, true, false, false, false]⟩, ⟨false, [false, false, true, true, true]⟩),
  (⟨false, [false, true, false, false, false]⟩, ⟨false, [true, false, true, true, false]⟩),
  (⟨false, [false, true, false, true, false]⟩, ⟨false, [false, false, true, true, true]⟩),
  (⟨false, [false, true, false, true, false]⟩, ⟨false, [true, false, true, true, false]⟩),
  (⟨false, [false, true, true, false, true]⟩, ⟨false, [false, false, false, false, true]⟩),
  (⟨false, [false, true, true, false, true]⟩, ⟨false, [true, false, false, false, false]⟩),
  (⟨false, [false, true, true, true, true]⟩, ⟨false, [false, false, false, false, true]⟩),
  (⟨false, [false, true, true, true, true]⟩, ⟨false, [true, false, false, false, false]⟩),
  (⟨true, [false, false, false, false, false]⟩, ⟨true, [false, true, true, true, true]⟩),
  (⟨true, [false, false, false, false, false]⟩, ⟨true, [true, true, true, true, false]⟩),
  (⟨true, [false, false, false, true, false]⟩, ⟨true, [false, true, true, true, true]⟩),
  (⟨true, [false, false, false, true, false]⟩, ⟨true, [true, true, true, true, false]⟩),
  (⟨true, [false, false, true, false, true]⟩, ⟨true, [false, true, false, false, true]⟩),
  (⟨true, [false, false, true, false, true]⟩, ⟨true, [true, true, false, false, false]⟩),
  (⟨true, [false, false, true, true, true]⟩, ⟨true, [false, true, false, false, true]⟩),
  (⟨true, [false, false, true, true, true]⟩, ⟨true, [true, true, false, false, false]⟩),
  (⟨true, [false, true, false, false, false]⟩, ⟨true, [false, true, false, false, false]⟩),
  (⟨true, [false, true, false, false, false]⟩, ⟨true, [true, true, false, false, true]⟩),
  (⟨true, [false, true, false, true, false]⟩, ⟨true, [false, true, false, false, false]⟩),
  (⟨true, [false, true, false, true, false]⟩, ⟨true, [true, true, false, false, true]⟩),
  (⟨true, [false, true, true, false, true]⟩, ⟨true, [false, true, true, true, false]⟩),
  (⟨true, [false, true, true, false, true]⟩, ⟨true, [true, true, true, true, true]⟩),
  (⟨true, [false, true, true, true, true]⟩, ⟨true, [false, true, true, true, false]⟩),
  (⟨true, [false, true, true, true, true]⟩, ⟨true, [true, true, true, true, true]⟩)]

def inV51359 (β β' : CL) : Bool := Vlist.any (fun p => beqCL p.1 β && beqCL p.2 β')

theorem vtor51359 : ∀ s t : Bool, inV51359 (tcA P51359 td51359 s t) (tcB P51359 td51359 s t) = true
  | false, false => rfl
  | true, false => rfl
  | false, true => rfl
  | true, true => rfl

def invChk (c c' : CL) : Bool :=
  allCL 5 (fun β => allCL 5 (fun β' => beqB (inV51359 (cxor β c) (cxor β' c')) (inV51359 β β')))

theorem inv_of_chk (c c' : CL) (h : invChk c c' = true) :
    ∀ β β' : CL, WF P51359 β → WF P51359 β' → inV51359 (cxor β c) (cxor β' c') = inV51359 β β' := fun β β' w w' =>
  beqB_eq _ _ (allCL_app P51359 _ (allCL_app P51359 _ h β w) β' w')

theorem ne_ofNat (k : Nat) : Int.ofNat (k + 1) ≠ 0 := fun h => Nat.noConfusion (Int.ofNat.inj h)

-- point 1: x = -41216
def tp1 : TP := ⟨PtCert.mkQ (-41216) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (6221040) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨true, [false, true, false, true, false]⟩, ⟨true, [false, true, false, false, false]⟩⟩
theorem ok1 : TPok n51359 P51359 inV51359 tp1 :=
  ⟨onE_of_intZ 51359 _ _ rfl, nd_ofZ 51359 _ rfl rfl rfl,
   hc_of_intZ 51359 P51359 _ (PtCert.mkQ (16) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (115) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 2: x = 174087
def tp2 : TP := ⟨PtCert.mkQ (174087) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (69402684) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨false, [false, false, false, true, false]⟩, ⟨false, [true, false, false, false, true]⟩⟩
theorem ok2 : TPok n51359 P51359 inV51359 tp2 :=
  ⟨onE_of_intZ 51359 _ _ rfl, nd_ofZ 51359 _ rfl rfl rfl,
   hc_of_intZ 51359 P51359 _ (PtCert.mkQ (87) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (46) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 3: x = 377377/4
def tp3 : TP := ⟨PtCert.mkQ (377377) 4 (Nat.succ_pos 3) (1) (-94344) rfl, PtCert.mkQ (-194465271) 8 (Nat.succ_pos 7) (-1) (24308159) rfl, ⟨false, [false, true, true, false, true]⟩, ⟨false, [false, false, false, false, true]⟩⟩
theorem ok3 : TPok n51359 P51359 inV51359 tp3 :=
  ⟨onE_of_intZ 51359 _ _ rfl, nd_ofZ 51359 _ rfl rfl rfl,
   hc_of_intZ 51359 P51359 _ (PtCert.mkQ (13) 2 (Nat.succ_pos 1) (1) (-6) rfl) (PtCert.mkQ (77) 2 (Nat.succ_pos 1) (1) (-38) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 4: x = -136367/9
def tp4 : TP := ⟨PtCert.mkQ (-136367) 9 (Nat.succ_pos 8) (-1) (15152) rfl, PtCert.mkQ (163094932) 27 (Nat.succ_pos 26) (1) (-6040553) rfl, ⟨true, [false, false, false, true, false]⟩, ⟨true, [true, true, true, true, false]⟩⟩
theorem ok4 : TPok n51359 P51359 inV51359 tp4 :=
  ⟨onE_of_intZ 51359 _ _ rfl, nd_ofZ 51359 _ rfl rfl rfl,
   hc_of_intZ 51359 P51359 _ (PtCert.mkQ (77) 3 (Nat.succ_pos 2) (-1) (26) rfl) (PtCert.mkQ (13) 3 (Nat.succ_pos 2) (1) (-4) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

end TP51359

#print axioms TP51359.beqB_eq
#print axioms TP51359.vtor51359
#print axioms TP51359.inv_of_chk
#print axioms TP51359.ne_ofNat
#print axioms TP51359.ok1
#print axioms TP51359.ok2
#print axioms TP51359.ok3
#print axioms TP51359.ok4
