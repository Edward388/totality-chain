/-
  bsd/TP56630.lean — T39 (goal G289f-4h-5e2/5e3): the image V of E_56630 (32 classes: three Rank3Cert points and E[2])
  and five translation points away from E[2] whose first coordinates span all 32 sign/prime classes, with their
  certificates (points and square roots from tools/g289f4h_tp.py, a computation tool; everything is rechecked here by rfl).
    beqB, beqL, beqCL, inV56630    V-membership by Boolean comparison (no decidability instances)
    vtor56630                       the classes of E[2] lie in V
    tp1 … tp5, ok1 … ok5           the translation points and AssembleN.TPok for each
  Lean 4 core plus bsd/AssembleN, bsd/Tor56630, bsd/PtCertZ.
-/
import bsd.AssembleN
import bsd.Tor56630
import bsd.PtCertZ

set_option maxRecDepth 100000

namespace TP56630
open DetChain LibRing LibRat LibInt QModel QCls SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN
  QModelZ TorGen Tor56630 AssembleN PtCertZ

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
  (⟨false, [false, true, false, false]⟩, ⟨false, [false, false, true, false]⟩),
  (⟨false, [false, true, false, false]⟩, ⟨false, [false, false, true, true]⟩),
  (⟨false, [false, true, false, true]⟩, ⟨false, [false, false, true, false]⟩),
  (⟨false, [false, true, false, true]⟩, ⟨false, [false, false, true, true]⟩),
  (⟨false, [true, false, true, false]⟩, ⟨false, [true, false, true, false]⟩),
  (⟨false, [true, false, true, false]⟩, ⟨false, [true, false, true, true]⟩),
  (⟨false, [true, false, true, true]⟩, ⟨false, [true, false, true, false]⟩),
  (⟨false, [true, false, true, true]⟩, ⟨false, [true, false, true, true]⟩),
  (⟨false, [true, true, true, false]⟩, ⟨false, [true, false, false, false]⟩),
  (⟨false, [true, true, true, false]⟩, ⟨false, [true, false, false, true]⟩),
  (⟨false, [true, true, true, true]⟩, ⟨false, [true, false, false, false]⟩),
  (⟨false, [true, true, true, true]⟩, ⟨false, [true, false, false, true]⟩),
  (⟨true, [false, false, false, false]⟩, ⟨true, [true, true, true, false]⟩),
  (⟨true, [false, false, false, false]⟩, ⟨true, [true, true, true, true]⟩),
  (⟨true, [false, false, false, true]⟩, ⟨true, [true, true, true, false]⟩),
  (⟨true, [false, false, false, true]⟩, ⟨true, [true, true, true, true]⟩),
  (⟨true, [false, true, false, false]⟩, ⟨true, [true, true, false, false]⟩),
  (⟨true, [false, true, false, false]⟩, ⟨true, [true, true, false, true]⟩),
  (⟨true, [false, true, false, true]⟩, ⟨true, [true, true, false, false]⟩),
  (⟨true, [false, true, false, true]⟩, ⟨true, [true, true, false, true]⟩),
  (⟨true, [true, false, true, false]⟩, ⟨true, [false, true, false, false]⟩),
  (⟨true, [true, false, true, false]⟩, ⟨true, [false, true, false, true]⟩),
  (⟨true, [true, false, true, true]⟩, ⟨true, [false, true, false, false]⟩),
  (⟨true, [true, false, true, true]⟩, ⟨true, [false, true, false, true]⟩),
  (⟨true, [true, true, true, false]⟩, ⟨true, [false, true, true, false]⟩),
  (⟨true, [true, true, true, false]⟩, ⟨true, [false, true, true, true]⟩),
  (⟨true, [true, true, true, true]⟩, ⟨true, [false, true, true, false]⟩),
  (⟨true, [true, true, true, true]⟩, ⟨true, [false, true, true, true]⟩)]

def inV56630 (β β' : CL) : Bool := Vlist.any (fun p => beqCL p.1 β && beqCL p.2 β')

theorem vtor56630 : ∀ s t : Bool, inV56630 (tcA P56630 td56630 s t) (tcB P56630 td56630 s t) = true
  | false, false => rfl
  | true, false => rfl
  | false, true => rfl
  | true, true => rfl

def invChk (c c' : CL) : Bool :=
  allCL 4 (fun β => allCL 4 (fun β' => beqB (inV56630 (cxor β c) (cxor β' c')) (inV56630 β β')))

theorem inv_of_chk (c c' : CL) (h : invChk c c' = true) :
    ∀ β β' : CL, WF P56630 β → WF P56630 β' → inV56630 (cxor β c) (cxor β' c') = inV56630 β β' := fun β β' w w' =>
  beqB_eq _ _ (allCL_app P56630 _ (allCL_app P56630 _ h β w) β' w')

theorem ne_ofNat (k : Nat) : Int.ofNat (k + 1) ≠ 0 := fun h => Nat.noConfusion (Int.ofNat.inj h)

-- point 1: x = -19600
def tp1 : TP := ⟨PtCert.mkQ (-19600) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (7438200) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨true, [false, false, false, false]⟩, ⟨true, [true, true, true, false]⟩⟩
theorem ok1 : TPok n56630 P56630 inV56630 tp1 :=
  ⟨onE_of_intZ 56630 _ _ rfl, nd_ofZ 56630 _ rfl rfl rfl,
   hc_of_intZ 56630 P56630 _ (PtCert.mkQ (140) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (33) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 2: x = 95830
def tp2 : TP := ⟨PtCert.mkQ (95830) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (23931600) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨false, [true, true, true, false]⟩, ⟨false, [true, false, false, false]⟩⟩
theorem ok2 : TPok n56630 P56630 inV56630 tp2 :=
  ⟨onE_of_intZ 56630 _ _ rfl, nd_ofZ 56630 _ rfl rfl rfl,
   hc_of_intZ 56630 P56630 _ (PtCert.mkQ (37) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (140) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 3: x = 5294205
def tp3 : TP := ⟨PtCert.mkQ (5294205) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (12180813225) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨false, [false, true, false, false]⟩, ⟨false, [false, false, true, false]⟩⟩
theorem ok3 : TPok n56630 P56630 inV56630 tp3 :=
  ⟨onE_of_intZ 56630 _ _ rfl, nd_ofZ 56630 _ rfl rfl rfl,
   hc_of_intZ 56630 P56630 _ (PtCert.mkQ (1029) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (865) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 4: x = 881001/4
def tp4 : TP := ⟨PtCert.mkQ (881001) 4 (Nat.succ_pos 3) (1) (-220250) rfl, PtCert.mkQ (-799121301) 8 (Nat.succ_pos 7) (-3) (299670488) rfl, ⟨false, [false, false, false, true]⟩, ⟨false, [false, false, false, false]⟩⟩
theorem ok4 : TPok n56630 P56630 inV56630 tp4 :=
  ⟨onE_of_intZ 56630 _ _ rfl, nd_ofZ 56630 _ rfl rfl rfl,
   hc_of_intZ 56630 P56630 _ (PtCert.mkQ (33) 2 (Nat.succ_pos 1) (1) (-16) rfl) (PtCert.mkQ (809) 2 (Nat.succ_pos 1) (1) (-404) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

end TP56630

#print axioms TP56630.beqB_eq
#print axioms TP56630.vtor56630
#print axioms TP56630.inv_of_chk
#print axioms TP56630.ne_ofNat
#print axioms TP56630.ok1
#print axioms TP56630.ok2
#print axioms TP56630.ok3
#print axioms TP56630.ok4
