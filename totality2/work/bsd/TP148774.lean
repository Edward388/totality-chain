/-
  bsd/TP148774.lean — T39 (goal G289f-4h-5e2/5e3): the image V of E_148774 (32 classes: three Rank3Cert points and E[2])
  and five translation points away from E[2] whose first coordinates span all 32 sign/prime classes, with their
  certificates (points and square roots from tools/g289f4h_tp.py, a computation tool; everything is rechecked here by rfl).
    beqB, beqL, beqCL, inV148774    V-membership by Boolean comparison (no decidability instances)
    vtor148774                       the classes of E[2] lie in V
    tp1 … tp5, ok1 … ok5           the translation points and AssembleN.TPok for each
  Lean 4 core plus bsd/AssembleN, bsd/Tor148774, bsd/PtCertZ.
-/
import bsd.AssembleN
import bsd.Tor148774
import bsd.PtCertZ

set_option maxRecDepth 100000

namespace TP148774
open DetChain LibRing LibRat LibInt QModel QCls SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN
  QModelZ TorGen Tor148774 AssembleN PtCertZ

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
  (⟨false, [false, false, false]⟩, ⟨false, [false, true, false]⟩),
  (⟨false, [false, false, true]⟩, ⟨false, [true, false, true]⟩),
  (⟨false, [false, false, true]⟩, ⟨false, [true, true, true]⟩),
  (⟨false, [false, true, false]⟩, ⟨false, [false, false, false]⟩),
  (⟨false, [false, true, false]⟩, ⟨false, [false, true, false]⟩),
  (⟨false, [false, true, true]⟩, ⟨false, [true, false, true]⟩),
  (⟨false, [false, true, true]⟩, ⟨false, [true, true, true]⟩),
  (⟨false, [true, false, false]⟩, ⟨false, [false, false, true]⟩),
  (⟨false, [true, false, false]⟩, ⟨false, [false, true, true]⟩),
  (⟨false, [true, false, true]⟩, ⟨false, [true, false, false]⟩),
  (⟨false, [true, false, true]⟩, ⟨false, [true, true, false]⟩),
  (⟨false, [true, true, false]⟩, ⟨false, [false, false, true]⟩),
  (⟨false, [true, true, false]⟩, ⟨false, [false, true, true]⟩),
  (⟨false, [true, true, true]⟩, ⟨false, [true, false, false]⟩),
  (⟨false, [true, true, true]⟩, ⟨false, [true, true, false]⟩),
  (⟨true, [false, false, false]⟩, ⟨true, [true, false, true]⟩),
  (⟨true, [false, false, false]⟩, ⟨true, [true, true, true]⟩),
  (⟨true, [false, false, true]⟩, ⟨true, [false, false, false]⟩),
  (⟨true, [false, false, true]⟩, ⟨true, [false, true, false]⟩),
  (⟨true, [false, true, false]⟩, ⟨true, [true, false, true]⟩),
  (⟨true, [false, true, false]⟩, ⟨true, [true, true, true]⟩),
  (⟨true, [false, true, true]⟩, ⟨true, [false, false, false]⟩),
  (⟨true, [false, true, true]⟩, ⟨true, [false, true, false]⟩),
  (⟨true, [true, false, false]⟩, ⟨true, [true, false, false]⟩),
  (⟨true, [true, false, false]⟩, ⟨true, [true, true, false]⟩),
  (⟨true, [true, false, true]⟩, ⟨true, [false, false, true]⟩),
  (⟨true, [true, false, true]⟩, ⟨true, [false, true, true]⟩),
  (⟨true, [true, true, false]⟩, ⟨true, [true, false, false]⟩),
  (⟨true, [true, true, false]⟩, ⟨true, [true, true, false]⟩),
  (⟨true, [true, true, true]⟩, ⟨true, [false, false, true]⟩),
  (⟨true, [true, true, true]⟩, ⟨true, [false, true, true]⟩)]

def inV148774 (β β' : CL) : Bool := Vlist.any (fun p => beqCL p.1 β && beqCL p.2 β')

theorem vtor148774 : ∀ s t : Bool, inV148774 (tcA P148774 td148774 s t) (tcB P148774 td148774 s t) = true
  | false, false => rfl
  | true, false => rfl
  | false, true => rfl
  | true, true => rfl

def invChk (c c' : CL) : Bool :=
  allCL 3 (fun β => allCL 3 (fun β' => beqB (inV148774 (cxor β c) (cxor β' c')) (inV148774 β β')))

theorem inv_of_chk (c c' : CL) (h : invChk c c' = true) :
    ∀ β β' : CL, WF P148774 β → WF P148774 β' → inV148774 (cxor β c) (cxor β' c') = inV148774 β β' := fun β β' w w' =>
  beqB_eq _ _ (allCL_app P148774 _ (allCL_app P148774 _ h β w) β' w')

theorem ne_ofNat (k : Nat) : Int.ofNat (k + 1) ≠ 0 := fun h => Nat.noConfusion (Int.ofNat.inj h)

-- point 1: x = -11975618/81
def tp1 : TP := ⟨PtCert.mkQ (-11975618) 81 (Nat.succ_pos 80) (-22) (3252637) rfl, PtCert.mkQ (-4647753496) 729 (Nat.succ_pos 728) (181) (-1153968975) rfl, ⟨true, [true, false, false]⟩, ⟨true, [true, false, false]⟩⟩
theorem ok1 : TPok n148774 P148774 inV148774 tp1 :=
  ⟨onE_of_intZ 148774 _ _ rfl, nd_ofZ 148774 _ rfl rfl rfl,
   hc_of_intZ 148774 P148774 _ (PtCert.mkQ (2447) 9 (Nat.succ_pos 8) (-1) (272) rfl) (PtCert.mkQ (3466) 9 (Nat.succ_pos 8) (1) (-385) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 2: x = -181510850/3249
def tp2 : TP := ⟨PtCert.mkQ (-181510850) 3249 (Nat.succ_pos 3248) (1148) (-64134951) rfl, PtCert.mkQ (6035620923640) 185193 (Nat.succ_pos 185192) (-82898) (2701726865097) rfl, ⟨true, [true, true, false]⟩, ⟨true, [true, true, false]⟩⟩
theorem ok2 : TPok n148774 P148774 inV148774 tp2 :=
  ⟨onE_of_intZ 148774 _ _ rfl, nd_ofZ 148774 _ rfl rfl rfl,
   hc_of_intZ 148774 P148774 _ (PtCert.mkQ (1115) 57 (Nat.succ_pos 56) (-16) (313) rfl) (PtCert.mkQ (2134) 57 (Nat.succ_pos 56) (16) (-599) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 3: x = -2392383744/18769
def tp3 : TP := ⟨PtCert.mkQ (-2392383744) 18769 (Nat.succ_pos 18768) (4719) (-601505615) rfl, PtCert.mkQ (70434269489760) 2571353 (Nat.succ_pos 2571352) (-392803) (10759624352777) rfl, ⟨true, [false, false, false]⟩, ⟨true, [true, false, true]⟩⟩
theorem ok3 : TPok n148774 P148774 inV148774 tp3 :=
  ⟨onE_of_intZ 148774 _ _ rfl, nd_ofZ 148774 _ rfl rfl rfl,
   hc_of_intZ 148774 P148774 _ (PtCert.mkQ (48912) 137 (Nat.succ_pos 136) (46) (-16423) rfl) (PtCert.mkQ (1595) 137 (Nat.succ_pos 136) (-14) (163) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 4: x = 4640481164/14161
def tp4 : TP := ⟨PtCert.mkQ (4640481164) 14161 (Nat.succ_pos 14160) (4909) (-1608652075) rfl, PtCert.mkQ (-281658266359140) 1685159 (Nat.succ_pos 1685158) (-461259) (77095045798379) rfl, ⟨false, [false, false, true]⟩, ⟨false, [true, false, true]⟩⟩
theorem ok4 : TPok n148774 P148774 inV148774 tp4 :=
  ⟨onE_of_intZ 148774 _ _ rfl, nd_ofZ 148774 _ rfl rfl rfl,
   hc_of_intZ 148774 P148774 _ (PtCert.mkQ (2134) 119 (Nat.succ_pos 118) (-15) (269) rfl) (PtCert.mkQ (1115) 119 (Nat.succ_pos 118) (46) (-431) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

end TP148774

#print axioms TP148774.beqB_eq
#print axioms TP148774.vtor148774
#print axioms TP148774.inv_of_chk
#print axioms TP148774.ne_ofNat
#print axioms TP148774.ok1
#print axioms TP148774.ok2
#print axioms TP148774.ok3
#print axioms TP148774.ok4
