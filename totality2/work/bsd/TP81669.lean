/-
  bsd/TP81669.lean — T39 (goal G289f-4h-5e2/5e3): the image V of E_81669 (32 classes: three Rank3Cert points and E[2])
  and five translation points away from E[2] whose first coordinates span all 32 sign/prime classes, with their
  certificates (points and square roots from tools/g289f4h_tp.py, a computation tool; everything is rechecked here by rfl).
    beqB, beqL, beqCL, inV81669    V-membership by Boolean comparison (no decidability instances)
    vtor81669                       the classes of E[2] lie in V
    tp1 … tp5, ok1 … ok5           the translation points and AssembleN.TPok for each
  Lean 4 core plus bsd/AssembleN, bsd/Tor81669, bsd/PtCertZ.
-/
import bsd.AssembleN
import bsd.Tor81669
import bsd.PtCertZ

set_option maxRecDepth 100000

namespace TP81669
open DetChain LibRing LibRat LibInt QModel QCls SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN
  QModelZ TorGen Tor81669 AssembleN PtCertZ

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
  (⟨false, [false, false, true, false]⟩, ⟨false, [false, false, true, false]⟩),
  (⟨false, [false, false, true, false]⟩, ⟨false, [false, false, true, true]⟩),
  (⟨false, [false, false, true, true]⟩, ⟨false, [false, false, true, false]⟩),
  (⟨false, [false, false, true, true]⟩, ⟨false, [false, false, true, true]⟩),
  (⟨false, [false, true, false, false]⟩, ⟨false, [true, false, true, false]⟩),
  (⟨false, [false, true, false, false]⟩, ⟨false, [true, false, true, true]⟩),
  (⟨false, [false, true, false, true]⟩, ⟨false, [true, false, true, false]⟩),
  (⟨false, [false, true, false, true]⟩, ⟨false, [true, false, true, true]⟩),
  (⟨false, [false, true, true, false]⟩, ⟨false, [true, false, false, false]⟩),
  (⟨false, [false, true, true, false]⟩, ⟨false, [true, false, false, true]⟩),
  (⟨false, [false, true, true, true]⟩, ⟨false, [true, false, false, false]⟩),
  (⟨false, [false, true, true, true]⟩, ⟨false, [true, false, false, true]⟩),
  (⟨true, [false, false, false, false]⟩, ⟨true, [false, true, true, false]⟩),
  (⟨true, [false, false, false, false]⟩, ⟨true, [false, true, true, true]⟩),
  (⟨true, [false, false, false, true]⟩, ⟨true, [false, true, true, false]⟩),
  (⟨true, [false, false, false, true]⟩, ⟨true, [false, true, true, true]⟩),
  (⟨true, [false, false, true, false]⟩, ⟨true, [false, true, false, false]⟩),
  (⟨true, [false, false, true, false]⟩, ⟨true, [false, true, false, true]⟩),
  (⟨true, [false, false, true, true]⟩, ⟨true, [false, true, false, false]⟩),
  (⟨true, [false, false, true, true]⟩, ⟨true, [false, true, false, true]⟩),
  (⟨true, [false, true, false, false]⟩, ⟨true, [true, true, false, false]⟩),
  (⟨true, [false, true, false, false]⟩, ⟨true, [true, true, false, true]⟩),
  (⟨true, [false, true, false, true]⟩, ⟨true, [true, true, false, false]⟩),
  (⟨true, [false, true, false, true]⟩, ⟨true, [true, true, false, true]⟩),
  (⟨true, [false, true, true, false]⟩, ⟨true, [true, true, true, false]⟩),
  (⟨true, [false, true, true, false]⟩, ⟨true, [true, true, true, true]⟩),
  (⟨true, [false, true, true, true]⟩, ⟨true, [true, true, true, false]⟩),
  (⟨true, [false, true, true, true]⟩, ⟨true, [true, true, true, true]⟩)]

def inV81669 (β β' : CL) : Bool := Vlist.any (fun p => beqCL p.1 β && beqCL p.2 β')

theorem vtor81669 : ∀ s t : Bool, inV81669 (tcA P81669 td81669 s t) (tcB P81669 td81669 s t) = true
  | false, false => rfl
  | true, false => rfl
  | false, true => rfl
  | true, true => rfl

def invChk (c c' : CL) : Bool :=
  allCL 4 (fun β => allCL 4 (fun β' => beqB (inV81669 (cxor β c) (cxor β' c')) (inV81669 β β')))

theorem inv_of_chk (c c' : CL) (h : invChk c c' = true) :
    ∀ β β' : CL, WF P81669 β → WF P81669 β' → inV81669 (cxor β c) (cxor β' c') = inV81669 β β' := fun β β' w w' =>
  beqB_eq _ _ (allCL_app P81669 _ (allCL_app P81669 _ h β w) β' w')

theorem ne_ofNat (k : Nat) : Int.ofNat (k + 1) ≠ 0 := fun h => Nat.noConfusion (Int.ofNat.inj h)

-- point 1: x = -86247/4
def tp1 : TP := ⟨PtCert.mkQ (-86247) 4 (Nat.succ_pos 3) (-1) (21562) rfl, PtCert.mkQ (92533707) 8 (Nat.succ_pos 7) (3) (-34700140) rfl, ⟨true, [false, false, true, false]⟩, ⟨true, [false, true, false, false]⟩⟩
theorem ok1 : TPok n81669 P81669 inV81669 tp1 :=
  ⟨onE_of_intZ 81669 _ _ rfl, nd_ofZ 81669 _ rfl rfl rfl,
   hc_of_intZ 81669 P81669 _ (PtCert.mkQ (111) 2 (Nat.succ_pos 1) (1) (-55) rfl) (PtCert.mkQ (371) 2 (Nat.succ_pos 1) (1) (-185) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 2: x = -1550883/49
def tp2 : TP := ⟨PtCert.mkQ (-1550883) 49 (Nat.succ_pos 48) (3) (-94952) rfl, PtCert.mkQ (4594125276) 343 (Nat.succ_pos 342) (62) (-830424977) rfl, ⟨true, [false, true, false, false]⟩, ⟨true, [true, true, false, false]⟩⟩
theorem ok2 : TPok n81669 P81669 inV81669 tp2 :=
  ⟨onE_of_intZ 81669 _ _ rfl, nd_ofZ 81669 _ rfl rfl rfl,
   hc_of_intZ 81669 P81669 _ (PtCert.mkQ (719) 7 (Nat.succ_pos 6) (3) (-308) rfl) (PtCert.mkQ (962) 7 (Nat.succ_pos 6) (-2) (275) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 3: x = 29878492/81
def tp3 : TP := ⟨PtCert.mkQ (29878492) 81 (Nat.succ_pos 80) (-11) (4057573) rfl, PtCert.mkQ (-159266289266) 729 (Nat.succ_pos 728) (341) (-74499046145) rfl, ⟨false, [false, false, true, false]⟩, ⟨false, [false, false, true, false]⟩⟩
theorem ok3 : TPok n81669 P81669 inV81669 tp3 :=
  ⟨onE_of_intZ 81669 _ _ rfl, nd_ofZ 81669 _ rfl rfl rfl,
   hc_of_intZ 81669 P81669 _ (PtCert.mkQ (2066) 9 (Nat.succ_pos 8) (2) (-459) rfl) (PtCert.mkQ (1823) 9 (Nat.succ_pos 8) (2) (-405) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 4: x = -133575483/2809
def tp4 : TP := ⟨PtCert.mkQ (-133575483) 2809 (Nat.succ_pos 2808) (-1128) (53639425) rfl, PtCert.mkQ (-2155578726204) 148877 (Nat.succ_pos 148876) (11548) (-167202611083) rfl, ⟨true, [false, true, false, true]⟩, ⟨true, [true, true, false, false]⟩⟩
theorem ok4 : TPok n81669 P81669 inV81669 tp4 :=
  ⟨onE_of_intZ 81669 _ _ rfl, nd_ofZ 81669 _ rfl rfl rfl,
   hc_of_intZ 81669 P81669 _ (PtCert.mkQ (107) 53 (Nat.succ_pos 52) (1) (-2) rfl) (PtCert.mkQ (7778) 53 (Nat.succ_pos 52) (4) (-587) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

end TP81669

#print axioms TP81669.beqB_eq
#print axioms TP81669.vtor81669
#print axioms TP81669.inv_of_chk
#print axioms TP81669.ne_ofNat
#print axioms TP81669.ok1
#print axioms TP81669.ok2
#print axioms TP81669.ok3
#print axioms TP81669.ok4
