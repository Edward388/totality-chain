/-
  bsd/TP143021.lean — T39 (goal G289f-4h-5e2/5e3): the image V of E_143021 (32 classes: three Rank3Cert points and E[2])
  and five translation points away from E[2] whose first coordinates span all 32 sign/prime classes, with their
  certificates (points and square roots from tools/g289f4h_tp.py, a computation tool; everything is rechecked here by rfl).
    beqB, beqL, beqCL, inV143021    V-membership by Boolean comparison (no decidability instances)
    vtor143021                       the classes of E[2] lie in V
    tp1 … tp5, ok1 … ok5           the translation points and AssembleN.TPok for each
  Lean 4 core plus bsd/AssembleN, bsd/Tor143021, bsd/PtCertZ.
-/
import bsd.AssembleN
import bsd.Tor143021
import bsd.PtCertZ

set_option maxRecDepth 100000

namespace TP143021
open DetChain LibRing LibRat LibInt QModel QCls SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN
  QModelZ TorGen Tor143021 AssembleN PtCertZ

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
  (⟨false, [false, false, false, true]⟩, ⟨false, [true, false, true, false]⟩),
  (⟨false, [false, false, false, true]⟩, ⟨false, [true, true, true, false]⟩),
  (⟨false, [false, false, true, false]⟩, ⟨false, [false, false, true, false]⟩),
  (⟨false, [false, false, true, false]⟩, ⟨false, [false, true, true, false]⟩),
  (⟨false, [false, false, true, true]⟩, ⟨false, [true, false, false, false]⟩),
  (⟨false, [false, false, true, true]⟩, ⟨false, [true, true, false, false]⟩),
  (⟨false, [false, true, false, false]⟩, ⟨false, [false, false, false, false]⟩),
  (⟨false, [false, true, false, false]⟩, ⟨false, [false, true, false, false]⟩),
  (⟨false, [false, true, false, true]⟩, ⟨false, [true, false, true, false]⟩),
  (⟨false, [false, true, false, true]⟩, ⟨false, [true, true, true, false]⟩),
  (⟨false, [false, true, true, false]⟩, ⟨false, [false, false, true, false]⟩),
  (⟨false, [false, true, true, false]⟩, ⟨false, [false, true, true, false]⟩),
  (⟨false, [false, true, true, true]⟩, ⟨false, [true, false, false, false]⟩),
  (⟨false, [false, true, true, true]⟩, ⟨false, [true, true, false, false]⟩),
  (⟨true, [false, false, false, false]⟩, ⟨true, [false, false, true, true]⟩),
  (⟨true, [false, false, false, false]⟩, ⟨true, [false, true, true, true]⟩),
  (⟨true, [false, false, false, true]⟩, ⟨true, [true, false, false, true]⟩),
  (⟨true, [false, false, false, true]⟩, ⟨true, [true, true, false, true]⟩),
  (⟨true, [false, false, true, false]⟩, ⟨true, [false, false, false, true]⟩),
  (⟨true, [false, false, true, false]⟩, ⟨true, [false, true, false, true]⟩),
  (⟨true, [false, false, true, true]⟩, ⟨true, [true, false, true, true]⟩),
  (⟨true, [false, false, true, true]⟩, ⟨true, [true, true, true, true]⟩),
  (⟨true, [false, true, false, false]⟩, ⟨true, [false, false, true, true]⟩),
  (⟨true, [false, true, false, false]⟩, ⟨true, [false, true, true, true]⟩),
  (⟨true, [false, true, false, true]⟩, ⟨true, [true, false, false, true]⟩),
  (⟨true, [false, true, false, true]⟩, ⟨true, [true, true, false, true]⟩),
  (⟨true, [false, true, true, false]⟩, ⟨true, [false, false, false, true]⟩),
  (⟨true, [false, true, true, false]⟩, ⟨true, [false, true, false, true]⟩),
  (⟨true, [false, true, true, true]⟩, ⟨true, [true, false, true, true]⟩),
  (⟨true, [false, true, true, true]⟩, ⟨true, [true, true, true, true]⟩)]

def inV143021 (β β' : CL) : Bool := Vlist.any (fun p => beqCL p.1 β && beqCL p.2 β')

theorem vtor143021 : ∀ s t : Bool, inV143021 (tcA P143021 td143021 s t) (tcB P143021 td143021 s t) = true
  | false, false => rfl
  | true, false => rfl
  | false, true => rfl
  | true, true => rfl

def invChk (c c' : CL) : Bool :=
  allCL 4 (fun β => allCL 4 (fun β' => beqB (inV143021 (cxor β c) (cxor β' c')) (inV143021 β β')))

theorem inv_of_chk (c c' : CL) (h : invChk c c' = true) :
    ∀ β β' : CL, WF P143021 β → WF P143021 β' → inV143021 (cxor β c) (cxor β' c') = inV143021 β β' := fun β β' w w' =>
  beqB_eq _ _ (allCL_app P143021 _ (allCL_app P143021 _ h β w) β' w')

theorem ne_ofNat (k : Nat) : Int.ofNat (k + 1) ≠ 0 := fun h => Nat.noConfusion (Int.ofNat.inj h)

-- point 1: x = 4400892
def tp1 : TP := ⟨PtCert.mkQ (4400892) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (9227448054) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨false, [false, false, true, false]⟩, ⟨false, [false, true, true, false]⟩⟩
theorem ok1 : TPok n143021 P143021 inV143021 tp1 :=
  ⟨onE_of_intZ 143021 _ _ rfl, nd_ofZ 143021 _ rfl rfl rfl,
   hc_of_intZ 143021 P143021 _ (PtCert.mkQ (306) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (73) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 2: x = -1505927/324
def tp2 : TP := ⟨PtCert.mkQ (-1505927) 324 (Nat.succ_pos 323) (-13) (60423) rfl, PtCert.mkQ (56835190907) 5832 (Nat.succ_pos 5831) (-1909) (18603974527) rfl, ⟨true, [false, false, true, false]⟩, ⟨true, [false, false, false, true]⟩⟩
theorem ok2 : TPok n143021 P143021 inV143021 tp2 :=
  ⟨onE_of_intZ 143021 _ _ rfl, nd_ofZ 143021 _ rfl rfl rfl,
   hc_of_intZ 143021 P143021 _ (PtCert.mkQ (179) 18 (Nat.succ_pos 17) (-1) (10) rfl) (PtCert.mkQ (517) 18 (Nat.succ_pos 17) (7) (-201) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 3: x = -16216147/121
def tp3 : TP := ⟨PtCert.mkQ (-16216147) 121 (Nat.succ_pos 120) (39) (-5226692) rfl, PtCert.mkQ (-24334883172) 1331 (Nat.succ_pos 1330) (-581) (10622514743) rfl, ⟨true, [false, true, false, true]⟩, ⟨true, [true, false, false, true]⟩⟩
theorem ok3 : TPok n143021 P143021 inV143021 tp3 :=
  ⟨onE_of_intZ 143021 _ _ rfl, nd_ofZ 143021 _ rfl rfl rfl,
   hc_of_intZ 143021 P143021 _ (PtCert.mkQ (73) 11 (Nat.succ_pos 10) (-3) (20) rfl) (PtCert.mkQ (306) 11 (Nat.succ_pos 10) (5) (-139) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 4: x = 550431100/441
def tp4 : TP := ⟨PtCert.mkQ (550431100) 441 (Nat.succ_pos 440) (-143) (178484461) rfl, PtCert.mkQ (12828751087130) 9261 (Nat.succ_pos 9260) (-2458) (3404931451481) rfl, ⟨false, [false, true, true, false]⟩, ⟨false, [false, true, true, false]⟩⟩
theorem ok4 : TPok n143021 P143021 inV143021 tp4 :=
  ⟨onE_of_intZ 143021 _ _ rfl, nd_ofZ 143021 _ rfl rfl rfl,
   hc_of_intZ 143021 P143021 _ (PtCert.mkQ (830) 21 (Nat.succ_pos 20) (2) (-79) rfl) (PtCert.mkQ (781) 21 (Nat.succ_pos 20) (-5) (186) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

end TP143021

#print axioms TP143021.beqB_eq
#print axioms TP143021.vtor143021
#print axioms TP143021.inv_of_chk
#print axioms TP143021.ne_ofNat
#print axioms TP143021.ok1
#print axioms TP143021.ok2
#print axioms TP143021.ok3
#print axioms TP143021.ok4
