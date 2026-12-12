/-
  bsd/TP158774.lean — T39 (goal G289f-4h-5e2/5e3): the image V of E_158774 (32 classes: three Rank3Cert points and E[2])
  and five translation points away from E[2] whose first coordinates span all 32 sign/prime classes, with their
  certificates (points and square roots from tools/g289f4h_tp.py, a computation tool; everything is rechecked here by rfl).
    beqB, beqL, beqCL, inV158774    V-membership by Boolean comparison (no decidability instances)
    vtor158774                       the classes of E[2] lie in V
    tp1 … tp5, ok1 … ok5           the translation points and AssembleN.TPok for each
  Lean 4 core plus bsd/AssembleN, bsd/Tor158774, bsd/PtCertZ.
-/
import bsd.AssembleN
import bsd.Tor158774
import bsd.PtCertZ

set_option maxRecDepth 100000

namespace TP158774
open DetChain LibRing LibRat LibInt QModel QCls SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN
  QModelZ TorGen Tor158774 AssembleN PtCertZ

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
  (⟨false, [false, false, false, true]⟩, ⟨false, [true, false, true, true]⟩),
  (⟨false, [false, false, true, false]⟩, ⟨false, [true, false, true, false]⟩),
  (⟨false, [false, false, true, true]⟩, ⟨false, [false, false, false, true]⟩),
  (⟨false, [false, true, false, false]⟩, ⟨false, [true, false, true, true]⟩),
  (⟨false, [false, true, false, true]⟩, ⟨false, [false, false, false, false]⟩),
  (⟨false, [false, true, true, false]⟩, ⟨false, [false, false, false, true]⟩),
  (⟨false, [false, true, true, true]⟩, ⟨false, [true, false, true, false]⟩),
  (⟨false, [true, false, false, false]⟩, ⟨false, [false, false, true, false]⟩),
  (⟨false, [true, false, false, true]⟩, ⟨false, [true, false, false, true]⟩),
  (⟨false, [true, false, true, false]⟩, ⟨false, [true, false, false, false]⟩),
  (⟨false, [true, false, true, true]⟩, ⟨false, [false, false, true, true]⟩),
  (⟨false, [true, true, false, false]⟩, ⟨false, [true, false, false, true]⟩),
  (⟨false, [true, true, false, true]⟩, ⟨false, [false, false, true, false]⟩),
  (⟨false, [true, true, true, false]⟩, ⟨false, [false, false, true, true]⟩),
  (⟨false, [true, true, true, true]⟩, ⟨false, [true, false, false, false]⟩),
  (⟨true, [false, false, false, false]⟩, ⟨true, [true, true, true, true]⟩),
  (⟨true, [false, false, false, true]⟩, ⟨true, [false, true, false, false]⟩),
  (⟨true, [false, false, true, false]⟩, ⟨true, [false, true, false, true]⟩),
  (⟨true, [false, false, true, true]⟩, ⟨true, [true, true, true, false]⟩),
  (⟨true, [false, true, false, false]⟩, ⟨true, [false, true, false, false]⟩),
  (⟨true, [false, true, false, true]⟩, ⟨true, [true, true, true, true]⟩),
  (⟨true, [false, true, true, false]⟩, ⟨true, [true, true, true, false]⟩),
  (⟨true, [false, true, true, true]⟩, ⟨true, [false, true, false, true]⟩),
  (⟨true, [true, false, false, false]⟩, ⟨true, [true, true, false, true]⟩),
  (⟨true, [true, false, false, true]⟩, ⟨true, [false, true, true, false]⟩),
  (⟨true, [true, false, true, false]⟩, ⟨true, [false, true, true, true]⟩),
  (⟨true, [true, false, true, true]⟩, ⟨true, [true, true, false, false]⟩),
  (⟨true, [true, true, false, false]⟩, ⟨true, [false, true, true, false]⟩),
  (⟨true, [true, true, false, true]⟩, ⟨true, [true, true, false, true]⟩),
  (⟨true, [true, true, true, false]⟩, ⟨true, [true, true, false, false]⟩),
  (⟨true, [true, true, true, true]⟩, ⟨true, [false, true, true, true]⟩)]

def inV158774 (β β' : CL) : Bool := Vlist.any (fun p => beqCL p.1 β && beqCL p.2 β')

theorem vtor158774 : ∀ s t : Bool, inV158774 (tcA P158774 td158774 s t) (tcB P158774 td158774 s t) = true
  | false, false => rfl
  | true, false => rfl
  | false, true => rfl
  | true, true => rfl

def invChk (c c' : CL) : Bool :=
  allCL 4 (fun β => allCL 4 (fun β' => beqB (inV158774 (cxor β c) (cxor β' c')) (inV158774 β β')))

theorem inv_of_chk (c c' : CL) (h : invChk c c' = true) :
    ∀ β β' : CL, WF P158774 β → WF P158774 β' → inV158774 (cxor β c) (cxor β' c') = inV158774 β β' := fun β β' w w' =>
  beqB_eq _ _ (allCL_app P158774 _ (allCL_app P158774 _ h β w) β' w')

theorem ne_ofNat (k : Nat) : Int.ofNat (k + 1) ≠ 0 := fun h => Nat.noConfusion (Int.ofNat.inj h)

-- point 1: x = -52052
def tp1 : TP := ⟨PtCert.mkQ (-52052) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (34222188) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨true, [false, true, true, false]⟩, ⟨true, [true, true, true, false]⟩⟩
theorem ok1 : TPok n158774 P158774 inV158774 tp1 :=
  ⟨onE_of_intZ 158774 _ _ rfl, nd_ofZ 158774 _ rfl rfl rfl,
   hc_of_intZ 158774 P158774 _ (PtCert.mkQ (26) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (37) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 2: x = 174262
def tp2 : TP := ⟨PtCert.mkQ (174262) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (29980896) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨false, [true, false, true, false]⟩, ⟨false, [true, false, false, false]⟩⟩
theorem ok2 : TPok n158774 P158774 inV158774 tp2 :=
  ⟨onE_of_intZ 158774 _ _ rfl, nd_ofZ 158774 _ rfl rfl rfl,
   hc_of_intZ 158774 P158774 _ (PtCert.mkQ (89) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (88) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 3: x = 447458
def tp3 : TP := ⟨PtCert.mkQ (447458) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (279838152) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨false, [true, false, false, false]⟩, ⟨false, [false, false, true, false]⟩⟩
theorem ok3 : TPok n158774 P158774 inV158774 tp3 :=
  ⟨onE_of_intZ 158774 _ _ rfl, nd_ofZ 158774 _ rfl rfl rfl,
   hc_of_intZ 158774 P158774 _ (PtCert.mkQ (473) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (162) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 4: x = 2822878/9
def tp4 : TP := ⟨PtCert.mkQ (2822878) 9 (Nat.succ_pos 8) (1) (-313653) rfl, PtCert.mkQ (-4090273928) 27 (Nat.succ_pos 26) (-1) (151491627) rfl, ⟨false, [true, false, false, true]⟩, ⟨false, [true, false, false, true]⟩⟩
theorem ok4 : TPok n158774 P158774 inV158774 tp4 :=
  ⟨onE_of_intZ 158774 _ _ rfl, nd_ofZ 158774 _ rfl rfl rfl,
   hc_of_intZ 158774 P158774 _ (PtCert.mkQ (37) 3 (Nat.succ_pos 2) (1) (-12) rfl) (PtCert.mkQ (26) 3 (Nat.succ_pos 2) (-1) (9) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 5: x = 54625473/16
def tp5 : TP := ⟨PtCert.mkQ (54625473) 16 (Nat.succ_pos 15) (1) (-3414092) rfl, PtCert.mkQ (-403294844127) 64 (Nat.succ_pos 63) (31) (-195345940124) rfl, ⟨false, [false, true, false, true]⟩, ⟨false, [false, false, false, false]⟩⟩
theorem ok5 : TPok n158774 P158774 inV158774 tp5 :=
  ⟨onE_of_intZ 158774 _ _ rfl, nd_ofZ 158774 _ rfl rfl rfl,
   hc_of_intZ 158774 P158774 _ (PtCert.mkQ (87) 4 (Nat.succ_pos 3) (-1) (22) rfl) (PtCert.mkQ (7217) 4 (Nat.succ_pos 3) (1) (-1804) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

end TP158774

#print axioms TP158774.beqB_eq
#print axioms TP158774.vtor158774
#print axioms TP158774.inv_of_chk
#print axioms TP158774.ne_ofNat
#print axioms TP158774.ok1
#print axioms TP158774.ok2
#print axioms TP158774.ok3
#print axioms TP158774.ok4
#print axioms TP158774.ok5
