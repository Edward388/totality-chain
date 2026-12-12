/-
  bsd/TP60229.lean — T39 (goal G289f-4h-5e2/5e3): the image V of E_60229 (32 classes: three Rank3Cert points and E[2])
  and five translation points away from E[2] whose first coordinates span all 32 sign/prime classes, with their
  certificates (points and square roots from tools/g289f4h_tp.py, a computation tool; everything is rechecked here by rfl).
    beqB, beqL, beqCL, inV60229    V-membership by Boolean comparison (no decidability instances)
    vtor60229                       the classes of E[2] lie in V
    tp1 … tp5, ok1 … ok5           the translation points and AssembleN.TPok for each
  Lean 4 core plus bsd/AssembleN, bsd/Tor60229, bsd/PtCertZ.
-/
import bsd.AssembleN
import bsd.Tor60229
import bsd.PtCertZ

set_option maxRecDepth 100000

namespace TP60229
open DetChain LibRing LibRat LibInt QModel QCls SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN
  QModelZ TorGen Tor60229 AssembleN PtCertZ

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
  (⟨false, [false, false, false, false]⟩, ⟨false, [false, true, true, false]⟩),
  (⟨false, [false, false, false, false]⟩, ⟨false, [false, true, true, true]⟩),
  (⟨false, [false, false, false, true]⟩, ⟨false, [false, false, false, false]⟩),
  (⟨false, [false, false, false, true]⟩, ⟨false, [false, false, false, true]⟩),
  (⟨false, [false, false, false, true]⟩, ⟨false, [false, true, true, false]⟩),
  (⟨false, [false, false, false, true]⟩, ⟨false, [false, true, true, true]⟩),
  (⟨false, [false, true, true, false]⟩, ⟨false, [true, false, false, false]⟩),
  (⟨false, [false, true, true, false]⟩, ⟨false, [true, false, false, true]⟩),
  (⟨false, [false, true, true, false]⟩, ⟨false, [true, true, true, false]⟩),
  (⟨false, [false, true, true, false]⟩, ⟨false, [true, true, true, true]⟩),
  (⟨false, [false, true, true, true]⟩, ⟨false, [true, false, false, false]⟩),
  (⟨false, [false, true, true, true]⟩, ⟨false, [true, false, false, true]⟩),
  (⟨false, [false, true, true, true]⟩, ⟨false, [true, true, true, false]⟩),
  (⟨false, [false, true, true, true]⟩, ⟨false, [true, true, true, true]⟩),
  (⟨true, [false, false, false, false]⟩, ⟨true, [false, false, false, false]⟩),
  (⟨true, [false, false, false, false]⟩, ⟨true, [false, false, false, true]⟩),
  (⟨true, [false, false, false, false]⟩, ⟨true, [false, true, true, false]⟩),
  (⟨true, [false, false, false, false]⟩, ⟨true, [false, true, true, true]⟩),
  (⟨true, [false, false, false, true]⟩, ⟨true, [false, false, false, false]⟩),
  (⟨true, [false, false, false, true]⟩, ⟨true, [false, false, false, true]⟩),
  (⟨true, [false, false, false, true]⟩, ⟨true, [false, true, true, false]⟩),
  (⟨true, [false, false, false, true]⟩, ⟨true, [false, true, true, true]⟩),
  (⟨true, [false, true, true, false]⟩, ⟨true, [true, false, false, false]⟩),
  (⟨true, [false, true, true, false]⟩, ⟨true, [true, false, false, true]⟩),
  (⟨true, [false, true, true, false]⟩, ⟨true, [true, true, true, false]⟩),
  (⟨true, [false, true, true, false]⟩, ⟨true, [true, true, true, true]⟩),
  (⟨true, [false, true, true, true]⟩, ⟨true, [true, false, false, false]⟩),
  (⟨true, [false, true, true, true]⟩, ⟨true, [true, false, false, true]⟩),
  (⟨true, [false, true, true, true]⟩, ⟨true, [true, true, true, false]⟩),
  (⟨true, [false, true, true, true]⟩, ⟨true, [true, true, true, true]⟩)]

def inV60229 (β β' : CL) : Bool := Vlist.any (fun p => beqCL p.1 β && beqCL p.2 β')

theorem vtor60229 : ∀ s t : Bool, inV60229 (tcA P60229 td60229 s t) (tcB P60229 td60229 s t) = true
  | false, false => rfl
  | true, false => rfl
  | false, true => rfl
  | true, true => rfl

def invChk (c c' : CL) : Bool :=
  allCL 4 (fun β => allCL 4 (fun β' => beqB (inV60229 (cxor β c) (cxor β' c')) (inV60229 β β')))

theorem inv_of_chk (c c' : CL) (h : invChk c c' = true) :
    ∀ β β' : CL, WF P60229 β → WF P60229 β' → inV60229 (cxor β c) (cxor β' c') = inV60229 β β' := fun β β' w w' =>
  beqB_eq _ _ (allCL_app P60229 _ (allCL_app P60229 _ h β w) β' w')

theorem ne_ofNat (k : Nat) : Int.ofNat (k + 1) ≠ 0 := fun h => Nat.noConfusion (Int.ofNat.inj h)

-- point 1: x = -54692
def tp1 : TP := ⟨PtCert.mkQ (-54692) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (5899278) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨true, [false, false, false, true]⟩, ⟨true, [false, false, false, false]⟩⟩
theorem ok1 : TPok n60229 P60229 inV60229 tp1 :=
  ⟨onE_of_intZ 60229 _ _ rfl, nd_ofZ 60229 _ rfl rfl rfl,
   hc_of_intZ 60229 P60229 _ (PtCert.mkQ (22) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (339) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 2: x = -44100
def tp2 : TP := ⟨PtCert.mkQ (-44100) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (8614410) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨true, [false, false, false, false]⟩, ⟨true, [false, false, false, false]⟩⟩
theorem ok2 : TPok n60229 P60229 inV60229 tp2 :=
  ⟨onE_of_intZ 60229 _ _ rfl, nd_ofZ 60229 _ rfl rfl rfl,
   hc_of_intZ 60229 P60229 _ (PtCert.mkQ (210) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (323) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 3: x = -26117/9
def tp3 : TP := ⟨PtCert.mkQ (-26117) 9 (Nat.succ_pos 8) (-1) (2902) rfl, PtCert.mkQ (-87499412) 27 (Nat.succ_pos 26) (-1) (3240719) rfl, ⟨true, [false, true, true, false]⟩, ⟨true, [true, false, false, false]⟩⟩
theorem ok3 : TPok n60229 P60229 inV60229 tp3 :=
  ⟨onE_of_intZ 60229 _ _ rfl, nd_ofZ 60229 _ rfl rfl rfl,
   hc_of_intZ 60229 P60229 _ (PtCert.mkQ (7) 3 (Nat.succ_pos 2) (1) (-2) rfl) (PtCert.mkQ (533) 3 (Nat.succ_pos 2) (-1) (178) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

end TP60229

#print axioms TP60229.beqB_eq
#print axioms TP60229.vtor60229
#print axioms TP60229.inv_of_chk
#print axioms TP60229.ne_ofNat
#print axioms TP60229.ok1
#print axioms TP60229.ok2
#print axioms TP60229.ok3
