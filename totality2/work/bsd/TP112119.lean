/-
  bsd/TP112119.lean — T39 (goal G289f-4h-5e2/5e3): the image V of E_112119 (32 classes: three Rank3Cert points and E[2])
  and five translation points away from E[2] whose first coordinates span all 32 sign/prime classes, with their
  certificates (points and square roots from tools/g289f4h_tp.py, a computation tool; everything is rechecked here by rfl).
    beqB, beqL, beqCL, inV112119    V-membership by Boolean comparison (no decidability instances)
    vtor112119                       the classes of E[2] lie in V
    tp1 … tp5, ok1 … ok5           the translation points and AssembleN.TPok for each
  Lean 4 core plus bsd/AssembleN, bsd/Tor112119, bsd/PtCertZ.
-/
import bsd.AssembleN
import bsd.Tor112119
import bsd.PtCertZ

set_option maxRecDepth 100000

namespace TP112119
open DetChain LibRing LibRat LibInt QModel QCls SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN
  QModelZ TorGen Tor112119 AssembleN PtCertZ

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
  (⟨false, [false, false, false, false, true]⟩, ⟨false, [false, true, false, true, false]⟩),
  (⟨false, [false, false, false, false, true]⟩, ⟨false, [true, true, false, true, true]⟩),
  (⟨false, [false, false, true, false, false]⟩, ⟨false, [false, false, false, false, false]⟩),
  (⟨false, [false, false, true, false, false]⟩, ⟨false, [true, false, false, false, true]⟩),
  (⟨false, [false, false, true, false, true]⟩, ⟨false, [false, true, false, true, false]⟩),
  (⟨false, [false, false, true, false, true]⟩, ⟨false, [true, true, false, true, true]⟩),
  (⟨false, [false, true, false, true, false]⟩, ⟨false, [false, true, false, true, true]⟩),
  (⟨false, [false, true, false, true, false]⟩, ⟨false, [true, true, false, true, false]⟩),
  (⟨false, [false, true, false, true, true]⟩, ⟨false, [false, false, false, false, true]⟩),
  (⟨false, [false, true, false, true, true]⟩, ⟨false, [true, false, false, false, false]⟩),
  (⟨false, [false, true, true, true, false]⟩, ⟨false, [false, true, false, true, true]⟩),
  (⟨false, [false, true, true, true, false]⟩, ⟨false, [true, true, false, true, false]⟩),
  (⟨false, [false, true, true, true, true]⟩, ⟨false, [false, false, false, false, true]⟩),
  (⟨false, [false, true, true, true, true]⟩, ⟨false, [true, false, false, false, false]⟩),
  (⟨true, [false, false, false, false, false]⟩, ⟨true, [false, true, true, true, true]⟩),
  (⟨true, [false, false, false, false, false]⟩, ⟨true, [true, true, true, true, false]⟩),
  (⟨true, [false, false, false, false, true]⟩, ⟨true, [false, false, true, false, true]⟩),
  (⟨true, [false, false, false, false, true]⟩, ⟨true, [true, false, true, false, false]⟩),
  (⟨true, [false, false, true, false, false]⟩, ⟨true, [false, true, true, true, true]⟩),
  (⟨true, [false, false, true, false, false]⟩, ⟨true, [true, true, true, true, false]⟩),
  (⟨true, [false, false, true, false, true]⟩, ⟨true, [false, false, true, false, true]⟩),
  (⟨true, [false, false, true, false, true]⟩, ⟨true, [true, false, true, false, false]⟩),
  (⟨true, [false, true, false, true, false]⟩, ⟨true, [false, false, true, false, false]⟩),
  (⟨true, [false, true, false, true, false]⟩, ⟨true, [true, false, true, false, true]⟩),
  (⟨true, [false, true, false, true, true]⟩, ⟨true, [false, true, true, true, false]⟩),
  (⟨true, [false, true, false, true, true]⟩, ⟨true, [true, true, true, true, true]⟩),
  (⟨true, [false, true, true, true, false]⟩, ⟨true, [false, false, true, false, false]⟩),
  (⟨true, [false, true, true, true, false]⟩, ⟨true, [true, false, true, false, true]⟩),
  (⟨true, [false, true, true, true, true]⟩, ⟨true, [false, true, true, true, false]⟩),
  (⟨true, [false, true, true, true, true]⟩, ⟨true, [true, true, true, true, true]⟩)]

def inV112119 (β β' : CL) : Bool := Vlist.any (fun p => beqCL p.1 β && beqCL p.2 β')

theorem vtor112119 : ∀ s t : Bool, inV112119 (tcA P112119 td112119 s t) (tcB P112119 td112119 s t) = true
  | false, false => rfl
  | true, false => rfl
  | false, true => rfl
  | true, true => rfl

def invChk (c c' : CL) : Bool :=
  allCL 5 (fun β => allCL 5 (fun β' => beqB (inV112119 (cxor β c) (cxor β' c')) (inV112119 β β')))

theorem inv_of_chk (c c' : CL) (h : invChk c c' = true) :
    ∀ β β' : CL, WF P112119 β → WF P112119 β' → inV112119 (cxor β c) (cxor β' c') = inV112119 β β' := fun β β' w w' =>
  beqB_eq _ _ (allCL_app P112119 _ (allCL_app P112119 _ h β w) β' w')

theorem ne_ofNat (k : Nat) : Int.ofNat (k + 1) ≠ 0 := fun h => Nat.noConfusion (Int.ofNat.inj h)

-- point 1: x = -22743
def tp1 : TP := ⟨PtCert.mkQ (-22743) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (16556904) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨true, [false, false, true, false, false]⟩, ⟨true, [true, true, true, true, false]⟩⟩
theorem ok1 : TPok n112119 P112119 inV112119 tp1 :=
  ⟨onE_of_intZ 112119 _ _ rfl, nd_ofZ 112119 _ rfl rfl rfl,
   hc_of_intZ 112119 P112119 _ (PtCert.mkQ (57) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (13) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 2: x = 303753
def tp2 : TP := ⟨PtCert.mkQ (303753) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (155588112) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨false, [false, true, false, true, false]⟩, ⟨false, [true, true, false, true, false]⟩⟩
theorem ok2 : TPok n112119 P112119 inV112119 tp2 :=
  ⟨onE_of_intZ 112119 _ _ rfl, nd_ofZ 112119 _ rfl rfl rfl,
   hc_of_intZ 112119 P112119 _ (PtCert.mkQ (73) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (41) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 3: x = 552727
def tp3 : TP := ⟨PtCert.mkQ (552727) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (402385256) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨false, [false, false, true, false, false]⟩, ⟨false, [true, false, false, false, true]⟩⟩
theorem ok3 : TPok n112119 P112119 inV112119 tp3 :=
  ⟨onE_of_intZ 112119 _ _ rfl, nd_ofZ 112119 _ rfl rfl rfl,
   hc_of_intZ 112119 P112119 _ (PtCert.mkQ (281) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (28) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 4: x = 2706873/16
def tp4 : TP := ⟨PtCert.mkQ (2706873) 16 (Nat.succ_pos 15) (-7) (1184257) rfl, PtCert.mkQ (-3335075757) 64 (Nat.succ_pos 63) (-27) (1406985085) rfl, ⟨false, [false, true, false, true, true]⟩, ⟨false, [false, false, false, false, true]⟩⟩
theorem ok4 : TPok n112119 P112119 inV112119 tp4 :=
  ⟨onE_of_intZ 112119 _ _ rfl, nd_ofZ 112119 _ rfl rfl rfl,
   hc_of_intZ 112119 P112119 _ (PtCert.mkQ (13) 4 (Nat.succ_pos 3) (1) (-3) rfl) (PtCert.mkQ (57) 4 (Nat.succ_pos 3) (1) (-14) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

end TP112119

#print axioms TP112119.beqB_eq
#print axioms TP112119.vtor112119
#print axioms TP112119.inv_of_chk
#print axioms TP112119.ne_ofNat
#print axioms TP112119.ok1
#print axioms TP112119.ok2
#print axioms TP112119.ok3
#print axioms TP112119.ok4
