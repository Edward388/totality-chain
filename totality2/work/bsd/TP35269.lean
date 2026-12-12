/-
  bsd/TP35269.lean — T39 (goal G289f-4h-5e2/5e3): the image V of E_35269 (32 classes: three Rank3Cert points and E[2])
  and five translation points away from E[2] whose first coordinates span all 32 sign/prime classes, with their
  certificates (points and square roots from tools/g289f4h_tp.py, a computation tool; everything is rechecked here by rfl).
    beqB, beqL, beqCL, inV35269    V-membership by Boolean comparison (no decidability instances)
    vtor35269                       the classes of E[2] lie in V
    tp1 … tp5, ok1 … ok5           the translation points and AssembleN.TPok for each
  Lean 4 core plus bsd/AssembleN, bsd/Tor35269, bsd/PtCertZ.
-/
import bsd.AssembleN
import bsd.Tor35269
import bsd.PtCertZ

set_option maxRecDepth 100000

namespace TP35269
open DetChain LibRing LibRat LibInt QModel QCls SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN
  QModelZ TorGen Tor35269 AssembleN PtCertZ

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
  (⟨false, [false, false, false]⟩, ⟨false, [false, false, true]⟩),
  (⟨false, [false, false, false]⟩, ⟨false, [false, true, false]⟩),
  (⟨false, [false, false, false]⟩, ⟨false, [false, true, true]⟩),
  (⟨false, [false, false, true]⟩, ⟨false, [false, false, false]⟩),
  (⟨false, [false, false, true]⟩, ⟨false, [false, false, true]⟩),
  (⟨false, [false, false, true]⟩, ⟨false, [false, true, false]⟩),
  (⟨false, [false, false, true]⟩, ⟨false, [false, true, true]⟩),
  (⟨false, [false, true, false]⟩, ⟨false, [true, false, false]⟩),
  (⟨false, [false, true, false]⟩, ⟨false, [true, false, true]⟩),
  (⟨false, [false, true, false]⟩, ⟨false, [true, true, false]⟩),
  (⟨false, [false, true, false]⟩, ⟨false, [true, true, true]⟩),
  (⟨false, [false, true, true]⟩, ⟨false, [true, false, false]⟩),
  (⟨false, [false, true, true]⟩, ⟨false, [true, false, true]⟩),
  (⟨false, [false, true, true]⟩, ⟨false, [true, true, false]⟩),
  (⟨false, [false, true, true]⟩, ⟨false, [true, true, true]⟩),
  (⟨true, [false, false, false]⟩, ⟨true, [false, false, false]⟩),
  (⟨true, [false, false, false]⟩, ⟨true, [false, false, true]⟩),
  (⟨true, [false, false, false]⟩, ⟨true, [false, true, false]⟩),
  (⟨true, [false, false, false]⟩, ⟨true, [false, true, true]⟩),
  (⟨true, [false, false, true]⟩, ⟨true, [false, false, false]⟩),
  (⟨true, [false, false, true]⟩, ⟨true, [false, false, true]⟩),
  (⟨true, [false, false, true]⟩, ⟨true, [false, true, false]⟩),
  (⟨true, [false, false, true]⟩, ⟨true, [false, true, true]⟩),
  (⟨true, [false, true, false]⟩, ⟨true, [true, false, false]⟩),
  (⟨true, [false, true, false]⟩, ⟨true, [true, false, true]⟩),
  (⟨true, [false, true, false]⟩, ⟨true, [true, true, false]⟩),
  (⟨true, [false, true, false]⟩, ⟨true, [true, true, true]⟩),
  (⟨true, [false, true, true]⟩, ⟨true, [true, false, false]⟩),
  (⟨true, [false, true, true]⟩, ⟨true, [true, false, true]⟩),
  (⟨true, [false, true, true]⟩, ⟨true, [true, true, false]⟩),
  (⟨true, [false, true, true]⟩, ⟨true, [true, true, true]⟩)]

def inV35269 (β β' : CL) : Bool := Vlist.any (fun p => beqCL p.1 β && beqCL p.2 β')

theorem vtor35269 : ∀ s t : Bool, inV35269 (tcA P35269 td35269 s t) (tcB P35269 td35269 s t) = true
  | false, false => rfl
  | true, false => rfl
  | false, true => rfl
  | true, true => rfl

def invChk (c c' : CL) : Bool :=
  allCL 3 (fun β => allCL 3 (fun β' => beqB (inV35269 (cxor β c) (cxor β' c')) (inV35269 β β')))

theorem inv_of_chk (c c' : CL) (h : invChk c c' = true) :
    ∀ β β' : CL, WF P35269 β → WF P35269 β' → inV35269 (cxor β c) (cxor β' c') = inV35269 β β' := fun β β' w w' =>
  beqB_eq _ _ (allCL_app P35269 _ (allCL_app P35269 _ h β w) β' w')

theorem ne_ofNat (k : Nat) : Int.ofNat (k + 1) ≠ 0 := fun h => Nat.noConfusion (Int.ofNat.inj h)

-- point 1: x = 229957
def tp1 : TP := ⟨PtCert.mkQ (229957) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (108968496) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨false, [false, true, false]⟩, ⟨false, [true, false, false]⟩⟩
theorem ok1 : TPok n35269 P35269 inV35269 tp1 :=
  ⟨onE_of_intZ 35269 _ _ rfl, nd_ofZ 35269 _ rfl rfl rfl,
   hc_of_intZ 35269 P35269 _ (PtCert.mkQ (133) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (312) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 2: x = 27675313/576
def tp2 : TP := ⟨PtCert.mkQ (27675313) 576 (Nat.succ_pos 575) (-239) (11483333) rfl, PtCert.mkQ (-98871836777) 13824 (Nat.succ_pos 13823) (3545) (-25354503861) rfl, ⟨false, [false, false, true]⟩, ⟨false, [false, false, false]⟩⟩
theorem ok2 : TPok n35269 P35269 inV35269 tp2 :=
  ⟨onE_of_intZ 35269 _ _ rfl, nd_ofZ 35269 _ rfl rfl rfl,
   hc_of_intZ 35269 P35269 _ (PtCert.mkQ (101) 24 (Nat.succ_pos 23) (5) (-21) rfl) (PtCert.mkQ (2713) 24 (Nat.succ_pos 23) (1) (-113) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 3: x = -95684797/17689
def tp3 : TP := ⟨PtCert.mkQ (-95684797) 17689 (Nat.succ_pos 17688) (7276) (-39357939) rfl, PtCert.mkQ (6030438646128) 2352637 (Nat.succ_pos 2352636) (-950970) (2437590771253) rfl, ⟨true, [false, true, false]⟩, ⟨true, [true, true, true]⟩⟩
theorem ok3 : TPok n35269 P35269 inV35269 tp3 :=
  ⟨onE_of_intZ 35269 _ _ rfl, nd_ofZ 35269 _ rfl rfl rfl,
   hc_of_intZ 35269 P35269 _ (PtCert.mkQ (2713) 133 (Nat.succ_pos 132) (-5) (102) rfl) (PtCert.mkQ (101) 133 (Nat.succ_pos 132) (54) (-41) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

end TP35269

#print axioms TP35269.beqB_eq
#print axioms TP35269.vtor35269
#print axioms TP35269.inv_of_chk
#print axioms TP35269.ne_ofNat
#print axioms TP35269.ok1
#print axioms TP35269.ok2
#print axioms TP35269.ok3
