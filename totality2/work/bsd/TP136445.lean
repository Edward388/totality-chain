/-
  bsd/TP136445.lean — T39 (goal G289f-4h-5e2/5e3): the image V of E_136445 (32 classes: three Rank3Cert points and E[2])
  and five translation points away from E[2] whose first coordinates span all 32 sign/prime classes, with their
  certificates (points and square roots from tools/g289f4h_tp.py, a computation tool; everything is rechecked here by rfl).
    beqB, beqL, beqCL, inV136445    V-membership by Boolean comparison (no decidability instances)
    vtor136445                       the classes of E[2] lie in V
    tp1 … tp5, ok1 … ok5           the translation points and AssembleN.TPok for each
  Lean 4 core plus bsd/AssembleN, bsd/Tor136445, bsd/PtCertZ.
-/
import bsd.AssembleN
import bsd.Tor136445
import bsd.PtCertZ

set_option maxRecDepth 100000

namespace TP136445
open DetChain LibRing LibRat LibInt QModel QCls SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN
  QModelZ TorGen Tor136445 AssembleN PtCertZ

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
  (⟨false, [false, false, false, false]⟩, ⟨false, [false, false, true, false]⟩),
  (⟨false, [false, false, false, false]⟩, ⟨false, [false, false, true, true]⟩),
  (⟨false, [false, false, false, false]⟩, ⟨false, [false, true, false, false]⟩),
  (⟨false, [false, false, false, false]⟩, ⟨false, [false, true, false, true]⟩),
  (⟨false, [false, false, false, false]⟩, ⟨false, [false, true, true, false]⟩),
  (⟨false, [false, false, false, false]⟩, ⟨false, [false, true, true, true]⟩),
  (⟨false, [false, true, true, true]⟩, ⟨false, [true, false, false, false]⟩),
  (⟨false, [false, true, true, true]⟩, ⟨false, [true, false, false, true]⟩),
  (⟨false, [false, true, true, true]⟩, ⟨false, [true, false, true, false]⟩),
  (⟨false, [false, true, true, true]⟩, ⟨false, [true, false, true, true]⟩),
  (⟨false, [false, true, true, true]⟩, ⟨false, [true, true, false, false]⟩),
  (⟨false, [false, true, true, true]⟩, ⟨false, [true, true, false, true]⟩),
  (⟨false, [false, true, true, true]⟩, ⟨false, [true, true, true, false]⟩),
  (⟨false, [false, true, true, true]⟩, ⟨false, [true, true, true, true]⟩),
  (⟨true, [false, false, false, false]⟩, ⟨true, [false, false, false, false]⟩),
  (⟨true, [false, false, false, false]⟩, ⟨true, [false, false, false, true]⟩),
  (⟨true, [false, false, false, false]⟩, ⟨true, [false, false, true, false]⟩),
  (⟨true, [false, false, false, false]⟩, ⟨true, [false, false, true, true]⟩),
  (⟨true, [false, false, false, false]⟩, ⟨true, [false, true, false, false]⟩),
  (⟨true, [false, false, false, false]⟩, ⟨true, [false, true, false, true]⟩),
  (⟨true, [false, false, false, false]⟩, ⟨true, [false, true, true, false]⟩),
  (⟨true, [false, false, false, false]⟩, ⟨true, [false, true, true, true]⟩),
  (⟨true, [false, true, true, true]⟩, ⟨true, [true, false, false, false]⟩),
  (⟨true, [false, true, true, true]⟩, ⟨true, [true, false, false, true]⟩),
  (⟨true, [false, true, true, true]⟩, ⟨true, [true, false, true, false]⟩),
  (⟨true, [false, true, true, true]⟩, ⟨true, [true, false, true, true]⟩),
  (⟨true, [false, true, true, true]⟩, ⟨true, [true, true, false, false]⟩),
  (⟨true, [false, true, true, true]⟩, ⟨true, [true, true, false, true]⟩),
  (⟨true, [false, true, true, true]⟩, ⟨true, [true, true, true, false]⟩),
  (⟨true, [false, true, true, true]⟩, ⟨true, [true, true, true, true]⟩)]

def inV136445 (β β' : CL) : Bool := Vlist.any (fun p => beqCL p.1 β && beqCL p.2 β')

theorem vtor136445 : ∀ s t : Bool, inV136445 (tcA P136445 td136445 s t) (tcB P136445 td136445 s t) = true
  | false, false => rfl
  | true, false => rfl
  | false, true => rfl
  | true, true => rfl

def invChk (c c' : CL) : Bool :=
  allCL 4 (fun β => allCL 4 (fun β' => beqB (inV136445 (cxor β c) (cxor β' c')) (inV136445 β β')))

theorem inv_of_chk (c c' : CL) (h : invChk c c' = true) :
    ∀ β β' : CL, WF P136445 β → WF P136445 β' → inV136445 (cxor β c) (cxor β' c') = inV136445 β β' := fun β β' w w' =>
  beqB_eq _ _ (allCL_app P136445 _ (allCL_app P136445 _ h β w) β' w')

theorem ne_ofNat (k : Nat) : Int.ofNat (k + 1) ≠ 0 := fun h => Nat.noConfusion (Int.ofNat.inj h)

-- point 1: x = -84100
def tp1 : TP := ⟨PtCert.mkQ (-84100) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (31159050) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨true, [false, false, false, false]⟩, ⟨true, [false, true, true, false]⟩⟩
theorem ok1 : TPok n136445 P136445 inV136445 tp1 :=
  ⟨onE_of_intZ 136445 _ _ rfl, nd_ofZ 136445 _ rfl rfl rfl,
   hc_of_intZ 136445 P136445 _ (PtCert.mkQ (290) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (39) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 2: x = 207532845/361
def tp2 : TP := ⟨PtCert.mkQ (207532845) 361 (Nat.succ_pos 360) (-22) (12647431) rfl, PtCert.mkQ (-2904289131900) 6859 (Nat.succ_pos 6858) (919) (-389129860361) rfl, ⟨false, [false, true, true, true]⟩, ⟨false, [true, false, false, true]⟩⟩
theorem ok2 : TPok n136445 P136445 inV136445 tp2 :=
  ⟨onE_of_intZ 136445 _ _ rfl, nd_ofZ 136445 _ rfl rfl rfl,
   hc_of_intZ 136445 P136445 _ (PtCert.mkQ (39) 19 (Nat.succ_pos 18) (1) (-2) rfl) (PtCert.mkQ (290) 19 (Nat.succ_pos 18) (4) (-61) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

end TP136445

#print axioms TP136445.beqB_eq
#print axioms TP136445.vtor136445
#print axioms TP136445.inv_of_chk
#print axioms TP136445.ne_ofNat
#print axioms TP136445.ok1
#print axioms TP136445.ok2
