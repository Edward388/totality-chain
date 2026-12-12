/-
  bsd/TP186295.lean — T39 (goal G289f-4h-5e2/5e3): the image V of E_186295 (32 classes: three Rank3Cert points and E[2])
  and five translation points away from E[2] whose first coordinates span all 32 sign/prime classes, with their
  certificates (points and square roots from tools/g289f4h_tp.py, a computation tool; everything is rechecked here by rfl).
    beqB, beqL, beqCL, inV186295    V-membership by Boolean comparison (no decidability instances)
    vtor186295                       the classes of E[2] lie in V
    tp1 … tp5, ok1 … ok5           the translation points and AssembleN.TPok for each
  Lean 4 core plus bsd/AssembleN, bsd/Tor186295, bsd/PtCertZ.
-/
import bsd.AssembleN
import bsd.Tor186295
import bsd.PtCertZ

set_option maxRecDepth 100000

namespace TP186295
open DetChain LibRing LibRat LibInt QModel QCls SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN
  QModelZ TorGen Tor186295 AssembleN PtCertZ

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
  (⟨false, [false, false, false, false, false]⟩, ⟨false, [false, false, false, true, true]⟩),
  (⟨false, [false, false, false, false, false]⟩, ⟨false, [true, true, false, false, true]⟩),
  (⟨false, [false, false, false, false, false]⟩, ⟨false, [true, true, false, true, false]⟩),
  (⟨false, [false, false, false, true, true]⟩, ⟨false, [false, true, false, false, false]⟩),
  (⟨false, [false, false, false, true, true]⟩, ⟨false, [false, true, false, true, true]⟩),
  (⟨false, [false, false, false, true, true]⟩, ⟨false, [true, false, false, false, true]⟩),
  (⟨false, [false, false, false, true, true]⟩, ⟨false, [true, false, false, true, false]⟩),
  (⟨false, [false, true, true, false, false]⟩, ⟨false, [false, false, false, false, true]⟩),
  (⟨false, [false, true, true, false, false]⟩, ⟨false, [false, false, false, true, false]⟩),
  (⟨false, [false, true, true, false, false]⟩, ⟨false, [true, true, false, false, false]⟩),
  (⟨false, [false, true, true, false, false]⟩, ⟨false, [true, true, false, true, true]⟩),
  (⟨false, [false, true, true, true, true]⟩, ⟨false, [false, true, false, false, true]⟩),
  (⟨false, [false, true, true, true, true]⟩, ⟨false, [false, true, false, true, false]⟩),
  (⟨false, [false, true, true, true, true]⟩, ⟨false, [true, false, false, false, false]⟩),
  (⟨false, [false, true, true, true, true]⟩, ⟨false, [true, false, false, true, true]⟩),
  (⟨true, [false, false, false, false, false]⟩, ⟨true, [false, true, true, false, false]⟩),
  (⟨true, [false, false, false, false, false]⟩, ⟨true, [false, true, true, true, true]⟩),
  (⟨true, [false, false, false, false, false]⟩, ⟨true, [true, false, true, false, true]⟩),
  (⟨true, [false, false, false, false, false]⟩, ⟨true, [true, false, true, true, false]⟩),
  (⟨true, [false, false, false, true, true]⟩, ⟨true, [false, false, true, false, false]⟩),
  (⟨true, [false, false, false, true, true]⟩, ⟨true, [false, false, true, true, true]⟩),
  (⟨true, [false, false, false, true, true]⟩, ⟨true, [true, true, true, false, true]⟩),
  (⟨true, [false, false, false, true, true]⟩, ⟨true, [true, true, true, true, false]⟩),
  (⟨true, [false, true, true, false, false]⟩, ⟨true, [false, true, true, false, true]⟩),
  (⟨true, [false, true, true, false, false]⟩, ⟨true, [false, true, true, true, false]⟩),
  (⟨true, [false, true, true, false, false]⟩, ⟨true, [true, false, true, false, false]⟩),
  (⟨true, [false, true, true, false, false]⟩, ⟨true, [true, false, true, true, true]⟩),
  (⟨true, [false, true, true, true, true]⟩, ⟨true, [false, false, true, false, true]⟩),
  (⟨true, [false, true, true, true, true]⟩, ⟨true, [false, false, true, true, false]⟩),
  (⟨true, [false, true, true, true, true]⟩, ⟨true, [true, true, true, false, false]⟩),
  (⟨true, [false, true, true, true, true]⟩, ⟨true, [true, true, true, true, true]⟩)]

def inV186295 (β β' : CL) : Bool := Vlist.any (fun p => beqCL p.1 β && beqCL p.2 β')

theorem vtor186295 : ∀ s t : Bool, inV186295 (tcA P186295 td186295 s t) (tcB P186295 td186295 s t) = true
  | false, false => rfl
  | true, false => rfl
  | false, true => rfl
  | true, true => rfl

def invChk (c c' : CL) : Bool :=
  allCL 5 (fun β => allCL 5 (fun β' => beqB (inV186295 (cxor β c) (cxor β' c')) (inV186295 β β')))

theorem inv_of_chk (c c' : CL) (h : invChk c c' = true) :
    ∀ β β' : CL, WF P186295 β → WF P186295 β' → inV186295 (cxor β c) (cxor β' c') = inV186295 β β' := fun β β' w w' =>
  beqB_eq _ _ (allCL_app P186295 _ (allCL_app P186295 _ h β w) β' w')

theorem ne_ofNat (k : Nat) : Int.ofNat (k + 1) ≠ 0 := fun h => Nat.noConfusion (Int.ofNat.inj h)

-- point 1: x = -144400
def tp1 : TP := ⟨PtCert.mkQ (-144400) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (44727900) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨true, [false, false, false, false, false]⟩, ⟨true, [false, true, true, false, false]⟩⟩
theorem ok1 : TPok n186295 P186295 inV186295 tp1 :=
  ⟨onE_of_intZ 186295 _ _ rfl, nd_ofZ 186295 _ rfl rfl rfl,
   hc_of_intZ 186295 P186295 _ (PtCert.mkQ (380) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (59) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 2: x = 7296881
def tp2 : TP := ⟨PtCert.mkQ (7296881) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (19704449604) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨false, [false, false, false, true, true]⟩, ⟨false, [true, false, false, false, true]⟩⟩
theorem ok2 : TPok n186295 P186295 inV186295 tp2 :=
  ⟨onE_of_intZ 186295 _ _ rfl, nd_ofZ 186295 _ rfl rfl rfl,
   hc_of_intZ 186295 P186295 _ (PtCert.mkQ (61) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (259) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 3: x = 9606780/49
def tp3 : TP := ⟨PtCert.mkQ (9606780) 49 (Nat.succ_pos 48) (15) (-2940851) rfl, PtCert.mkQ (-9278548350) 343 (Nat.succ_pos 342) (-27) (730381357) rfl, ⟨false, [false, true, true, false, false]⟩, ⟨false, [false, false, false, false, true]⟩⟩
theorem ok3 : TPok n186295 P186295 inV186295 tp3 :=
  ⟨onE_of_intZ 186295 _ _ rfl, nd_ofZ 186295 _ rfl rfl rfl,
   hc_of_intZ 186295 P186295 _ (PtCert.mkQ (318) 7 (Nat.succ_pos 6) (-2) (91) rfl) (PtCert.mkQ (95) 7 (Nat.succ_pos 6) (2) (-27) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

end TP186295

#print axioms TP186295.beqB_eq
#print axioms TP186295.vtor186295
#print axioms TP186295.inv_of_chk
#print axioms TP186295.ne_ofNat
#print axioms TP186295.ok1
#print axioms TP186295.ok2
#print axioms TP186295.ok3
