/-
  bsd/TP26013.lean — T39 (goal G289f-4h-5e2/5e3): the image V of E_26013 (32 classes: three Rank3Cert points and E[2])
  and five translation points away from E[2] whose first coordinates span all 32 sign/prime classes, with their
  certificates (points and square roots from tools/g289f4h_tp.py, a computation tool; everything is rechecked here by rfl).
    beqB, beqL, beqCL, inV26013    V-membership by Boolean comparison (no decidability instances)
    vtor26013                       the classes of E[2] lie in V
    tp1 … tp5, ok1 … ok5           the translation points and AssembleN.TPok for each
  Lean 4 core plus bsd/AssembleN, bsd/Tor26013, bsd/PtCertZ.
-/
import bsd.AssembleN
import bsd.Tor26013
import bsd.PtCertZ

set_option maxRecDepth 100000

namespace TP26013
open DetChain LibRing LibRat LibInt QModel QCls SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN
  QModelZ TorGen Tor26013 AssembleN PtCertZ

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
  (⟨false, [false, false, false, false, false]⟩, ⟨false, [false, false, true, false, false]⟩),
  (⟨false, [false, false, false, true, false]⟩, ⟨false, [false, true, false, false, true]⟩),
  (⟨false, [false, false, false, true, false]⟩, ⟨false, [false, true, true, false, true]⟩),
  (⟨false, [false, false, true, false, false]⟩, ⟨false, [true, false, false, false, true]⟩),
  (⟨false, [false, false, true, false, false]⟩, ⟨false, [true, false, true, false, true]⟩),
  (⟨false, [false, false, true, true, false]⟩, ⟨false, [true, true, false, false, false]⟩),
  (⟨false, [false, false, true, true, false]⟩, ⟨false, [true, true, true, false, false]⟩),
  (⟨false, [false, true, false, false, true]⟩, ⟨false, [false, true, false, false, false]⟩),
  (⟨false, [false, true, false, false, true]⟩, ⟨false, [false, true, true, false, false]⟩),
  (⟨false, [false, true, false, true, true]⟩, ⟨false, [false, false, false, false, true]⟩),
  (⟨false, [false, true, false, true, true]⟩, ⟨false, [false, false, true, false, true]⟩),
  (⟨false, [false, true, true, false, true]⟩, ⟨false, [true, true, false, false, true]⟩),
  (⟨false, [false, true, true, false, true]⟩, ⟨false, [true, true, true, false, true]⟩),
  (⟨false, [false, true, true, true, true]⟩, ⟨false, [true, false, false, false, false]⟩),
  (⟨false, [false, true, true, true, true]⟩, ⟨false, [true, false, true, false, false]⟩),
  (⟨true, [false, false, false, false, false]⟩, ⟨true, [false, true, false, true, true]⟩),
  (⟨true, [false, false, false, false, false]⟩, ⟨true, [false, true, true, true, true]⟩),
  (⟨true, [false, false, false, true, false]⟩, ⟨true, [false, false, false, true, false]⟩),
  (⟨true, [false, false, false, true, false]⟩, ⟨true, [false, false, true, true, false]⟩),
  (⟨true, [false, false, true, false, false]⟩, ⟨true, [true, true, false, true, false]⟩),
  (⟨true, [false, false, true, false, false]⟩, ⟨true, [true, true, true, true, false]⟩),
  (⟨true, [false, false, true, true, false]⟩, ⟨true, [true, false, false, true, true]⟩),
  (⟨true, [false, false, true, true, false]⟩, ⟨true, [true, false, true, true, true]⟩),
  (⟨true, [false, true, false, false, true]⟩, ⟨true, [false, false, false, true, true]⟩),
  (⟨true, [false, true, false, false, true]⟩, ⟨true, [false, false, true, true, true]⟩),
  (⟨true, [false, true, false, true, true]⟩, ⟨true, [false, true, false, true, false]⟩),
  (⟨true, [false, true, false, true, true]⟩, ⟨true, [false, true, true, true, false]⟩),
  (⟨true, [false, true, true, false, true]⟩, ⟨true, [true, false, false, true, false]⟩),
  (⟨true, [false, true, true, false, true]⟩, ⟨true, [true, false, true, true, false]⟩),
  (⟨true, [false, true, true, true, true]⟩, ⟨true, [true, true, false, true, true]⟩),
  (⟨true, [false, true, true, true, true]⟩, ⟨true, [true, true, true, true, true]⟩)]

def inV26013 (β β' : CL) : Bool := Vlist.any (fun p => beqCL p.1 β && beqCL p.2 β')

theorem vtor26013 : ∀ s t : Bool, inV26013 (tcA P26013 td26013 s t) (tcB P26013 td26013 s t) = true
  | false, false => rfl
  | true, false => rfl
  | false, true => rfl
  | true, true => rfl

def invChk (c c' : CL) : Bool :=
  allCL 5 (fun β => allCL 5 (fun β' => beqB (inV26013 (cxor β c) (cxor β' c')) (inV26013 β β')))

theorem inv_of_chk (c c' : CL) (h : invChk c c' = true) :
    ∀ β β' : CL, WF P26013 β → WF P26013 β' → inV26013 (cxor β c) (cxor β' c') = inV26013 β β' := fun β β' w w' =>
  beqB_eq _ _ (allCL_app P26013 _ (allCL_app P26013 _ h β w) β' w')

theorem ne_ofNat (k : Nat) : Int.ofNat (k + 1) ≠ 0 := fun h => Nat.noConfusion (Int.ofNat.inj h)

-- point 1: x = 67275
def tp1 : TP := ⟨PtCert.mkQ (67275) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (16092180) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨false, [false, false, true, true, false]⟩, ⟨false, [true, true, true, false, false]⟩⟩
theorem ok1 : TPok n26013 P26013 inV26013 tp1 :=
  ⟨onE_of_intZ 26013 _ _ rfl, nd_ofZ 26013 _ rfl rfl rfl,
   hc_of_intZ 26013 P26013 _ (PtCert.mkQ (15) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (23) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 2: x = 89088
def tp2 : TP := ⟨PtCert.mkQ (89088) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (-25431840) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨false, [false, true, false, false, true]⟩, ⟨false, [false, true, false, false, false]⟩⟩
theorem ok2 : TPok n26013 P26013 inV26013 tp2 :=
  ⟨onE_of_intZ 26013 _ _ rfl, nd_ofZ 26013 _ rfl rfl rfl,
   hc_of_intZ 26013 P26013 _ (PtCert.mkQ (32) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (145) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 3: x = -46023/4
def tp3 : TP := ⟨PtCert.mkQ (-46023) 4 (Nat.succ_pos 3) (-1) (11506) rfl, PtCert.mkQ (-20020005) 8 (Nat.succ_pos 7) (-3) (7507502) rfl, ⟨true, [false, true, false, false, true]⟩, ⟨true, [false, false, false, true, true]⟩⟩
theorem ok3 : TPok n26013 P26013 inV26013 tp3 :=
  ⟨onE_of_intZ 26013 _ _ rfl, nd_ofZ 26013 _ rfl rfl rfl,
   hc_of_intZ 26013 P26013 _ (PtCert.mkQ (23) 2 (Nat.succ_pos 1) (1) (-11) rfl) (PtCert.mkQ (15) 2 (Nat.succ_pos 1) (1) (-7) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 4: x = -136367/16
def tp4 : TP := ⟨PtCert.mkQ (-136367) 16 (Nat.succ_pos 15) (-1) (8523) rfl, PtCert.mkQ (145213145) 64 (Nat.succ_pos 63) (-23) (52185974) rfl, ⟨true, [false, false, false, true, false]⟩, ⟨true, [false, false, false, true, false]⟩⟩
theorem ok4 : TPok n26013 P26013 inV26013 tp4 :=
  ⟨onE_of_intZ 26013 _ _ rfl, nd_ofZ 26013 _ rfl rfl rfl,
   hc_of_intZ 26013 P26013 _ (PtCert.mkQ (77) 4 (Nat.succ_pos 3) (1) (-19) rfl) (PtCert.mkQ (155) 4 (Nat.succ_pos 3) (-1) (39) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

end TP26013

#print axioms TP26013.beqB_eq
#print axioms TP26013.vtor26013
#print axioms TP26013.inv_of_chk
#print axioms TP26013.ne_ofNat
#print axioms TP26013.ok1
#print axioms TP26013.ok2
#print axioms TP26013.ok3
#print axioms TP26013.ok4
