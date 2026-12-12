/-
  bsd/TP170430.lean — T39 (goal G289f-4h-5e2/5e3): the image V of E_170430 (32 classes: three Rank3Cert points and E[2])
  and five translation points away from E[2] whose first coordinates span all 32 sign/prime classes, with their
  certificates (points and square roots from tools/g289f4h_tp.py, a computation tool; everything is rechecked here by rfl).
    beqB, beqL, beqCL, inV170430    V-membership by Boolean comparison (no decidability instances)
    vtor170430                       the classes of E[2] lie in V
    tp1 … tp5, ok1 … ok5           the translation points and AssembleN.TPok for each
  Lean 4 core plus bsd/AssembleN, bsd/Tor170430, bsd/PtCertZ.
-/
import bsd.AssembleN
import bsd.Tor170430
import bsd.PtCertZ

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace TP170430
open DetChain LibRing LibRat LibInt QModel QCls SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN
  QModelZ TorGen Tor170430 AssembleN PtCertZ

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
  (⟨false, [false, false, false, false, false, false]⟩, ⟨false, [false, false, false, false, false, false]⟩),
  (⟨false, [false, false, false, true, true, true]⟩, ⟨false, [false, true, true, false, false, true]⟩),
  (⟨false, [false, false, true, false, true, false]⟩, ⟨false, [true, true, true, true, true, false]⟩),
  (⟨false, [false, false, true, true, false, true]⟩, ⟨false, [true, false, false, true, true, true]⟩),
  (⟨false, [false, true, false, false, false, true]⟩, ⟨false, [false, false, true, false, true, false]⟩),
  (⟨false, [false, true, false, true, true, false]⟩, ⟨false, [false, true, false, false, true, true]⟩),
  (⟨false, [false, true, true, false, true, true]⟩, ⟨false, [true, true, false, true, false, false]⟩),
  (⟨false, [false, true, true, true, false, false]⟩, ⟨false, [true, false, true, true, false, true]⟩),
  (⟨false, [true, false, false, false, true, true]⟩, ⟨false, [false, false, true, true, false, true]⟩),
  (⟨false, [true, false, false, true, false, false]⟩, ⟨false, [false, true, false, true, false, false]⟩),
  (⟨false, [true, false, true, false, false, true]⟩, ⟨false, [true, true, false, false, true, true]⟩),
  (⟨false, [true, false, true, true, true, false]⟩, ⟨false, [true, false, true, false, true, false]⟩),
  (⟨false, [true, true, false, false, true, false]⟩, ⟨false, [false, false, false, true, true, true]⟩),
  (⟨false, [true, true, false, true, false, true]⟩, ⟨false, [false, true, true, true, true, false]⟩),
  (⟨false, [true, true, true, false, false, false]⟩, ⟨false, [true, true, true, false, false, true]⟩),
  (⟨false, [true, true, true, true, true, true]⟩, ⟨false, [true, false, false, false, false, false]⟩),
  (⟨true, [false, false, false, false, false, false]⟩, ⟨true, [true, true, true, true, true, true]⟩),
  (⟨true, [false, false, false, true, true, true]⟩, ⟨true, [true, false, false, true, true, false]⟩),
  (⟨true, [false, false, true, false, true, false]⟩, ⟨true, [false, false, false, false, false, true]⟩),
  (⟨true, [false, false, true, true, false, true]⟩, ⟨true, [false, true, true, false, false, false]⟩),
  (⟨true, [false, true, false, false, false, true]⟩, ⟨true, [true, true, false, true, false, true]⟩),
  (⟨true, [false, true, false, true, true, false]⟩, ⟨true, [true, false, true, true, false, false]⟩),
  (⟨true, [false, true, true, false, true, true]⟩, ⟨true, [false, false, true, false, true, true]⟩),
  (⟨true, [false, true, true, true, false, false]⟩, ⟨true, [false, true, false, false, true, false]⟩),
  (⟨true, [true, false, false, false, true, true]⟩, ⟨true, [true, true, false, false, true, false]⟩),
  (⟨true, [true, false, false, true, false, false]⟩, ⟨true, [true, false, true, false, true, true]⟩),
  (⟨true, [true, false, true, false, false, true]⟩, ⟨true, [false, false, true, true, false, false]⟩),
  (⟨true, [true, false, true, true, true, false]⟩, ⟨true, [false, true, false, true, false, true]⟩),
  (⟨true, [true, true, false, false, true, false]⟩, ⟨true, [true, true, true, false, false, false]⟩),
  (⟨true, [true, true, false, true, false, true]⟩, ⟨true, [true, false, false, false, false, true]⟩),
  (⟨true, [true, true, true, false, false, false]⟩, ⟨true, [false, false, false, true, true, false]⟩),
  (⟨true, [true, true, true, true, true, true]⟩, ⟨true, [false, true, true, true, true, true]⟩)]

def inV170430 (β β' : CL) : Bool := Vlist.any (fun p => beqCL p.1 β && beqCL p.2 β')

theorem vtor170430 : ∀ s t : Bool, inV170430 (tcA P170430 td170430 s t) (tcB P170430 td170430 s t) = true
  | false, false => rfl
  | true, false => rfl
  | false, true => rfl
  | true, true => rfl

def invChk (c c' : CL) : Bool :=
  allCL 6 (fun β => allCL 6 (fun β' => beqB (inV170430 (cxor β c) (cxor β' c')) (inV170430 β β')))

theorem inv_of_chk (c c' : CL) (h : invChk c c' = true) :
    ∀ β β' : CL, WF P170430 β → WF P170430 β' → inV170430 (cxor β c) (cxor β' c') = inV170430 β β' := fun β β' w w' =>
  beqB_eq _ _ (allCL_app P170430 _ (allCL_app P170430 _ h β w) β' w')

theorem ne_ofNat (k : Nat) : Int.ofNat (k + 1) ≠ 0 := fun h => Nat.noConfusion (Int.ofNat.inj h)

-- point 1: x = -2850
def tp1 : TP := ⟨PtCert.mkQ (-2850) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (9097200) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨true, [true, true, false, false, true, false]⟩, ⟨true, [true, true, true, false, false, false]⟩⟩
theorem ok1 : TPok n170430 P170430 inV170430 tp1 :=
  ⟨onE_of_intZ 170430 _ _ rfl, nd_ofZ 170430 _ rfl rfl rfl,
   hc_of_intZ 170430 P170430 _ (PtCert.mkQ (5) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (76) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 2: x = -46644
def tp2 : TP := ⟨PtCert.mkQ (-46644) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (35402796) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨true, [false, true, false, false, false, true]⟩, ⟨true, [true, true, false, true, false, true]⟩⟩
theorem ok2 : TPok n170430 P170430 inV170430 tp2 :=
  ⟨onE_of_intZ 170430 _ _ rfl, nd_ofZ 170430 _ rfl rfl rfl,
   hc_of_intZ 170430 P170430 _ (PtCert.mkQ (26) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (11) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 3: x = -70794
def tp3 : TP := ⟨PtCert.mkQ (-70794) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (41249304) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨true, [true, false, false, false, true, true]⟩, ⟨true, [true, true, false, false, true, false]⟩⟩
theorem ok3 : TPok n170430 P170430 inV170430 tp3 :=
  ⟨onE_of_intZ 170430 _ _ rfl, nd_ofZ 170430 _ rfl rfl rfl,
   hc_of_intZ 170430 P170430 _ (PtCert.mkQ (9) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (46) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 4: x = 320346
def tp4 : TP := ⟨PtCert.mkQ (320346) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (153523656) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨false, [true, false, false, true, false, false]⟩, ⟨false, [false, true, false, true, false, false]⟩⟩
theorem ok4 : TPok n170430 P170430 inV170430 tp4 :=
  ⟨onE_of_intZ 170430 _ _ rfl, nd_ofZ 170430 _ rfl rfl rfl,
   hc_of_intZ 170430 P170430 _ (PtCert.mkQ (111) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (62) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 5: x = -70395
def tp5 : TP := ⟨PtCert.mkQ (-70395) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (-41181075) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨true, [false, true, true, true, false, false]⟩, ⟨true, [false, true, false, false, true, false]⟩⟩
theorem ok5 : TPok n170430 P170430 inV170430 tp5 :=
  ⟨onE_of_intZ 170430 _ _ rfl, nd_ofZ 170430 _ rfl rfl rfl,
   hc_of_intZ 170430 P170430 _ (PtCert.mkQ (19) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (65) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

end TP170430

#print axioms TP170430.beqB_eq
#print axioms TP170430.vtor170430
#print axioms TP170430.inv_of_chk
#print axioms TP170430.ne_ofNat
#print axioms TP170430.ok1
#print axioms TP170430.ok2
#print axioms TP170430.ok3
#print axioms TP170430.ok4
#print axioms TP170430.ok5
