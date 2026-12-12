/-
  bsd/TP13317.lean — T39 (goal G289f-4h-5e2/5e3): the image V of E_13317 (32 classes: three Rank3Cert points and E[2])
  and five translation points away from E[2] whose first coordinates span all 32 sign/prime classes, with their
  certificates (points and square roots from tools/g289f4h_tp.py, a computation tool; everything is rechecked here by rfl).
    beqB, beqL, beqCL, inV13317    V-membership by Boolean comparison (no decidability instances)
    vtor13317                       the classes of E[2] lie in V
    tp1 … tp5, ok1 … ok5           the translation points and AssembleN.TPok for each
  Lean 4 core plus bsd/AssembleN, bsd/Tor13317, bsd/PtCertZ.
-/
import bsd.AssembleN
import bsd.Tor13317
import bsd.PtCertZ

set_option maxRecDepth 100000

namespace TP13317
open DetChain LibRing LibRat LibInt QModel QCls SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN
  QModelZ TorGen Tor13317 AssembleN PtCertZ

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
  (⟨false, [false, false, true, false]⟩, ⟨false, [false, true, false, false]⟩),
  (⟨false, [false, false, true, false]⟩, ⟨false, [false, true, false, true]⟩),
  (⟨false, [false, false, true, true]⟩, ⟨false, [false, true, false, false]⟩),
  (⟨false, [false, false, true, true]⟩, ⟨false, [false, true, false, true]⟩),
  (⟨false, [false, true, false, false]⟩, ⟨false, [true, true, false, false]⟩),
  (⟨false, [false, true, false, false]⟩, ⟨false, [true, true, false, true]⟩),
  (⟨false, [false, true, false, true]⟩, ⟨false, [true, true, false, false]⟩),
  (⟨false, [false, true, false, true]⟩, ⟨false, [true, true, false, true]⟩),
  (⟨false, [false, true, true, false]⟩, ⟨false, [true, false, false, false]⟩),
  (⟨false, [false, true, true, false]⟩, ⟨false, [true, false, false, true]⟩),
  (⟨false, [false, true, true, true]⟩, ⟨false, [true, false, false, false]⟩),
  (⟨false, [false, true, true, true]⟩, ⟨false, [true, false, false, true]⟩),
  (⟨true, [false, false, false, false]⟩, ⟨true, [false, true, true, false]⟩),
  (⟨true, [false, false, false, false]⟩, ⟨true, [false, true, true, true]⟩),
  (⟨true, [false, false, false, true]⟩, ⟨true, [false, true, true, false]⟩),
  (⟨true, [false, false, false, true]⟩, ⟨true, [false, true, true, true]⟩),
  (⟨true, [false, false, true, false]⟩, ⟨true, [false, false, true, false]⟩),
  (⟨true, [false, false, true, false]⟩, ⟨true, [false, false, true, true]⟩),
  (⟨true, [false, false, true, true]⟩, ⟨true, [false, false, true, false]⟩),
  (⟨true, [false, false, true, true]⟩, ⟨true, [false, false, true, true]⟩),
  (⟨true, [false, true, false, false]⟩, ⟨true, [true, false, true, false]⟩),
  (⟨true, [false, true, false, false]⟩, ⟨true, [true, false, true, true]⟩),
  (⟨true, [false, true, false, true]⟩, ⟨true, [true, false, true, false]⟩),
  (⟨true, [false, true, false, true]⟩, ⟨true, [true, false, true, true]⟩),
  (⟨true, [false, true, true, false]⟩, ⟨true, [true, true, true, false]⟩),
  (⟨true, [false, true, true, false]⟩, ⟨true, [true, true, true, true]⟩),
  (⟨true, [false, true, true, true]⟩, ⟨true, [true, true, true, false]⟩),
  (⟨true, [false, true, true, true]⟩, ⟨true, [true, true, true, true]⟩)]

def inV13317 (β β' : CL) : Bool := Vlist.any (fun p => beqCL p.1 β && beqCL p.2 β')

theorem vtor13317 : ∀ s t : Bool, inV13317 (tcA P13317 td13317 s t) (tcB P13317 td13317 s t) = true
  | false, false => rfl
  | true, false => rfl
  | false, true => rfl
  | true, true => rfl

def invChk (c c' : CL) : Bool :=
  allCL 4 (fun β => allCL 4 (fun β' => beqB (inV13317 (cxor β c) (cxor β' c')) (inV13317 β β')))

theorem inv_of_chk (c c' : CL) (h : invChk c c' = true) :
    ∀ β β' : CL, WF P13317 β → WF P13317 β' → inV13317 (cxor β c) (cxor β' c') = inV13317 β β' := fun β β' w w' =>
  beqB_eq _ _ (allCL_app P13317 _ (allCL_app P13317 _ h β w) β' w')

theorem ne_ofNat (k : Nat) : Int.ofNat (k + 1) ≠ 0 := fun h => Nat.noConfusion (Int.ofNat.inj h)

-- point 1: x = 52992
def tp1 : TP := ⟨PtCert.mkQ (52992) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (11807280) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨false, [false, false, true, false]⟩, ⟨false, [false, true, false, false]⟩⟩
theorem ok1 : TPok n13317 P13317 inV13317 tp1 :=
  ⟨onE_of_intZ 13317 _ _ rfl, nd_ofZ 13317 _ rfl rfl rfl,
   hc_of_intZ 13317 P13317 _ (PtCert.mkQ (48) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (115) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 2: x = -76176/25
def tp2 : TP := ⟨PtCert.mkQ (-76176) 25 (Nat.succ_pos 24) (1) (-3047) rfl, PtCert.mkQ (89449668) 125 (Nat.succ_pos 124) (32) (-22899115) rfl, ⟨true, [false, false, false, false]⟩, ⟨true, [false, true, true, false]⟩⟩
theorem ok2 : TPok n13317 P13317 inV13317 tp2 :=
  ⟨onE_of_intZ 13317 _ _ rfl, nd_ofZ 13317 _ rfl rfl rfl,
   hc_of_intZ 13317 P13317 _ (PtCert.mkQ (276) 5 (Nat.succ_pos 4) (1) (-55) rfl) (PtCert.mkQ (77) 5 (Nat.succ_pos 4) (-2) (31) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 3: x = -43125/49
def tp3 : TP := ⟨PtCert.mkQ (-43125) 49 (Nat.succ_pos 48) (10) (-8801) rfl, PtCert.mkQ (135212400) 343 (Nat.succ_pos 342) (113) (-44545193) rfl, ⟨true, [false, true, true, false]⟩, ⟨true, [true, true, true, false]⟩⟩
theorem ok3 : TPok n13317 P13317 inV13317 tp3 :=
  ⟨onE_of_intZ 13317 _ _ rfl, nd_ofZ 13317 _ rfl rfl rfl,
   hc_of_intZ 13317 P13317 _ (PtCert.mkQ (25) 7 (Nat.succ_pos 6) (2) (-7) rfl) (PtCert.mkQ (71) 7 (Nat.succ_pos 6) (1) (-10) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 4: x = 972913/64
def tp4 : TP := ⟨PtCert.mkQ (972913) 64 (Nat.succ_pos 63) (17) (-258430) rfl, PtCert.mkQ (-462818825) 512 (Nat.succ_pos 511) (57) (-51524752) rfl, ⟨false, [false, false, false, true]⟩, ⟨false, [false, false, false, true]⟩⟩
theorem ok4 : TPok n13317 P13317 inV13317 tp4 :=
  ⟨onE_of_intZ 13317 _ _ rfl, nd_ofZ 13317 _ rfl rfl rfl,
   hc_of_intZ 13317 P13317 _ (PtCert.mkQ (71) 8 (Nat.succ_pos 7) (-1) (9) rfl) (PtCert.mkQ (25) 8 (Nat.succ_pos 7) (1) (-3) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

end TP13317

#print axioms TP13317.beqB_eq
#print axioms TP13317.vtor13317
#print axioms TP13317.inv_of_chk
#print axioms TP13317.ne_ofNat
#print axioms TP13317.ok1
#print axioms TP13317.ok2
#print axioms TP13317.ok3
#print axioms TP13317.ok4
