/-
  bsd/TP67606.lean — T39 (goal G289f-4h-5e2/5e3): the image V of E_67606 (32 classes: three Rank3Cert points and E[2])
  and five translation points away from E[2] whose first coordinates span all 32 sign/prime classes, with their
  certificates (points and square roots from tools/g289f4h_tp.py, a computation tool; everything is rechecked here by rfl).
    beqB, beqL, beqCL, inV67606    V-membership by Boolean comparison (no decidability instances)
    vtor67606                       the classes of E[2] lie in V
    tp1 … tp5, ok1 … ok5           the translation points and AssembleN.TPok for each
  Lean 4 core plus bsd/AssembleN, bsd/Tor67606, bsd/PtCertZ.
-/
import bsd.AssembleN
import bsd.Tor67606
import bsd.PtCertZ

set_option maxRecDepth 100000

namespace TP67606
open DetChain LibRing LibRat LibInt QModel QCls SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN
  QModelZ TorGen Tor67606 AssembleN PtCertZ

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
  (⟨false, [false, false, false, true]⟩, ⟨false, [true, true, true, false]⟩),
  (⟨false, [false, false, true, false]⟩, ⟨false, [true, false, true, false]⟩),
  (⟨false, [false, false, true, true]⟩, ⟨false, [false, true, false, false]⟩),
  (⟨false, [false, true, false, false]⟩, ⟨false, [true, true, true, false]⟩),
  (⟨false, [false, true, false, true]⟩, ⟨false, [false, false, false, false]⟩),
  (⟨false, [false, true, true, false]⟩, ⟨false, [false, true, false, false]⟩),
  (⟨false, [false, true, true, true]⟩, ⟨false, [true, false, true, false]⟩),
  (⟨false, [true, false, false, false]⟩, ⟨false, [false, false, true, false]⟩),
  (⟨false, [true, false, false, true]⟩, ⟨false, [true, true, false, false]⟩),
  (⟨false, [true, false, true, false]⟩, ⟨false, [true, false, false, false]⟩),
  (⟨false, [true, false, true, true]⟩, ⟨false, [false, true, true, false]⟩),
  (⟨false, [true, true, false, false]⟩, ⟨false, [true, true, false, false]⟩),
  (⟨false, [true, true, false, true]⟩, ⟨false, [false, false, true, false]⟩),
  (⟨false, [true, true, true, false]⟩, ⟨false, [false, true, true, false]⟩),
  (⟨false, [true, true, true, true]⟩, ⟨false, [true, false, false, false]⟩),
  (⟨true, [false, false, false, false]⟩, ⟨true, [true, true, true, true]⟩),
  (⟨true, [false, false, false, true]⟩, ⟨true, [false, false, false, true]⟩),
  (⟨true, [false, false, true, false]⟩, ⟨true, [false, true, false, true]⟩),
  (⟨true, [false, false, true, true]⟩, ⟨true, [true, false, true, true]⟩),
  (⟨true, [false, true, false, false]⟩, ⟨true, [false, false, false, true]⟩),
  (⟨true, [false, true, false, true]⟩, ⟨true, [true, true, true, true]⟩),
  (⟨true, [false, true, true, false]⟩, ⟨true, [true, false, true, true]⟩),
  (⟨true, [false, true, true, true]⟩, ⟨true, [false, true, false, true]⟩),
  (⟨true, [true, false, false, false]⟩, ⟨true, [true, true, false, true]⟩),
  (⟨true, [true, false, false, true]⟩, ⟨true, [false, false, true, true]⟩),
  (⟨true, [true, false, true, false]⟩, ⟨true, [false, true, true, true]⟩),
  (⟨true, [true, false, true, true]⟩, ⟨true, [true, false, false, true]⟩),
  (⟨true, [true, true, false, false]⟩, ⟨true, [false, false, true, true]⟩),
  (⟨true, [true, true, false, true]⟩, ⟨true, [true, true, false, true]⟩),
  (⟨true, [true, true, true, false]⟩, ⟨true, [true, false, false, true]⟩),
  (⟨true, [true, true, true, true]⟩, ⟨true, [false, true, true, true]⟩)]

def inV67606 (β β' : CL) : Bool := Vlist.any (fun p => beqCL p.1 β && beqCL p.2 β')

theorem vtor67606 : ∀ s t : Bool, inV67606 (tcA P67606 td67606 s t) (tcB P67606 td67606 s t) = true
  | false, false => rfl
  | true, false => rfl
  | false, true => rfl
  | true, true => rfl

def invChk (c c' : CL) : Bool :=
  allCL 4 (fun β => allCL 4 (fun β' => beqB (inV67606 (cxor β c) (cxor β' c')) (inV67606 β β')))

theorem inv_of_chk (c c' : CL) (h : invChk c c' = true) :
    ∀ β β' : CL, WF P67606 β → WF P67606 β' → inV67606 (cxor β c) (cxor β' c') = inV67606 β β' := fun β β' w w' =>
  beqB_eq _ _ (allCL_app P67606 _ (allCL_app P67606 _ h β w) β' w')

theorem ne_ofNat (k : Nat) : Int.ofNat (k + 1) ≠ 0 := fun h => Nat.noConfusion (Int.ofNat.inj h)

-- point 1: x = 170093
def tp1 : TP := ⟨PtCert.mkQ (170093) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (64371153) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨false, [false, true, true, false]⟩, ⟨false, [false, true, false, false]⟩⟩
theorem ok1 : TPok n67606 P67606 inV67606 tp1 :=
  ⟨onE_of_intZ 67606 _ _ rfl, nd_ofZ 67606 _ rfl rfl rfl,
   hc_of_intZ 67606 P67606 _ (PtCert.mkQ (47) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (121) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 2: x = 206998
def tp2 : TP := ⟨PtCert.mkQ (206998) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (89013408) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨false, [true, false, true, false]⟩, ⟨false, [true, false, false, false]⟩⟩
theorem ok2 : TPok n67606 P67606 inV67606 tp2 :=
  ⟨onE_of_intZ 67606 _ _ rfl, nd_ofZ 67606 _ rfl rfl rfl,
   hc_of_intZ 67606 P67606 _ (PtCert.mkQ (97) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (264) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 3: x = 629442
def tp3 : TP := ⟨PtCert.mkQ (629442) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (496493976) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨false, [true, false, false, false]⟩, ⟨false, [false, false, true, false]⟩⟩
theorem ok3 : TPok n67606 P67606 inV67606 tp3 :=
  ⟨onE_of_intZ 67606 _ _ rfl, nd_ofZ 67606 _ rfl rfl rfl,
   hc_of_intZ 67606 P67606 _ (PtCert.mkQ (561) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (226) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 4: x = 18972702/121
def tp4 : TP := ⟨PtCert.mkQ (18972702) 121 (Nat.succ_pos 120) (-21) (3292783) rfl, PtCert.mkQ (-74564525784) 1331 (Nat.succ_pos 1330) (-32) (1792685819) rfl, ⟨false, [true, false, false, true]⟩, ⟨false, [true, true, false, false]⟩⟩
theorem ok4 : TPok n67606 P67606 inV67606 tp4 :=
  ⟨onE_of_intZ 67606 _ _ rfl, nd_ofZ 67606 _ rfl rfl rfl,
   hc_of_intZ 67606 P67606 _ (PtCert.mkQ (147) 11 (Nat.succ_pos 10) (3) (-40) rfl) (PtCert.mkQ (878) 11 (Nat.succ_pos 10) (5) (-399) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 5: x = -12854798/441
def tp5 : TP := ⟨PtCert.mkQ (-12854798) 441 (Nat.succ_pos 440) (-109) (3177263) rfl, PtCert.mkQ (-96448380776) 9261 (Nat.succ_pos 9260) (755) (-7862922739) rfl, ⟨true, [true, false, false, true]⟩, ⟨true, [false, false, true, true]⟩⟩
theorem ok5 : TPok n67606 P67606 inV67606 tp5 :=
  ⟨onE_of_intZ 67606 _ _ rfl, nd_ofZ 67606 _ rfl rfl rfl,
   hc_of_intZ 67606 P67606 _ (PtCert.mkQ (121) 21 (Nat.succ_pos 20) (4) (-23) rfl) (PtCert.mkQ (94) 21 (Nat.succ_pos 20) (-2) (9) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

end TP67606

#print axioms TP67606.beqB_eq
#print axioms TP67606.vtor67606
#print axioms TP67606.inv_of_chk
#print axioms TP67606.ne_ofNat
#print axioms TP67606.ok1
#print axioms TP67606.ok2
#print axioms TP67606.ok3
#print axioms TP67606.ok4
#print axioms TP67606.ok5
