/-
  bsd/TP17958.lean — T39 (goal G289f-4h-5e2/5e3): the image V of E_17958 (32 classes: three Rank3Cert points and E[2])
  and five translation points away from E[2] whose first coordinates span all 32 sign/prime classes, with their
  certificates (points and square roots from tools/g289f4h_tp.py, a computation tool; everything is rechecked here by rfl).
    beqB, beqL, beqCL, inV17958    V-membership by Boolean comparison (no decidability instances)
    vtor17958                       the classes of E[2] lie in V
    tp1 … tp5, ok1 … ok5           the translation points and AssembleN.TPok for each
  Lean 4 core plus bsd/AssembleN, bsd/Tor17958, bsd/PtCertZ.
-/
import bsd.AssembleN
import bsd.Tor17958
import bsd.PtCertZ

set_option maxRecDepth 100000

namespace TP17958
open DetChain LibRing LibRat LibInt QModel QCls SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN
  QModelZ TorGen Tor17958 AssembleN PtCertZ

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
  (⟨false, [false, true, true, false]⟩, ⟨false, [true, true, true, false]⟩),
  (⟨false, [false, true, true, false]⟩, ⟨false, [true, true, true, true]⟩),
  (⟨false, [false, true, true, true]⟩, ⟨false, [true, true, true, false]⟩),
  (⟨false, [false, true, true, true]⟩, ⟨false, [true, true, true, true]⟩),
  (⟨false, [true, false, false, false]⟩, ⟨false, [false, true, true, false]⟩),
  (⟨false, [true, false, false, false]⟩, ⟨false, [false, true, true, true]⟩),
  (⟨false, [true, false, false, true]⟩, ⟨false, [false, true, true, false]⟩),
  (⟨false, [true, false, false, true]⟩, ⟨false, [false, true, true, true]⟩),
  (⟨false, [true, true, true, false]⟩, ⟨false, [true, false, false, false]⟩),
  (⟨false, [true, true, true, false]⟩, ⟨false, [true, false, false, true]⟩),
  (⟨false, [true, true, true, true]⟩, ⟨false, [true, false, false, false]⟩),
  (⟨false, [true, true, true, true]⟩, ⟨false, [true, false, false, true]⟩),
  (⟨true, [false, false, false, false]⟩, ⟨true, [true, true, true, false]⟩),
  (⟨true, [false, false, false, false]⟩, ⟨true, [true, true, true, true]⟩),
  (⟨true, [false, false, false, true]⟩, ⟨true, [true, true, true, false]⟩),
  (⟨true, [false, false, false, true]⟩, ⟨true, [true, true, true, true]⟩),
  (⟨true, [false, true, true, false]⟩, ⟨true, [false, false, false, false]⟩),
  (⟨true, [false, true, true, false]⟩, ⟨true, [false, false, false, true]⟩),
  (⟨true, [false, true, true, true]⟩, ⟨true, [false, false, false, false]⟩),
  (⟨true, [false, true, true, true]⟩, ⟨true, [false, false, false, true]⟩),
  (⟨true, [true, false, false, false]⟩, ⟨true, [true, false, false, false]⟩),
  (⟨true, [true, false, false, false]⟩, ⟨true, [true, false, false, true]⟩),
  (⟨true, [true, false, false, true]⟩, ⟨true, [true, false, false, false]⟩),
  (⟨true, [true, false, false, true]⟩, ⟨true, [true, false, false, true]⟩),
  (⟨true, [true, true, true, false]⟩, ⟨true, [false, true, true, false]⟩),
  (⟨true, [true, true, true, false]⟩, ⟨true, [false, true, true, true]⟩),
  (⟨true, [true, true, true, true]⟩, ⟨true, [false, true, true, false]⟩),
  (⟨true, [true, true, true, true]⟩, ⟨true, [false, true, true, true]⟩)]

def inV17958 (β β' : CL) : Bool := Vlist.any (fun p => beqCL p.1 β && beqCL p.2 β')

theorem vtor17958 : ∀ s t : Bool, inV17958 (tcA P17958 td17958 s t) (tcB P17958 td17958 s t) = true
  | false, false => rfl
  | true, false => rfl
  | false, true => rfl
  | true, true => rfl

def invChk (c c' : CL) : Bool :=
  allCL 4 (fun β => allCL 4 (fun β' => beqB (inV17958 (cxor β c) (cxor β' c')) (inV17958 β β')))

theorem inv_of_chk (c c' : CL) (h : invChk c c' = true) :
    ∀ β β' : CL, WF P17958 β → WF P17958 β' → inV17958 (cxor β c) (cxor β' c') = inV17958 β β' := fun β β' w w' =>
  beqB_eq _ _ (allCL_app P17958 _ (allCL_app P17958 _ h β w) β' w')

theorem ne_ofNat (k : Nat) : Int.ofNat (k + 1) ≠ 0 := fun h => Nat.noConfusion (Int.ofNat.inj h)

-- point 1: x = 30258
def tp1 : TP := ⟨PtCert.mkQ (30258) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (4236120) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨false, [true, false, false, false]⟩, ⟨false, [false, true, true, false]⟩⟩
theorem ok1 : TPok n17958 P17958 inV17958 tp1 :=
  ⟨onE_of_intZ 17958 _ _ rfl, nd_ofZ 17958 _ rfl rfl rfl,
   hc_of_intZ 17958 P17958 _ (PtCert.mkQ (123) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (10) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 2: x = -15842
def tp2 : TP := ⟨PtCert.mkQ (-15842) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (1064440) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨true, [true, false, false, false]⟩, ⟨true, [true, false, false, false]⟩⟩
theorem ok2 : TPok n17958 P17958 inV17958 tp2 :=
  ⟨onE_of_intZ 17958 _ _ rfl, nd_ofZ 17958 _ rfl rfl rfl,
   hc_of_intZ 17958 P17958 _ (PtCert.mkQ (89) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (130) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 3: x = 1252753/16
def tp3 : TP := ⟨PtCert.mkQ (1252753) 16 (Nat.succ_pos 15) (1) (-78297) rfl, PtCert.mkQ (1364783545) 64 (Nat.succ_pos 63) (9) (-191922686) rfl, ⟨false, [false, false, false, true]⟩, ⟨false, [false, false, false, true]⟩⟩
theorem ok3 : TPok n17958 P17958 inV17958 tp3 :=
  ⟨onE_of_intZ 17958 _ _ rfl, nd_ofZ 17958 _ rfl rfl rfl,
   hc_of_intZ 17958 P17958 _ (PtCert.mkQ (131) 4 (Nat.succ_pos 3) (-1) (33) rfl) (PtCert.mkQ (115) 4 (Nat.succ_pos 3) (-1) (29) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 4: x = -224475/49
def tp4 : TP := ⟨PtCert.mkQ (-224475) 49 (Nat.succ_pos 48) (-8) (36649) rfl, PtCert.mkQ (-403112205) 343 (Nat.succ_pos 342) (62) (-72865763) rfl, ⟨true, [false, true, true, true]⟩, ⟨true, [false, false, false, true]⟩⟩
theorem ok4 : TPok n17958 P17958 inV17958 tp4 :=
  ⟨onE_of_intZ 17958 _ _ rfl, nd_ofZ 17958 _ rfl rfl rfl,
   hc_of_intZ 17958 P17958 _ (PtCert.mkQ (5) 7 (Nat.succ_pos 6) (3) (-2) rfl) (PtCert.mkQ (123) 7 (Nat.succ_pos 6) (2) (-35) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

end TP17958

#print axioms TP17958.beqB_eq
#print axioms TP17958.vtor17958
#print axioms TP17958.inv_of_chk
#print axioms TP17958.ne_ofNat
#print axioms TP17958.ok1
#print axioms TP17958.ok2
#print axioms TP17958.ok3
#print axioms TP17958.ok4
