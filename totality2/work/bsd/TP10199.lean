/-
  bsd/TP10199.lean — T39 (goal G289f-4h-5e2/5e3): the image V of E_10199 (32 classes: three Rank3Cert points and E[2])
  and five translation points away from E[2] whose first coordinates span all 32 sign/prime classes, with their
  certificates (points and square roots from tools/g289f4h_tp.py, a computation tool; everything is rechecked here by rfl).
    beqB, beqL, beqCL, inV10199    V-membership by Boolean comparison (no decidability instances)
    vtor10199                       the classes of E[2] lie in V
    tp1 … tp5, ok1 … ok5           the translation points and AssembleN.TPok for each
  Lean 4 core plus bsd/AssembleN, bsd/Tor10199, bsd/PtCertZ.
-/
import bsd.AssembleN
import bsd.Tor10199
import bsd.PtCertZ

set_option maxRecDepth 100000

namespace TP10199
open DetChain LibRing LibRat LibInt QModel QCls SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN
  QModelZ TorGen Tor10199 AssembleN PtCertZ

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
  (⟨false, [false, false, false, false]⟩, ⟨false, [true, false, false, false]⟩),
  (⟨false, [false, false, false, true]⟩, ⟨false, [false, true, false, true]⟩),
  (⟨false, [false, false, false, true]⟩, ⟨false, [true, true, false, true]⟩),
  (⟨false, [false, false, true, false]⟩, ⟨false, [false, true, false, true]⟩),
  (⟨false, [false, false, true, false]⟩, ⟨false, [true, true, false, true]⟩),
  (⟨false, [false, false, true, true]⟩, ⟨false, [false, false, false, false]⟩),
  (⟨false, [false, false, true, true]⟩, ⟨false, [true, false, false, false]⟩),
  (⟨false, [false, true, false, false]⟩, ⟨false, [false, false, false, false]⟩),
  (⟨false, [false, true, false, false]⟩, ⟨false, [true, false, false, false]⟩),
  (⟨false, [false, true, false, true]⟩, ⟨false, [false, true, false, true]⟩),
  (⟨false, [false, true, false, true]⟩, ⟨false, [true, true, false, true]⟩),
  (⟨false, [false, true, true, false]⟩, ⟨false, [false, true, false, true]⟩),
  (⟨false, [false, true, true, false]⟩, ⟨false, [true, true, false, true]⟩),
  (⟨false, [false, true, true, true]⟩, ⟨false, [false, false, false, false]⟩),
  (⟨false, [false, true, true, true]⟩, ⟨false, [true, false, false, false]⟩),
  (⟨true, [false, false, false, false]⟩, ⟨true, [false, true, true, true]⟩),
  (⟨true, [false, false, false, false]⟩, ⟨true, [true, true, true, true]⟩),
  (⟨true, [false, false, false, true]⟩, ⟨true, [false, false, true, false]⟩),
  (⟨true, [false, false, false, true]⟩, ⟨true, [true, false, true, false]⟩),
  (⟨true, [false, false, true, false]⟩, ⟨true, [false, false, true, false]⟩),
  (⟨true, [false, false, true, false]⟩, ⟨true, [true, false, true, false]⟩),
  (⟨true, [false, false, true, true]⟩, ⟨true, [false, true, true, true]⟩),
  (⟨true, [false, false, true, true]⟩, ⟨true, [true, true, true, true]⟩),
  (⟨true, [false, true, false, false]⟩, ⟨true, [false, true, true, true]⟩),
  (⟨true, [false, true, false, false]⟩, ⟨true, [true, true, true, true]⟩),
  (⟨true, [false, true, false, true]⟩, ⟨true, [false, false, true, false]⟩),
  (⟨true, [false, true, false, true]⟩, ⟨true, [true, false, true, false]⟩),
  (⟨true, [false, true, true, false]⟩, ⟨true, [false, false, true, false]⟩),
  (⟨true, [false, true, true, false]⟩, ⟨true, [true, false, true, false]⟩),
  (⟨true, [false, true, true, true]⟩, ⟨true, [false, true, true, true]⟩),
  (⟨true, [false, true, true, true]⟩, ⟨true, [true, true, true, true]⟩)]

def inV10199 (β β' : CL) : Bool := Vlist.any (fun p => beqCL p.1 β && beqCL p.2 β')

theorem vtor10199 : ∀ s t : Bool, inV10199 (tcA P10199 td10199 s t) (tcB P10199 td10199 s t) = true
  | false, false => rfl
  | true, false => rfl
  | false, true => rfl
  | true, true => rfl

def invChk (c c' : CL) : Bool :=
  allCL 4 (fun β => allCL 4 (fun β' => beqB (inV10199 (cxor β c) (cxor β' c')) (inV10199 β β')))

theorem inv_of_chk (c c' : CL) (h : invChk c c' = true) :
    ∀ β β' : CL, WF P10199 β → WF P10199 β' → inV10199 (cxor β c) (cxor β' c') = inV10199 β β' := fun β β' w w' =>
  beqB_eq _ _ (allCL_app P10199 _ (allCL_app P10199 _ h β w) β' w')

theorem ne_ofNat (k : Nat) : Int.ofNat (k + 1) ≠ 0 := fun h => Nat.noConfusion (Int.ofNat.inj h)

-- point 1: x = 20727
def tp1 : TP := ⟨PtCert.mkQ (20727) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (2597784) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨false, [false, false, false, true]⟩, ⟨false, [true, true, false, true]⟩⟩
theorem ok1 : TPok n10199 P10199 inV10199 tp1 :=
  ⟨onE_of_intZ 10199 _ _ rfl, nd_ofZ 10199 _ rfl rfl rfl,
   hc_of_intZ 10199 P10199 _ (PtCert.mkQ (21) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (4) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 2: x = -3472
def tp2 : TP := ⟨PtCert.mkQ (-3472) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (-565068) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨true, [false, true, true, false]⟩, ⟨true, [false, false, true, false]⟩⟩
theorem ok2 : TPok n10199 P10199 inV10199 tp2 :=
  ⟨onE_of_intZ 10199 _ _ rfl, nd_ofZ 10199 _ rfl rfl rfl,
   hc_of_intZ 10199 P10199 _ (PtCert.mkQ (4) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (21) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 3: x = 35287
def tp3 : TP := ⟨PtCert.mkQ (35287) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (6345696) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨false, [false, true, false, false]⟩, ⟨false, [true, false, false, false]⟩⟩
theorem ok3 : TPok n10199 P10199 inV10199 tp3 :=
  ⟨onE_of_intZ 10199 _ _ rfl, nd_ofZ 10199 _ rfl rfl rfl,
   hc_of_intZ 10199 P10199 _ (PtCert.mkQ (71) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (112) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 4: x = -45167/9
def tp4 : TP := ⟨PtCert.mkQ (-45167) 9 (Nat.succ_pos 8) (2) (-10037) rfl, PtCert.mkQ (16982792) 27 (Nat.succ_pos 26) (-10) (6289923) rfl, ⟨true, [false, false, false, true]⟩, ⟨true, [true, false, true, false]⟩⟩
theorem ok4 : TPok n10199 P10199 inV10199 tp4 :=
  ⟨onE_of_intZ 10199 _ _ rfl, nd_ofZ 10199 _ rfl rfl rfl,
   hc_of_intZ 10199 P10199 _ (PtCert.mkQ (31) 3 (Nat.succ_pos 2) (1) (-10) rfl) (PtCert.mkQ (47) 3 (Nat.succ_pos 2) (-1) (16) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

end TP10199

#print axioms TP10199.beqB_eq
#print axioms TP10199.vtor10199
#print axioms TP10199.inv_of_chk
#print axioms TP10199.ne_ofNat
#print axioms TP10199.ok1
#print axioms TP10199.ok2
#print axioms TP10199.ok3
#print axioms TP10199.ok4
