/-
  bsd/TP170877.lean — T39 (goal G289f-4h-5e2/5e3): the image V of E_170877 (32 classes: three Rank3Cert points and E[2])
  and five translation points away from E[2] whose first coordinates span all 32 sign/prime classes, with their
  certificates (points and square roots from tools/g289f4h_tp.py, a computation tool; everything is rechecked here by rfl).
    beqB, beqL, beqCL, inV170877    V-membership by Boolean comparison (no decidability instances)
    vtor170877                       the classes of E[2] lie in V
    tp1 … tp5, ok1 … ok5           the translation points and AssembleN.TPok for each
  Lean 4 core plus bsd/AssembleN, bsd/Tor170877, bsd/PtCertZ.
-/
import bsd.AssembleN
import bsd.Tor170877
import bsd.PtCertZ

set_option maxRecDepth 100000

namespace TP170877
open DetChain LibRing LibRat LibInt QModel QCls SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN
  QModelZ TorGen Tor170877 AssembleN PtCertZ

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
  (⟨false, [false, false, false, false, true]⟩, ⟨false, [false, false, true, true, true]⟩),
  (⟨false, [false, false, false, true, false]⟩, ⟨false, [false, false, false, true, false]⟩),
  (⟨false, [false, false, false, true, true]⟩, ⟨false, [false, false, true, false, true]⟩),
  (⟨false, [false, false, true, false, false]⟩, ⟨false, [false, false, false, true, false]⟩),
  (⟨false, [false, false, true, false, true]⟩, ⟨false, [false, false, true, false, true]⟩),
  (⟨false, [false, false, true, true, false]⟩, ⟨false, [false, false, false, false, false]⟩),
  (⟨false, [false, false, true, true, true]⟩, ⟨false, [false, false, true, true, true]⟩),
  (⟨false, [false, true, false, false, false]⟩, ⟨false, [true, false, true, true, true]⟩),
  (⟨false, [false, true, false, false, true]⟩, ⟨false, [true, false, false, false, false]⟩),
  (⟨false, [false, true, false, true, false]⟩, ⟨false, [true, false, true, false, true]⟩),
  (⟨false, [false, true, false, true, true]⟩, ⟨false, [true, false, false, true, false]⟩),
  (⟨false, [false, true, true, false, false]⟩, ⟨false, [true, false, true, false, true]⟩),
  (⟨false, [false, true, true, false, true]⟩, ⟨false, [true, false, false, true, false]⟩),
  (⟨false, [false, true, true, true, false]⟩, ⟨false, [true, false, true, true, true]⟩),
  (⟨false, [false, true, true, true, true]⟩, ⟨false, [true, false, false, false, false]⟩),
  (⟨true, [false, false, false, false, false]⟩, ⟨true, [false, true, true, true, true]⟩),
  (⟨true, [false, false, false, false, true]⟩, ⟨true, [false, true, false, false, false]⟩),
  (⟨true, [false, false, false, true, false]⟩, ⟨true, [false, true, true, false, true]⟩),
  (⟨true, [false, false, false, true, true]⟩, ⟨true, [false, true, false, true, false]⟩),
  (⟨true, [false, false, true, false, false]⟩, ⟨true, [false, true, true, false, true]⟩),
  (⟨true, [false, false, true, false, true]⟩, ⟨true, [false, true, false, true, false]⟩),
  (⟨true, [false, false, true, true, false]⟩, ⟨true, [false, true, true, true, true]⟩),
  (⟨true, [false, false, true, true, true]⟩, ⟨true, [false, true, false, false, false]⟩),
  (⟨true, [false, true, false, false, false]⟩, ⟨true, [true, true, false, false, false]⟩),
  (⟨true, [false, true, false, false, true]⟩, ⟨true, [true, true, true, true, true]⟩),
  (⟨true, [false, true, false, true, false]⟩, ⟨true, [true, true, false, true, false]⟩),
  (⟨true, [false, true, false, true, true]⟩, ⟨true, [true, true, true, false, true]⟩),
  (⟨true, [false, true, true, false, false]⟩, ⟨true, [true, true, false, true, false]⟩),
  (⟨true, [false, true, true, false, true]⟩, ⟨true, [true, true, true, false, true]⟩),
  (⟨true, [false, true, true, true, false]⟩, ⟨true, [true, true, false, false, false]⟩),
  (⟨true, [false, true, true, true, true]⟩, ⟨true, [true, true, true, true, true]⟩)]

def inV170877 (β β' : CL) : Bool := Vlist.any (fun p => beqCL p.1 β && beqCL p.2 β')

theorem vtor170877 : ∀ s t : Bool, inV170877 (tcA P170877 td170877 s t) (tcB P170877 td170877 s t) = true
  | false, false => rfl
  | true, false => rfl
  | false, true => rfl
  | true, true => rfl

def invChk (c c' : CL) : Bool :=
  allCL 5 (fun β => allCL 5 (fun β' => beqB (inV170877 (cxor β c) (cxor β' c')) (inV170877 β β')))

theorem inv_of_chk (c c' : CL) (h : invChk c c' = true) :
    ∀ β β' : CL, WF P170877 β → WF P170877 β' → inV170877 (cxor β c) (cxor β' c') = inV170877 β β' := fun β β' w w' =>
  beqB_eq _ _ (allCL_app P170877 _ (allCL_app P170877 _ h β w) β' w')

theorem ne_ofNat (k : Nat) : Int.ofNat (k + 1) ≠ 0 := fun h => Nat.noConfusion (Int.ofNat.inj h)

-- point 1: x = 174748
def tp1 : TP := ⟨PtCert.mkQ (174748) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (15290450) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨false, [false, false, true, false, false]⟩, ⟨false, [false, false, false, true, false]⟩⟩
theorem ok1 : TPok n170877 P170877 inV170877 tp1 :=
  ⟨onE_of_intZ 170877 _ _ rfl, nd_ofZ 170877 _ rfl rfl rfl,
   hc_of_intZ 170877 P170877 _ (PtCert.mkQ (158) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (7) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 2: x = -112167/4
def tp2 : TP := ⟨PtCert.mkQ (-112167) 4 (Nat.succ_pos 3) (-1) (28042) rfl, PtCert.mkQ (225812565) 8 (Nat.succ_pos 7) (-3) (84679712) rfl, ⟨true, [false, false, false, false, true]⟩, ⟨true, [false, true, false, false, false]⟩⟩
theorem ok2 : TPok n170877 P170877 inV170877 tp2 :=
  ⟨onE_of_intZ 170877 _ _ rfl, nd_ofZ 170877 _ rfl rfl rfl,
   hc_of_intZ 170877 P170877 _ (PtCert.mkQ (33) 2 (Nat.succ_pos 1) (1) (-16) rfl) (PtCert.mkQ (515) 2 (Nat.succ_pos 1) (1) (-257) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 3: x = -668367/4
def tp3 : TP := ⟨PtCert.mkQ (-668367) 4 (Nat.succ_pos 3) (-1) (167092) rfl, PtCert.mkQ (116964225) 8 (Nat.succ_pos 7) (1) (-14620528) rfl, ⟨true, [false, false, true, false, false]⟩, ⟨true, [false, true, true, false, true]⟩⟩
theorem ok3 : TPok n170877 P170877 inV170877 tp3 :=
  ⟨onE_of_intZ 170877 _ _ rfl, nd_ofZ 170877 _ rfl rfl rfl,
   hc_of_intZ 170877 P170877 _ (PtCert.mkQ (309) 2 (Nat.succ_pos 1) (1) (-154) rfl) (PtCert.mkQ (25) 2 (Nat.succ_pos 1) (1) (-12) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 4: x = 15256875
def tp4 : TP := ⟨PtCert.mkQ (15256875) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (-59589692100) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨false, [false, true, false, true, true]⟩, ⟨false, [true, false, false, true, false]⟩⟩
theorem ok4 : TPok n170877 P170877 inV170877 tp4 :=
  ⟨onE_of_intZ 170877 _ _ rfl, nd_ofZ 170877 _ rfl rfl rfl,
   hc_of_intZ 170877 P170877 _ (PtCert.mkQ (25) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (309) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 5: x = -7882923/49
def tp5 : TP := ⟨PtCert.mkQ (-7882923) 49 (Nat.succ_pos 48) (-1) (160876) rfl, PtCert.mkQ (7924453020) 343 (Nat.succ_pos 342) (148) (-3419297513) rfl, ⟨true, [false, true, false, false, false]⟩, ⟨true, [true, true, false, false, false]⟩⟩
theorem ok5 : TPok n170877 P170877 inV170877 tp5 :=
  ⟨onE_of_intZ 170877 _ _ rfl, nd_ofZ 170877 _ rfl rfl rfl,
   hc_of_intZ 170877 P170877 _ (PtCert.mkQ (1621) 7 (Nat.succ_pos 6) (2) (-463) rfl) (PtCert.mkQ (1646) 7 (Nat.succ_pos 6) (1) (-235) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

end TP170877

#print axioms TP170877.beqB_eq
#print axioms TP170877.vtor170877
#print axioms TP170877.inv_of_chk
#print axioms TP170877.ne_ofNat
#print axioms TP170877.ok1
#print axioms TP170877.ok2
#print axioms TP170877.ok3
#print axioms TP170877.ok4
#print axioms TP170877.ok5
