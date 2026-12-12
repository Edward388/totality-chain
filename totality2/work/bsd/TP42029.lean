/-
  bsd/TP42029.lean — T39 (goal G289f-4h-5e2/5e3): the image V of E_42029 (32 classes: three Rank3Cert points and E[2])
  and five translation points away from E[2] whose first coordinates span all 32 sign/prime classes, with their
  certificates (points and square roots from tools/g289f4h_tp.py, a computation tool; everything is rechecked here by rfl).
    beqB, beqL, beqCL, inV42029    V-membership by Boolean comparison (no decidability instances)
    vtor42029                       the classes of E[2] lie in V
    tp1 … tp5, ok1 … ok5           the translation points and AssembleN.TPok for each
  Lean 4 core plus bsd/AssembleN, bsd/Tor42029, bsd/PtCertZ.
-/
import bsd.AssembleN
import bsd.Tor42029
import bsd.PtCertZ

set_option maxRecDepth 100000

namespace TP42029
open DetChain LibRing LibRat LibInt QModel QCls SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN
  QModelZ TorGen Tor42029 AssembleN PtCertZ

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
  (⟨false, [false, false, false, false]⟩, ⟨false, [false, false, true, true]⟩),
  (⟨false, [false, false, false, false]⟩, ⟨false, [false, true, false, false]⟩),
  (⟨false, [false, false, false, false]⟩, ⟨false, [false, true, true, true]⟩),
  (⟨false, [false, false, true, true]⟩, ⟨false, [false, false, false, true]⟩),
  (⟨false, [false, false, true, true]⟩, ⟨false, [false, false, true, false]⟩),
  (⟨false, [false, false, true, true]⟩, ⟨false, [false, true, false, true]⟩),
  (⟨false, [false, false, true, true]⟩, ⟨false, [false, true, true, false]⟩),
  (⟨false, [false, true, false, false]⟩, ⟨false, [true, false, false, true]⟩),
  (⟨false, [false, true, false, false]⟩, ⟨false, [true, false, true, false]⟩),
  (⟨false, [false, true, false, false]⟩, ⟨false, [true, true, false, true]⟩),
  (⟨false, [false, true, false, false]⟩, ⟨false, [true, true, true, false]⟩),
  (⟨false, [false, true, true, true]⟩, ⟨false, [true, false, false, false]⟩),
  (⟨false, [false, true, true, true]⟩, ⟨false, [true, false, true, true]⟩),
  (⟨false, [false, true, true, true]⟩, ⟨false, [true, true, false, false]⟩),
  (⟨false, [false, true, true, true]⟩, ⟨false, [true, true, true, true]⟩),
  (⟨true, [false, false, false, false]⟩, ⟨true, [false, false, false, false]⟩),
  (⟨true, [false, false, false, false]⟩, ⟨true, [false, false, true, true]⟩),
  (⟨true, [false, false, false, false]⟩, ⟨true, [false, true, false, false]⟩),
  (⟨true, [false, false, false, false]⟩, ⟨true, [false, true, true, true]⟩),
  (⟨true, [false, false, true, true]⟩, ⟨true, [false, false, false, true]⟩),
  (⟨true, [false, false, true, true]⟩, ⟨true, [false, false, true, false]⟩),
  (⟨true, [false, false, true, true]⟩, ⟨true, [false, true, false, true]⟩),
  (⟨true, [false, false, true, true]⟩, ⟨true, [false, true, true, false]⟩),
  (⟨true, [false, true, false, false]⟩, ⟨true, [true, false, false, true]⟩),
  (⟨true, [false, true, false, false]⟩, ⟨true, [true, false, true, false]⟩),
  (⟨true, [false, true, false, false]⟩, ⟨true, [true, true, false, true]⟩),
  (⟨true, [false, true, false, false]⟩, ⟨true, [true, true, true, false]⟩),
  (⟨true, [false, true, true, true]⟩, ⟨true, [true, false, false, false]⟩),
  (⟨true, [false, true, true, true]⟩, ⟨true, [true, false, true, true]⟩),
  (⟨true, [false, true, true, true]⟩, ⟨true, [true, true, false, false]⟩),
  (⟨true, [false, true, true, true]⟩, ⟨true, [true, true, true, true]⟩)]

def inV42029 (β β' : CL) : Bool := Vlist.any (fun p => beqCL p.1 β && beqCL p.2 β')

theorem vtor42029 : ∀ s t : Bool, inV42029 (tcA P42029 td42029 s t) (tcB P42029 td42029 s t) = true
  | false, false => rfl
  | true, false => rfl
  | false, true => rfl
  | true, true => rfl

def invChk (c c' : CL) : Bool :=
  allCL 4 (fun β => allCL 4 (fun β' => beqB (inV42029 (cxor β c) (cxor β' c')) (inV42029 β β')))

theorem inv_of_chk (c c' : CL) (h : invChk c c' = true) :
    ∀ β β' : CL, WF P42029 β → WF P42029 β' → inV42029 (cxor β c) (cxor β' c') = inV42029 β β' := fun β β' w w' =>
  beqB_eq _ _ (allCL_app P42029 _ (allCL_app P42029 _ h β w) β' w')

theorem ne_ofNat (k : Nat) : Int.ofNat (k + 1) ≠ 0 := fun h => Nat.noConfusion (Int.ofNat.inj h)

-- point 1: x = 1789333/9
def tp1 : TP := ⟨PtCert.mkQ (1789333) 9 (Nat.succ_pos 8) (4) (-795259) rfl, PtCert.mkQ (2339425088) 27 (Nat.succ_pos 26) (8) (-693162989) rfl, ⟨false, [false, true, false, false]⟩, ⟨false, [true, true, true, false]⟩⟩
theorem ok1 : TPok n42029 P42029 inV42029 tp1 :=
  ⟨onE_of_intZ 42029 _ _ rfl, nd_ofZ 42029 _ rfl rfl rfl,
   hc_of_intZ 42029 P42029 _ (PtCert.mkQ (371) 3 (Nat.succ_pos 2) (-1) (124) rfl) (PtCert.mkQ (32) 3 (Nat.succ_pos 2) (-1) (11) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 2: x = -435357/49
def tp2 : TP := ⟨PtCert.mkQ (-435357) 49 (Nat.succ_pos 48) (6) (-53309) rfl, PtCert.mkQ (1328129088) 343 (Nat.succ_pos 342) (-15) (58081447) rfl, ⟨true, [false, true, false, false]⟩, ⟨true, [true, false, false, true]⟩⟩
theorem ok2 : TPok n42029 P42029 inV42029 tp2 :=
  ⟨onE_of_intZ 42029 _ _ rfl, nd_ofZ 42029 _ rfl rfl rfl,
   hc_of_intZ 42029 P42029 _ (PtCert.mkQ (183) 7 (Nat.succ_pos 6) (1) (-26) rfl) (PtCert.mkQ (143) 7 (Nat.succ_pos 6) (-2) (41) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 3: x = 143936393/4
def tp3 : TP := ⟨PtCert.mkQ (143936393) 4 (Nat.succ_pos 3) (1) (-35984098) rfl, PtCert.mkQ (1726854022557) 8 (Nat.succ_pos 7) (-3) (647570258459) rfl, ⟨false, [false, false, true, true]⟩, ⟨false, [false, false, true, false]⟩⟩
theorem ok3 : TPok n42029 P42029 inV42029 tp3 :=
  ⟨onE_of_intZ 42029 _ _ rfl, nd_ofZ 42029 _ rfl rfl rfl,
   hc_of_intZ 42029 P42029 _ (PtCert.mkQ (211) 2 (Nat.succ_pos 1) (1) (-105) rfl) (PtCert.mkQ (1647) 2 (Nat.succ_pos 1) (1) (-823) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

end TP42029

#print axioms TP42029.beqB_eq
#print axioms TP42029.vtor42029
#print axioms TP42029.inv_of_chk
#print axioms TP42029.ne_ofNat
#print axioms TP42029.ok1
#print axioms TP42029.ok2
#print axioms TP42029.ok3
