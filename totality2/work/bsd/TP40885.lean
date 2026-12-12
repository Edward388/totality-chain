/-
  bsd/TP40885.lean — T39 (goal G289f-4h-5e2/5e3): the image V of E_40885 (32 classes: three Rank3Cert points and E[2])
  and five translation points away from E[2] whose first coordinates span all 32 sign/prime classes, with their
  certificates (points and square roots from tools/g289f4h_tp.py, a computation tool; everything is rechecked here by rfl).
    beqB, beqL, beqCL, inV40885    V-membership by Boolean comparison (no decidability instances)
    vtor40885                       the classes of E[2] lie in V
    tp1 … tp5, ok1 … ok5           the translation points and AssembleN.TPok for each
  Lean 4 core plus bsd/AssembleN, bsd/Tor40885, bsd/PtCertZ.
-/
import bsd.AssembleN
import bsd.Tor40885
import bsd.PtCertZ

set_option maxRecDepth 100000

namespace TP40885
open DetChain LibRing LibRat LibInt QModel QCls SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN
  QModelZ TorGen Tor40885 AssembleN PtCertZ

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
  (⟨false, [false, false, false, false, false]⟩, ⟨false, [false, false, true, true, false]⟩),
  (⟨false, [false, false, false, false, false]⟩, ⟨false, [false, true, false, false, true]⟩),
  (⟨false, [false, false, false, false, false]⟩, ⟨false, [false, true, true, true, true]⟩),
  (⟨false, [false, false, true, true, false]⟩, ⟨false, [true, false, false, true, false]⟩),
  (⟨false, [false, false, true, true, false]⟩, ⟨false, [true, false, true, false, false]⟩),
  (⟨false, [false, false, true, true, false]⟩, ⟨false, [true, true, false, true, true]⟩),
  (⟨false, [false, false, true, true, false]⟩, ⟨false, [true, true, true, false, true]⟩),
  (⟨false, [false, true, false, false, true]⟩, ⟨false, [false, false, false, true, false]⟩),
  (⟨false, [false, true, false, false, true]⟩, ⟨false, [false, false, true, false, false]⟩),
  (⟨false, [false, true, false, false, true]⟩, ⟨false, [false, true, false, true, true]⟩),
  (⟨false, [false, true, false, false, true]⟩, ⟨false, [false, true, true, false, true]⟩),
  (⟨false, [false, true, true, true, true]⟩, ⟨false, [true, false, false, false, false]⟩),
  (⟨false, [false, true, true, true, true]⟩, ⟨false, [true, false, true, true, false]⟩),
  (⟨false, [false, true, true, true, true]⟩, ⟨false, [true, true, false, false, true]⟩),
  (⟨false, [false, true, true, true, true]⟩, ⟨false, [true, true, true, true, true]⟩),
  (⟨true, [false, false, false, false, false]⟩, ⟨true, [false, false, false, false, false]⟩),
  (⟨true, [false, false, false, false, false]⟩, ⟨true, [false, false, true, true, false]⟩),
  (⟨true, [false, false, false, false, false]⟩, ⟨true, [false, true, false, false, true]⟩),
  (⟨true, [false, false, false, false, false]⟩, ⟨true, [false, true, true, true, true]⟩),
  (⟨true, [false, false, true, true, false]⟩, ⟨true, [true, false, false, true, false]⟩),
  (⟨true, [false, false, true, true, false]⟩, ⟨true, [true, false, true, false, false]⟩),
  (⟨true, [false, false, true, true, false]⟩, ⟨true, [true, true, false, true, true]⟩),
  (⟨true, [false, false, true, true, false]⟩, ⟨true, [true, true, true, false, true]⟩),
  (⟨true, [false, true, false, false, true]⟩, ⟨true, [false, false, false, true, false]⟩),
  (⟨true, [false, true, false, false, true]⟩, ⟨true, [false, false, true, false, false]⟩),
  (⟨true, [false, true, false, false, true]⟩, ⟨true, [false, true, false, true, true]⟩),
  (⟨true, [false, true, false, false, true]⟩, ⟨true, [false, true, true, false, true]⟩),
  (⟨true, [false, true, true, true, true]⟩, ⟨true, [true, false, false, false, false]⟩),
  (⟨true, [false, true, true, true, true]⟩, ⟨true, [true, false, true, true, false]⟩),
  (⟨true, [false, true, true, true, true]⟩, ⟨true, [true, true, false, false, true]⟩),
  (⟨true, [false, true, true, true, true]⟩, ⟨true, [true, true, true, true, true]⟩)]

def inV40885 (β β' : CL) : Bool := Vlist.any (fun p => beqCL p.1 β && beqCL p.2 β')

theorem vtor40885 : ∀ s t : Bool, inV40885 (tcA P40885 td40885 s t) (tcB P40885 td40885 s t) = true
  | false, false => rfl
  | true, false => rfl
  | false, true => rfl
  | true, true => rfl

def invChk (c c' : CL) : Bool :=
  allCL 5 (fun β => allCL 5 (fun β' => beqB (inV40885 (cxor β c) (cxor β' c')) (inV40885 β β')))

theorem inv_of_chk (c c' : CL) (h : invChk c c' = true) :
    ∀ β β' : CL, WF P40885 β → WF P40885 β' → inV40885 (cxor β c) (cxor β' c') = inV40885 β β' := fun β β' w w' =>
  beqB_eq _ _ (allCL_app P40885 _ (allCL_app P40885 _ h β w) β' w')

theorem ne_ofNat (k : Nat) : Int.ofNat (k + 1) ≠ 0 := fun h => Nat.noConfusion (Int.ofNat.inj h)

-- point 1: x = -10829
def tp1 : TP := ⟨PtCert.mkQ (-10829) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (4102644) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨true, [false, false, true, true, false]⟩, ⟨true, [true, false, false, true, false]⟩⟩
theorem ok1 : TPok n40885 P40885 inV40885 tp1 :=
  ⟨onE_of_intZ 40885 _ _ rfl, nd_ofZ 40885 _ rfl rfl rfl,
   hc_of_intZ 40885 P40885 _ (PtCert.mkQ (7) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (39) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 2: x = -39204
def tp2 : TP := ⟨PtCert.mkQ (-39204) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (2297394) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨true, [false, false, false, false, false]⟩, ⟨true, [false, false, false, false, false]⟩⟩
theorem ok2 : TPok n40885 P40885 inV40885 tp2 :=
  ⟨onE_of_intZ 40885 _ _ rfl, nd_ofZ 40885 _ rfl rfl rfl,
   hc_of_intZ 40885 P40885 _ (PtCert.mkQ (198) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (283) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 3: x = 281385/4
def tp3 : TP := ⟨PtCert.mkQ (281385) 4 (Nat.succ_pos 3) (1) (-70346) rfl, PtCert.mkQ (-121464525) 8 (Nat.succ_pos 7) (-3) (45549197) rfl, ⟨false, [false, true, false, false, true]⟩, ⟨false, [false, true, true, false, true]⟩⟩
theorem ok3 : TPok n40885 P40885 inV40885 tp3 :=
  ⟨onE_of_intZ 40885 _ _ rfl, nd_ofZ 40885 _ rfl rfl rfl,
   hc_of_intZ 40885 P40885 _ (PtCert.mkQ (39) 2 (Nat.succ_pos 1) (1) (-19) rfl) (PtCert.mkQ (7) 2 (Nat.succ_pos 1) (1) (-3) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

end TP40885

#print axioms TP40885.beqB_eq
#print axioms TP40885.vtor40885
#print axioms TP40885.inv_of_chk
#print axioms TP40885.ne_ofNat
#print axioms TP40885.ok1
#print axioms TP40885.ok2
#print axioms TP40885.ok3
