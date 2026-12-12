/-
  bsd/TP157591.lean — T39 (goal G289f-4h-5e2/5e3): the image V of E_157591 (32 classes: three Rank3Cert points and E[2])
  and five translation points away from E[2] whose first coordinates span all 32 sign/prime classes, with their
  certificates (points and square roots from tools/g289f4h_tp.py, a computation tool; everything is rechecked here by rfl).
    beqB, beqL, beqCL, inV157591    V-membership by Boolean comparison (no decidability instances)
    vtor157591                       the classes of E[2] lie in V
    tp1 … tp5, ok1 … ok5           the translation points and AssembleN.TPok for each
  Lean 4 core plus bsd/AssembleN, bsd/Tor157591, bsd/PtCertZ.
-/
import bsd.AssembleN
import bsd.Tor157591
import bsd.PtCertZ

set_option maxRecDepth 100000

namespace TP157591
open DetChain LibRing LibRat LibInt QModel QCls SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN
  QModelZ TorGen Tor157591 AssembleN PtCertZ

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

def inV157591 (β β' : CL) : Bool := Vlist.any (fun p => beqCL p.1 β && beqCL p.2 β')

theorem vtor157591 : ∀ s t : Bool, inV157591 (tcA P157591 td157591 s t) (tcB P157591 td157591 s t) = true
  | false, false => rfl
  | true, false => rfl
  | false, true => rfl
  | true, true => rfl

def invChk (c c' : CL) : Bool :=
  allCL 4 (fun β => allCL 4 (fun β' => beqB (inV157591 (cxor β c) (cxor β' c')) (inV157591 β β')))

theorem inv_of_chk (c c' : CL) (h : invChk c c' = true) :
    ∀ β β' : CL, WF P157591 β → WF P157591 β' → inV157591 (cxor β c) (cxor β' c') = inV157591 β β' := fun β β' w w' =>
  beqB_eq _ _ (allCL_app P157591 _ (allCL_app P157591 _ h β w) β' w')

theorem ne_ofNat (k : Nat) : Int.ofNat (k + 1) ≠ 0 := fun h => Nat.noConfusion (Int.ofNat.inj h)

-- point 1: x = -86903
def tp1 : TP := ⟨PtCert.mkQ (-86903) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (38754696) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨true, [false, false, true, false]⟩, ⟨true, [true, false, true, false]⟩⟩
theorem ok1 : TPok n157591 P157591 inV157591 tp1 :=
  ⟨onE_of_intZ 157591 _ _ rfl, nd_ofZ 157591 _ rfl rfl rfl,
   hc_of_intZ 157591 P157591 _ (PtCert.mkQ (43) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (51) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 2: x = 9697303
def tp2 : TP := ⟨PtCert.mkQ (9697303) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (30193891728) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨false, [false, true, false, false]⟩, ⟨false, [true, false, false, false]⟩⟩
theorem ok2 : TPok n157591 P157591 inV157591 tp2 :=
  ⟨onE_of_intZ 157591 _ _ rfl, nd_ofZ 157591 _ rfl rfl rfl,
   hc_of_intZ 157591 P157591 _ (PtCert.mkQ (1177) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (2184) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 3: x = 8721153/16
def tp3 : TP := ⟨PtCert.mkQ (8721153) 16 (Nat.succ_pos 15) (1) (-545072) rfl, PtCert.mkQ (-24655041537) 64 (Nat.succ_pos 63) (1) (-385235024) rfl, ⟨false, [false, true, false, true]⟩, ⟨false, [false, true, false, true]⟩⟩
theorem ok3 : TPok n157591 P157591 inV157591 tp3 :=
  ⟨onE_of_intZ 157591 _ _ rfl, nd_ofZ 157591 _ rfl rfl rfl,
   hc_of_intZ 157591 P157591 _ (PtCert.mkQ (51) 4 (Nat.succ_pos 3) (-1) (13) rfl) (PtCert.mkQ (43) 4 (Nat.succ_pos 3) (-1) (11) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 4: x = 528402623/1849
def tp4 : TP := ⟨PtCert.mkQ (528402623) 1849 (Nat.succ_pos 1848) (-290) (82875479) rfl, PtCert.mkQ (10132648698648) 79507 (Nat.succ_pos 79506) (-12841) (1636501716067) rfl, ⟨false, [false, false, true, false]⟩, ⟨false, [true, true, false, true]⟩⟩
theorem ok4 : TPok n157591 P157591 inV157591 tp4 :=
  ⟨onE_of_intZ 157591 _ _ rfl, nd_ofZ 157591 _ rfl rfl rfl,
   hc_of_intZ 157591 P157591 _ (PtCert.mkQ (3353) 43 (Nat.succ_pos 42) (-1) (78) rfl) (PtCert.mkQ (188) 43 (Nat.succ_pos 42) (-8) (35) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

end TP157591

#print axioms TP157591.beqB_eq
#print axioms TP157591.vtor157591
#print axioms TP157591.inv_of_chk
#print axioms TP157591.ne_ofNat
#print axioms TP157591.ok1
#print axioms TP157591.ok2
#print axioms TP157591.ok3
#print axioms TP157591.ok4
