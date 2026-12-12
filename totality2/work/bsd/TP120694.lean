/-
  bsd/TP120694.lean — T39 (goal G289f-4h-5e2/5e3): the image V of E_120694 (32 classes: three Rank3Cert points and E[2])
  and five translation points away from E[2] whose first coordinates span all 32 sign/prime classes, with their
  certificates (points and square roots from tools/g289f4h_tp.py, a computation tool; everything is rechecked here by rfl).
    beqB, beqL, beqCL, inV120694    V-membership by Boolean comparison (no decidability instances)
    vtor120694                       the classes of E[2] lie in V
    tp1 … tp5, ok1 … ok5           the translation points and AssembleN.TPok for each
  Lean 4 core plus bsd/AssembleN, bsd/Tor120694, bsd/PtCertZ.
-/
import bsd.AssembleN
import bsd.Tor120694
import bsd.PtCertZ

set_option maxRecDepth 100000

namespace TP120694
open DetChain LibRing LibRat LibInt QModel QCls SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN
  QModelZ TorGen Tor120694 AssembleN PtCertZ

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
  (⟨false, [false, true, false, false]⟩, ⟨false, [true, false, true, false]⟩),
  (⟨false, [false, true, false, false]⟩, ⟨false, [true, false, true, true]⟩),
  (⟨false, [false, true, false, true]⟩, ⟨false, [true, false, true, false]⟩),
  (⟨false, [false, true, false, true]⟩, ⟨false, [true, false, true, true]⟩),
  (⟨false, [true, false, true, false]⟩, ⟨false, [false, false, true, false]⟩),
  (⟨false, [true, false, true, false]⟩, ⟨false, [false, false, true, true]⟩),
  (⟨false, [true, false, true, true]⟩, ⟨false, [false, false, true, false]⟩),
  (⟨false, [true, false, true, true]⟩, ⟨false, [false, false, true, true]⟩),
  (⟨false, [true, true, true, false]⟩, ⟨false, [true, false, false, false]⟩),
  (⟨false, [true, true, true, false]⟩, ⟨false, [true, false, false, true]⟩),
  (⟨false, [true, true, true, true]⟩, ⟨false, [true, false, false, false]⟩),
  (⟨false, [true, true, true, true]⟩, ⟨false, [true, false, false, true]⟩),
  (⟨true, [false, false, false, false]⟩, ⟨true, [true, true, true, false]⟩),
  (⟨true, [false, false, false, false]⟩, ⟨true, [true, true, true, true]⟩),
  (⟨true, [false, false, false, true]⟩, ⟨true, [true, true, true, false]⟩),
  (⟨true, [false, false, false, true]⟩, ⟨true, [true, true, true, true]⟩),
  (⟨true, [false, true, false, false]⟩, ⟨true, [false, true, false, false]⟩),
  (⟨true, [false, true, false, false]⟩, ⟨true, [false, true, false, true]⟩),
  (⟨true, [false, true, false, true]⟩, ⟨true, [false, true, false, false]⟩),
  (⟨true, [false, true, false, true]⟩, ⟨true, [false, true, false, true]⟩),
  (⟨true, [true, false, true, false]⟩, ⟨true, [true, true, false, false]⟩),
  (⟨true, [true, false, true, false]⟩, ⟨true, [true, true, false, true]⟩),
  (⟨true, [true, false, true, true]⟩, ⟨true, [true, true, false, false]⟩),
  (⟨true, [true, false, true, true]⟩, ⟨true, [true, true, false, true]⟩),
  (⟨true, [true, true, true, false]⟩, ⟨true, [false, true, true, false]⟩),
  (⟨true, [true, true, true, false]⟩, ⟨true, [false, true, true, true]⟩),
  (⟨true, [true, true, true, true]⟩, ⟨true, [false, true, true, false]⟩),
  (⟨true, [true, true, true, true]⟩, ⟨true, [false, true, true, true]⟩)]

def inV120694 (β β' : CL) : Bool := Vlist.any (fun p => beqCL p.1 β && beqCL p.2 β')

theorem vtor120694 : ∀ s t : Bool, inV120694 (tcA P120694 td120694 s t) (tcB P120694 td120694 s t) = true
  | false, false => rfl
  | true, false => rfl
  | false, true => rfl
  | true, true => rfl

def invChk (c c' : CL) : Bool :=
  allCL 4 (fun β => allCL 4 (fun β' => beqB (inV120694 (cxor β c) (cxor β' c')) (inV120694 β β')))

theorem inv_of_chk (c c' : CL) (h : invChk c c' = true) :
    ∀ β β' : CL, WF P120694 β → WF P120694 β' → inV120694 (cxor β c) (cxor β' c') = inV120694 β β' := fun β β' w w' =>
  beqB_eq _ _ (allCL_app P120694 _ (allCL_app P120694 _ h β w) β' w')

theorem ne_ofNat (k : Nat) : Int.ofNat (k + 1) ≠ 0 := fun h => Nat.noConfusion (Int.ofNat.inj h)

-- point 1: x = 153328
def tp1 : TP := ⟨PtCert.mkQ (153328) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (37028712) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨false, [false, true, false, false]⟩, ⟨false, [true, false, true, false]⟩⟩
theorem ok1 : TPok n120694 P120694 inV120694 tp1 :=
  ⟨onE_of_intZ 120694 _ _ rfl, nd_ofZ 120694 _ rfl rfl rfl,
   hc_of_intZ 120694 P120694 _ (PtCert.mkQ (148) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (21) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 2: x = -176967/4
def tp2 : TP := ⟨PtCert.mkQ (-176967) 4 (Nat.succ_pos 3) (-1) (44242) rfl, PtCert.mkQ (188955123) 8 (Nat.succ_pos 7) (3) (-70858171) rfl, ⟨true, [false, true, false, false]⟩, ⟨true, [false, true, false, false]⟩⟩
theorem ok2 : TPok n120694 P120694 inV120694 tp2 :=
  ⟨onE_of_intZ 120694 _ _ rfl, nd_ofZ 120694 _ rfl rfl rfl,
   hc_of_intZ 120694 P120694 _ (PtCert.mkQ (159) 2 (Nat.succ_pos 1) (1) (-79) rfl) (PtCert.mkQ (307) 2 (Nat.succ_pos 1) (1) (-153) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 3: x = 9121018/9
def tp3 : TP := ⟨PtCert.mkQ (9121018) 9 (Nat.succ_pos 8) (-2) (2026893) rfl, PtCert.mkQ (-27350363888) 27 (Nat.succ_pos 26) (-10) (10129764403) rfl, ⟨false, [true, false, true, true]⟩, ⟨false, [false, false, true, false]⟩⟩
theorem ok3 : TPok n120694 P120694 inV120694 tp3 :=
  ⟨onE_of_intZ 120694 _ _ rfl, nd_ofZ 120694 _ rfl rfl rfl,
   hc_of_intZ 120694 P120694 _ (PtCert.mkQ (23) 3 (Nat.succ_pos 2) (-1) (8) rfl) (PtCert.mkQ (466) 3 (Nat.succ_pos 2) (1) (-155) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 4: x = -62678/9409
def tp4 : TP := ⟨PtCert.mkQ (-62678) 9409 (Nat.succ_pos 9408) (1740) (-11591) rfl, PtCert.mkQ (284306450736) 912673 (Nat.succ_pos 912672) (-391913) (122084683153) rfl, ⟨true, [true, true, true, false]⟩, ⟨true, [false, true, true, false]⟩⟩
theorem ok4 : TPok n120694 P120694 inV120694 tp4 :=
  ⟨onE_of_intZ 120694 _ _ rfl, nd_ofZ 120694 _ rfl rfl rfl,
   hc_of_intZ 120694 P120694 _ (PtCert.mkQ (11) 97 (Nat.succ_pos 96) (-44) (5) rfl) (PtCert.mkQ (2094) 97 (Nat.succ_pos 96) (-17) (367) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

end TP120694

#print axioms TP120694.beqB_eq
#print axioms TP120694.vtor120694
#print axioms TP120694.inv_of_chk
#print axioms TP120694.ne_ofNat
#print axioms TP120694.ok1
#print axioms TP120694.ok2
#print axioms TP120694.ok3
#print axioms TP120694.ok4
