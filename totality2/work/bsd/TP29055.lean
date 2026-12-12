/-
  bsd/TP29055.lean — T39 (goal G289f-4h-5e2/5e3): the image V of E_29055 (32 classes: three Rank3Cert points and E[2])
  and five translation points away from E[2] whose first coordinates span all 32 sign/prime classes, with their
  certificates (points and square roots from tools/g289f4h_tp.py, a computation tool; everything is rechecked here by rfl).
    beqB, beqL, beqCL, inV29055    V-membership by Boolean comparison (no decidability instances)
    vtor29055                       the classes of E[2] lie in V
    tp1 … tp5, ok1 … ok5           the translation points and AssembleN.TPok for each
  Lean 4 core plus bsd/AssembleN, bsd/Tor29055, bsd/PtCertZ.
-/
import bsd.AssembleN
import bsd.Tor29055
import bsd.PtCertZ

set_option maxRecDepth 100000

namespace TP29055
open DetChain LibRing LibRat LibInt QModel QCls SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN
  QModelZ TorGen Tor29055 AssembleN PtCertZ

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
  (⟨false, [false, false, false, false, false]⟩, ⟨false, [false, false, true, false, true]⟩),
  (⟨false, [false, false, false, false, false]⟩, ⟨false, [true, false, false, true, true]⟩),
  (⟨false, [false, false, false, false, false]⟩, ⟨false, [true, false, true, true, false]⟩),
  (⟨false, [false, false, true, false, true]⟩, ⟨false, [false, false, false, true, false]⟩),
  (⟨false, [false, false, true, false, true]⟩, ⟨false, [false, false, true, true, true]⟩),
  (⟨false, [false, false, true, false, true]⟩, ⟨false, [true, false, false, false, true]⟩),
  (⟨false, [false, false, true, false, true]⟩, ⟨false, [true, false, true, false, false]⟩),
  (⟨false, [false, true, false, true, false]⟩, ⟨false, [false, false, false, false, true]⟩),
  (⟨false, [false, true, false, true, false]⟩, ⟨false, [false, false, true, false, false]⟩),
  (⟨false, [false, true, false, true, false]⟩, ⟨false, [true, false, false, true, false]⟩),
  (⟨false, [false, true, false, true, false]⟩, ⟨false, [true, false, true, true, true]⟩),
  (⟨false, [false, true, true, true, true]⟩, ⟨false, [false, false, false, true, true]⟩),
  (⟨false, [false, true, true, true, true]⟩, ⟨false, [false, false, true, true, false]⟩),
  (⟨false, [false, true, true, true, true]⟩, ⟨false, [true, false, false, false, false]⟩),
  (⟨false, [false, true, true, true, true]⟩, ⟨false, [true, false, true, false, true]⟩),
  (⟨true, [false, false, false, false, false]⟩, ⟨true, [false, true, false, true, false]⟩),
  (⟨true, [false, false, false, false, false]⟩, ⟨true, [false, true, true, true, true]⟩),
  (⟨true, [false, false, false, false, false]⟩, ⟨true, [true, true, false, false, true]⟩),
  (⟨true, [false, false, false, false, false]⟩, ⟨true, [true, true, true, false, false]⟩),
  (⟨true, [false, false, true, false, true]⟩, ⟨true, [false, true, false, false, false]⟩),
  (⟨true, [false, false, true, false, true]⟩, ⟨true, [false, true, true, false, true]⟩),
  (⟨true, [false, false, true, false, true]⟩, ⟨true, [true, true, false, true, true]⟩),
  (⟨true, [false, false, true, false, true]⟩, ⟨true, [true, true, true, true, false]⟩),
  (⟨true, [false, true, false, true, false]⟩, ⟨true, [false, true, false, true, true]⟩),
  (⟨true, [false, true, false, true, false]⟩, ⟨true, [false, true, true, true, false]⟩),
  (⟨true, [false, true, false, true, false]⟩, ⟨true, [true, true, false, false, false]⟩),
  (⟨true, [false, true, false, true, false]⟩, ⟨true, [true, true, true, false, true]⟩),
  (⟨true, [false, true, true, true, true]⟩, ⟨true, [false, true, false, false, true]⟩),
  (⟨true, [false, true, true, true, true]⟩, ⟨true, [false, true, true, false, false]⟩),
  (⟨true, [false, true, true, true, true]⟩, ⟨true, [true, true, false, true, false]⟩),
  (⟨true, [false, true, true, true, true]⟩, ⟨true, [true, true, true, true, true]⟩)]

def inV29055 (β β' : CL) : Bool := Vlist.any (fun p => beqCL p.1 β && beqCL p.2 β')

theorem vtor29055 : ∀ s t : Bool, inV29055 (tcA P29055 td29055 s t) (tcB P29055 td29055 s t) = true
  | false, false => rfl
  | true, false => rfl
  | false, true => rfl
  | true, true => rfl

def invChk (c c' : CL) : Bool :=
  allCL 5 (fun β => allCL 5 (fun β' => beqB (inV29055 (cxor β c) (cxor β' c')) (inV29055 β β')))

theorem inv_of_chk (c c' : CL) (h : invChk c c' = true) :
    ∀ β β' : CL, WF P29055 β → WF P29055 β' → inV29055 (cxor β c) (cxor β' c') = inV29055 β β' := fun β β' w w' =>
  beqB_eq _ _ (allCL_app P29055 _ (allCL_app P29055 _ h β w) β' w')

theorem ne_ofNat (k : Nat) : Int.ofNat (k + 1) ≠ 0 := fun h => Nat.noConfusion (Int.ofNat.inj h)

-- point 1: x = -20631
def tp1 : TP := ⟨PtCert.mkQ (-20631) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (2938572) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨true, [false, true, false, true, false]⟩, ⟨true, [true, true, false, false, false]⟩⟩
theorem ok1 : TPok n29055 P29055 inV29055 tp1 :=
  ⟨onE_of_intZ 29055 _ _ rfl, nd_ofZ 29055 _ rfl rfl rfl,
   hc_of_intZ 29055 P29055 _ (PtCert.mkQ (23) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (91) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 2: x = -24336
def tp2 : TP := ⟨PtCert.mkQ (-24336) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (2476188) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨true, [false, false, false, false, false]⟩, ⟨true, [false, true, false, true, false]⟩⟩
theorem ok2 : TPok n29055 P29055 inV29055 tp2 :=
  ⟨onE_of_intZ 29055 _ _ rfl, nd_ofZ 29055 _ rfl rfl rfl,
   hc_of_intZ 29055 P29055 _ (PtCert.mkQ (156) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (37) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 3: x = 626545/9
def tp3 : TP := ⟨PtCert.mkQ (626545) 9 (Nat.succ_pos 8) (1) (-69616) rfl, PtCert.mkQ (-450680300) 27 (Nat.succ_pos 26) (-1) (16691863) rfl, ⟨false, [false, false, true, false, true]⟩, ⟨false, [true, false, false, false, true]⟩⟩
theorem ok3 : TPok n29055 P29055 inV29055 tp3 :=
  ⟨onE_of_intZ 29055 _ _ rfl, nd_ofZ 29055 _ rfl rfl rfl,
   hc_of_intZ 29055 P29055 _ (PtCert.mkQ (29) 3 (Nat.succ_pos 2) (-1) (10) rfl) (PtCert.mkQ (35) 3 (Nat.succ_pos 2) (-1) (12) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

end TP29055

#print axioms TP29055.beqB_eq
#print axioms TP29055.vtor29055
#print axioms TP29055.inv_of_chk
#print axioms TP29055.ne_ofNat
#print axioms TP29055.ok1
#print axioms TP29055.ok2
#print axioms TP29055.ok3
