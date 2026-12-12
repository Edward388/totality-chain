/-
  bsd/TP160854.lean — T39 (goal G289f-4h-5e2/5e3): the image V of E_160854 (32 classes: three Rank3Cert points and E[2])
  and five translation points away from E[2] whose first coordinates span all 32 sign/prime classes, with their
  certificates (points and square roots from tools/g289f4h_tp.py, a computation tool; everything is rechecked here by rfl).
    beqB, beqL, beqCL, inV160854    V-membership by Boolean comparison (no decidability instances)
    vtor160854                       the classes of E[2] lie in V
    tp1 … tp5, ok1 … ok5           the translation points and AssembleN.TPok for each
  Lean 4 core plus bsd/AssembleN, bsd/Tor160854, bsd/PtCertZ.
-/
import bsd.AssembleN
import bsd.Tor160854
import bsd.PtCertZ

set_option maxRecDepth 100000

namespace TP160854
open DetChain LibRing LibRat LibInt QModel QCls SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN
  QModelZ TorGen Tor160854 AssembleN PtCertZ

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
  (⟨false, [false, false, false, false, true]⟩, ⟨false, [true, true, true, false, false]⟩),
  (⟨false, [false, false, false, true, false]⟩, ⟨false, [true, false, false, false, true]⟩),
  (⟨false, [false, false, false, true, true]⟩, ⟨false, [false, true, true, false, true]⟩),
  (⟨false, [false, true, true, false, false]⟩, ⟨false, [true, false, false, true, false]⟩),
  (⟨false, [false, true, true, false, true]⟩, ⟨false, [false, true, true, true, false]⟩),
  (⟨false, [false, true, true, true, false]⟩, ⟨false, [false, false, false, true, true]⟩),
  (⟨false, [false, true, true, true, true]⟩, ⟨false, [true, true, true, true, true]⟩),
  (⟨false, [true, false, false, false, false]⟩, ⟨false, [false, true, true, true, true]⟩),
  (⟨false, [true, false, false, false, true]⟩, ⟨false, [true, false, false, true, true]⟩),
  (⟨false, [true, false, false, true, false]⟩, ⟨false, [true, true, true, true, false]⟩),
  (⟨false, [true, false, false, true, true]⟩, ⟨false, [false, false, false, true, false]⟩),
  (⟨false, [true, true, true, false, false]⟩, ⟨false, [true, true, true, false, true]⟩),
  (⟨false, [true, true, true, false, true]⟩, ⟨false, [false, false, false, false, true]⟩),
  (⟨false, [true, true, true, true, false]⟩, ⟨false, [false, true, true, false, false]⟩),
  (⟨false, [true, true, true, true, true]⟩, ⟨false, [true, false, false, false, false]⟩),
  (⟨true, [false, false, false, false, false]⟩, ⟨true, [true, true, true, true, true]⟩),
  (⟨true, [false, false, false, false, true]⟩, ⟨true, [false, false, false, true, true]⟩),
  (⟨true, [false, false, false, true, false]⟩, ⟨true, [false, true, true, true, false]⟩),
  (⟨true, [false, false, false, true, true]⟩, ⟨true, [true, false, false, true, false]⟩),
  (⟨true, [false, true, true, false, false]⟩, ⟨true, [false, true, true, false, true]⟩),
  (⟨true, [false, true, true, false, true]⟩, ⟨true, [true, false, false, false, true]⟩),
  (⟨true, [false, true, true, true, false]⟩, ⟨true, [true, true, true, false, false]⟩),
  (⟨true, [false, true, true, true, true]⟩, ⟨true, [false, false, false, false, false]⟩),
  (⟨true, [true, false, false, false, false]⟩, ⟨true, [true, false, false, false, false]⟩),
  (⟨true, [true, false, false, false, true]⟩, ⟨true, [false, true, true, false, false]⟩),
  (⟨true, [true, false, false, true, false]⟩, ⟨true, [false, false, false, false, true]⟩),
  (⟨true, [true, false, false, true, true]⟩, ⟨true, [true, true, true, false, true]⟩),
  (⟨true, [true, true, true, false, false]⟩, ⟨true, [false, false, false, true, false]⟩),
  (⟨true, [true, true, true, false, true]⟩, ⟨true, [true, true, true, true, false]⟩),
  (⟨true, [true, true, true, true, false]⟩, ⟨true, [true, false, false, true, true]⟩),
  (⟨true, [true, true, true, true, true]⟩, ⟨true, [false, true, true, true, true]⟩)]

def inV160854 (β β' : CL) : Bool := Vlist.any (fun p => beqCL p.1 β && beqCL p.2 β')

theorem vtor160854 : ∀ s t : Bool, inV160854 (tcA P160854 td160854 s t) (tcB P160854 td160854 s t) = true
  | false, false => rfl
  | true, false => rfl
  | false, true => rfl
  | true, true => rfl

def invChk (c c' : CL) : Bool :=
  allCL 5 (fun β => allCL 5 (fun β' => beqB (inV160854 (cxor β c) (cxor β' c')) (inV160854 β β')))

theorem inv_of_chk (c c' : CL) (h : invChk c c' = true) :
    ∀ β β' : CL, WF P160854 β → WF P160854 β' → inV160854 (cxor β c) (cxor β' c') = inV160854 β β' := fun β β' w w' =>
  beqB_eq _ _ (allCL_app P160854 _ (allCL_app P160854 _ h β w) β' w')

theorem ne_ofNat (k : Nat) : Int.ofNat (k + 1) ≠ 0 := fun h => Nat.noConfusion (Int.ofNat.inj h)

-- point 1: x = -36822
def tp1 : TP := ⟨PtCert.mkQ (-36822) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (30046752) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨true, [true, true, true, false, false]⟩, ⟨true, [false, false, false, true, false]⟩⟩
theorem ok1 : TPok n160854 P160854 inV160854 tp1 :=
  ⟨onE_of_intZ 160854 _ _ rfl, nd_ofZ 160854 _ rfl rfl rfl,
   hc_of_intZ 160854 P160854 _ (PtCert.mkQ (19) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (102) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 2: x = -29963
def tp2 : TP := ⟨PtCert.mkQ (-29963) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (27356219) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨true, [false, false, false, false, true]⟩, ⟨true, [false, false, false, true, true]⟩⟩
theorem ok2 : TPok n160854 P160854 inV160854 tp2 :=
  ⟨onE_of_intZ 160854 _ _ rfl, nd_ofZ 160854 _ rfl rfl rfl,
   hc_of_intZ 160854 P160854 _ (PtCert.mkQ (19) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (11) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 3: x = 702678
def tp3 : TP := ⟨PtCert.mkQ (702678) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (573385248) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨false, [true, true, true, false, false]⟩, ⟨false, [true, true, true, false, true]⟩⟩
theorem ok3 : TPok n160854 P160854 inV160854 tp3 :=
  ⟨onE_of_intZ 160854 _ _ rfl, nd_ofZ 160854 _ rfl rfl rfl,
   hc_of_intZ 160854 P160854 _ (PtCert.mkQ (83) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (8) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 4: x = 234498
def tp4 : TP := ⟨PtCert.mkQ (234498) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (-82628568) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨false, [true, true, true, true, false]⟩, ⟨false, [false, true, true, false, false]⟩⟩
theorem ok4 : TPok n160854 P160854 inV160854 tp4 :=
  ⟨onE_of_intZ 160854 _ _ rfl, nd_ofZ 160854 _ rfl rfl rfl,
   hc_of_intZ 160854 P160854 _ (PtCert.mkQ (11) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (38) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 5: x = 61934604
def tp5 : TP := ⟨PtCert.mkQ (61934604) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (487414655100) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨false, [false, true, true, false, false]⟩, ⟨false, [true, false, false, true, false]⟩⟩
theorem ok5 : TPok n160854 P160854 inV160854 tp5 :=
  ⟨onE_of_intZ 160854 _ _ rfl, nd_ofZ 160854 _ rfl rfl rfl,
   hc_of_intZ 160854 P160854 _ (PtCert.mkQ (1102) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (1275) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

end TP160854

#print axioms TP160854.beqB_eq
#print axioms TP160854.vtor160854
#print axioms TP160854.inv_of_chk
#print axioms TP160854.ne_ofNat
#print axioms TP160854.ok1
#print axioms TP160854.ok2
#print axioms TP160854.ok3
#print axioms TP160854.ok4
#print axioms TP160854.ok5
