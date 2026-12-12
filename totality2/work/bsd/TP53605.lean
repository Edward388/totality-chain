/-
  bsd/TP53605.lean — T39 (goal G289f-4h-5e2/5e3): the image V of E_53605 (32 classes: three Rank3Cert points and E[2])
  and five translation points away from E[2] whose first coordinates span all 32 sign/prime classes, with their
  certificates (points and square roots from tools/g289f4h_tp.py, a computation tool; everything is rechecked here by rfl).
    beqB, beqL, beqCL, inV53605    V-membership by Boolean comparison (no decidability instances)
    vtor53605                       the classes of E[2] lie in V
    tp1 … tp5, ok1 … ok5           the translation points and AssembleN.TPok for each
  Lean 4 core plus bsd/AssembleN, bsd/Tor53605, bsd/PtCertZ.
-/
import bsd.AssembleN
import bsd.Tor53605
import bsd.PtCertZ

set_option maxRecDepth 100000

namespace TP53605
open DetChain LibRing LibRat LibInt QModel QCls SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN
  QModelZ TorGen Tor53605 AssembleN PtCertZ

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
  (⟨false, [false, false, false, false]⟩, ⟨false, [false, true, false, false]⟩),
  (⟨false, [false, false, false, true]⟩, ⟨false, [false, false, false, true]⟩),
  (⟨false, [false, false, false, true]⟩, ⟨false, [false, true, false, true]⟩),
  (⟨false, [false, false, true, false]⟩, ⟨false, [false, false, false, true]⟩),
  (⟨false, [false, false, true, false]⟩, ⟨false, [false, true, false, true]⟩),
  (⟨false, [false, false, true, true]⟩, ⟨false, [false, false, false, false]⟩),
  (⟨false, [false, false, true, true]⟩, ⟨false, [false, true, false, false]⟩),
  (⟨false, [false, true, false, false]⟩, ⟨false, [true, false, false, false]⟩),
  (⟨false, [false, true, false, false]⟩, ⟨false, [true, true, false, false]⟩),
  (⟨false, [false, true, false, true]⟩, ⟨false, [true, false, false, true]⟩),
  (⟨false, [false, true, false, true]⟩, ⟨false, [true, true, false, true]⟩),
  (⟨false, [false, true, true, false]⟩, ⟨false, [true, false, false, true]⟩),
  (⟨false, [false, true, true, false]⟩, ⟨false, [true, true, false, true]⟩),
  (⟨false, [false, true, true, true]⟩, ⟨false, [true, false, false, false]⟩),
  (⟨false, [false, true, true, true]⟩, ⟨false, [true, true, false, false]⟩),
  (⟨true, [false, false, false, false]⟩, ⟨true, [false, false, true, true]⟩),
  (⟨true, [false, false, false, false]⟩, ⟨true, [false, true, true, true]⟩),
  (⟨true, [false, false, false, true]⟩, ⟨true, [false, false, true, false]⟩),
  (⟨true, [false, false, false, true]⟩, ⟨true, [false, true, true, false]⟩),
  (⟨true, [false, false, true, false]⟩, ⟨true, [false, false, true, false]⟩),
  (⟨true, [false, false, true, false]⟩, ⟨true, [false, true, true, false]⟩),
  (⟨true, [false, false, true, true]⟩, ⟨true, [false, false, true, true]⟩),
  (⟨true, [false, false, true, true]⟩, ⟨true, [false, true, true, true]⟩),
  (⟨true, [false, true, false, false]⟩, ⟨true, [true, false, true, true]⟩),
  (⟨true, [false, true, false, false]⟩, ⟨true, [true, true, true, true]⟩),
  (⟨true, [false, true, false, true]⟩, ⟨true, [true, false, true, false]⟩),
  (⟨true, [false, true, false, true]⟩, ⟨true, [true, true, true, false]⟩),
  (⟨true, [false, true, true, false]⟩, ⟨true, [true, false, true, false]⟩),
  (⟨true, [false, true, true, false]⟩, ⟨true, [true, true, true, false]⟩),
  (⟨true, [false, true, true, true]⟩, ⟨true, [true, false, true, true]⟩),
  (⟨true, [false, true, true, true]⟩, ⟨true, [true, true, true, true]⟩)]

def inV53605 (β β' : CL) : Bool := Vlist.any (fun p => beqCL p.1 β && beqCL p.2 β')

theorem vtor53605 : ∀ s t : Bool, inV53605 (tcA P53605 td53605 s t) (tcB P53605 td53605 s t) = true
  | false, false => rfl
  | true, false => rfl
  | false, true => rfl
  | true, true => rfl

def invChk (c c' : CL) : Bool :=
  allCL 4 (fun β => allCL 4 (fun β' => beqB (inV53605 (cxor β c) (cxor β' c')) (inV53605 β β')))

theorem inv_of_chk (c c' : CL) (h : invChk c c' = true) :
    ∀ β β' : CL, WF P53605 β → WF P53605 β' → inV53605 (cxor β c) (cxor β' c') = inV53605 β β' := fun β β' w w' =>
  beqB_eq _ _ (allCL_app P53605 _ (allCL_app P53605 _ h β w) β' w')

theorem ne_ofNat (k : Nat) : Int.ofNat (k + 1) ≠ 0 := fun h => Nat.noConfusion (Int.ofNat.inj h)

-- point 1: x = 60400
def tp1 : TP := ⟨PtCert.mkQ (60400) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (6840300) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨false, [false, false, false, true]⟩, ⟨false, [false, true, false, true]⟩⟩
theorem ok1 : TPok n53605 P53605 inV53605 tp1 :=
  ⟨onE_of_intZ 53605 _ _ rfl, nd_ofZ 53605 _ rfl rfl rfl,
   hc_of_intZ 53605 P53605 _ (PtCert.mkQ (20) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (3) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 2: x = -3195
def tp2 : TP := ⟨PtCert.mkQ (-3195) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (-3024600) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨true, [false, true, true, false]⟩, ⟨true, [true, false, true, false]⟩⟩
theorem ok2 : TPok n53605 P53605 inV53605 tp2 :=
  ⟨onE_of_intZ 53605 _ _ rfl, nd_ofZ 53605 _ rfl rfl rfl,
   hc_of_intZ 53605 P53605 _ (PtCert.mkQ (3) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (20) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 3: x = 680805
def tp3 : TP := ⟨PtCert.mkQ (680805) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (559994400) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨false, [false, true, false, false]⟩, ⟨false, [true, false, false, false]⟩⟩
theorem ok3 : TPok n53605 P53605 inV53605 tp3 :=
  ⟨onE_of_intZ 53605 _ _ rfl, nd_ofZ 53605 _ rfl rfl rfl,
   hc_of_intZ 53605 P53605 _ (PtCert.mkQ (369) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (560) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 4: x = -761191/16
def tp4 : TP := ⟨PtCert.mkQ (-761191) 16 (Nat.succ_pos 15) (7) (-333021) rfl, PtCert.mkQ (344819523) 64 (Nat.succ_pos 63) (-21) (113143906) rfl, ⟨true, [false, false, false, true]⟩, ⟨true, [false, false, true, false]⟩⟩
theorem ok4 : TPok n53605 P53605 inV53605 tp4 :=
  ⟨onE_of_intZ 53605 _ _ rfl, nd_ofZ 53605 _ rfl rfl rfl,
   hc_of_intZ 53605 P53605 _ (PtCert.mkQ (71) 4 (Nat.succ_pos 3) (-1) (18) rfl) (PtCert.mkQ (151) 4 (Nat.succ_pos 3) (-1) (38) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

end TP53605

#print axioms TP53605.beqB_eq
#print axioms TP53605.vtor53605
#print axioms TP53605.inv_of_chk
#print axioms TP53605.ne_ofNat
#print axioms TP53605.ok1
#print axioms TP53605.ok2
#print axioms TP53605.ok3
#print axioms TP53605.ok4
