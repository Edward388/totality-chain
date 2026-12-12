/-
  bsd/TP113919.lean — T39 (goal G289f-4h-5e2/5e3): the image V of E_113919 (32 classes: three Rank3Cert points and E[2])
  and five translation points away from E[2] whose first coordinates span all 32 sign/prime classes, with their
  certificates (points and square roots from tools/g289f4h_tp.py, a computation tool; everything is rechecked here by rfl).
    beqB, beqL, beqCL, inV113919    V-membership by Boolean comparison (no decidability instances)
    vtor113919                       the classes of E[2] lie in V
    tp1 … tp5, ok1 … ok5           the translation points and AssembleN.TPok for each
  Lean 4 core plus bsd/AssembleN, bsd/Tor113919, bsd/PtCertZ.
-/
import bsd.AssembleN
import bsd.Tor113919
import bsd.PtCertZ

set_option maxRecDepth 100000

namespace TP113919
open DetChain LibRing LibRat LibInt QModel QCls SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN
  QModelZ TorGen Tor113919 AssembleN PtCertZ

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
  (⟨false, [false, false, false, false, false]⟩, ⟨false, [false, false, true, false, false]⟩),
  (⟨false, [false, false, false, false, true]⟩, ⟨false, [false, false, false, false, false]⟩),
  (⟨false, [false, false, false, false, true]⟩, ⟨false, [false, false, true, false, false]⟩),
  (⟨false, [false, false, false, true, false]⟩, ⟨false, [false, true, false, false, true]⟩),
  (⟨false, [false, false, false, true, false]⟩, ⟨false, [false, true, true, false, true]⟩),
  (⟨false, [false, false, false, true, true]⟩, ⟨false, [false, true, false, false, true]⟩),
  (⟨false, [false, false, false, true, true]⟩, ⟨false, [false, true, true, false, true]⟩),
  (⟨false, [false, true, true, false, false]⟩, ⟨false, [true, true, false, false, true]⟩),
  (⟨false, [false, true, true, false, false]⟩, ⟨false, [true, true, true, false, true]⟩),
  (⟨false, [false, true, true, false, true]⟩, ⟨false, [true, true, false, false, true]⟩),
  (⟨false, [false, true, true, false, true]⟩, ⟨false, [true, true, true, false, true]⟩),
  (⟨false, [false, true, true, true, false]⟩, ⟨false, [true, false, false, false, false]⟩),
  (⟨false, [false, true, true, true, false]⟩, ⟨false, [true, false, true, false, false]⟩),
  (⟨false, [false, true, true, true, true]⟩, ⟨false, [true, false, false, false, false]⟩),
  (⟨false, [false, true, true, true, true]⟩, ⟨false, [true, false, true, false, false]⟩),
  (⟨true, [false, false, false, false, false]⟩, ⟨true, [false, true, false, true, true]⟩),
  (⟨true, [false, false, false, false, false]⟩, ⟨true, [false, true, true, true, true]⟩),
  (⟨true, [false, false, false, false, true]⟩, ⟨true, [false, true, false, true, true]⟩),
  (⟨true, [false, false, false, false, true]⟩, ⟨true, [false, true, true, true, true]⟩),
  (⟨true, [false, false, false, true, false]⟩, ⟨true, [false, false, false, true, false]⟩),
  (⟨true, [false, false, false, true, false]⟩, ⟨true, [false, false, true, true, false]⟩),
  (⟨true, [false, false, false, true, true]⟩, ⟨true, [false, false, false, true, false]⟩),
  (⟨true, [false, false, false, true, true]⟩, ⟨true, [false, false, true, true, false]⟩),
  (⟨true, [false, true, true, false, false]⟩, ⟨true, [true, false, false, true, false]⟩),
  (⟨true, [false, true, true, false, false]⟩, ⟨true, [true, false, true, true, false]⟩),
  (⟨true, [false, true, true, false, true]⟩, ⟨true, [true, false, false, true, false]⟩),
  (⟨true, [false, true, true, false, true]⟩, ⟨true, [true, false, true, true, false]⟩),
  (⟨true, [false, true, true, true, false]⟩, ⟨true, [true, true, false, true, true]⟩),
  (⟨true, [false, true, true, true, false]⟩, ⟨true, [true, true, true, true, true]⟩),
  (⟨true, [false, true, true, true, true]⟩, ⟨true, [true, true, false, true, true]⟩),
  (⟨true, [false, true, true, true, true]⟩, ⟨true, [true, true, true, true, true]⟩)]

def inV113919 (β β' : CL) : Bool := Vlist.any (fun p => beqCL p.1 β && beqCL p.2 β')

theorem vtor113919 : ∀ s t : Bool, inV113919 (tcA P113919 td113919 s t) (tcB P113919 td113919 s t) = true
  | false, false => rfl
  | true, false => rfl
  | false, true => rfl
  | true, true => rfl

def invChk (c c' : CL) : Bool :=
  allCL 5 (fun β => allCL 5 (fun β' => beqB (inV113919 (cxor β c) (cxor β' c')) (inV113919 β β')))

theorem inv_of_chk (c c' : CL) (h : invChk c c' = true) :
    ∀ β β' : CL, WF P113919 β → WF P113919 β' → inV113919 (cxor β c) (cxor β' c') = inV113919 β β' := fun β β' w w' =>
  beqB_eq _ _ (allCL_app P113919 _ (allCL_app P113919 _ h β w) β' w')

theorem ne_ofNat (k : Nat) : Int.ofNat (k + 1) ≠ 0 := fun h => Nat.noConfusion (Int.ofNat.inj h)

-- point 1: x = -20631
def tp1 : TP := ⟨PtCert.mkQ (-20631) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (16092180) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨true, [false, true, true, false, false]⟩, ⟨true, [true, false, true, true, false]⟩⟩
theorem ok1 : TPok n113919 P113919 inV113919 tp1 :=
  ⟨onE_of_intZ 113919 _ _ rfl, nd_ofZ 113919 _ rfl rfl rfl,
   hc_of_intZ 113919 P113919 _ (PtCert.mkQ (23) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (15) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 2: x = 629031
def tp2 : TP := ⟨PtCert.mkQ (629031) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (490644180) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨false, [false, true, true, false, false]⟩, ⟨false, [true, true, false, false, true]⟩⟩
theorem ok2 : TPok n113919 P113919 inV113919 tp2 :=
  ⟨onE_of_intZ 113919 _ _ rfl, nd_ofZ 113919 _ rfl rfl rfl,
   hc_of_intZ 113919 P113919 _ (PtCert.mkQ (127) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (26) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 3: x = 657225/4
def tp3 : TP := ⟨PtCert.mkQ (657225) 4 (Nat.succ_pos 3) (1) (-164306) rfl, PtCert.mkQ (-383950845) 8 (Nat.succ_pos 7) (-3) (143981567) rfl, ⟨false, [false, false, false, true, true]⟩, ⟨false, [false, true, false, false, true]⟩⟩
theorem ok3 : TPok n113919 P113919 inV113919 tp3 :=
  ⟨onE_of_intZ 113919 _ _ rfl, nd_ofZ 113919 _ rfl rfl rfl,
   hc_of_intZ 113919 P113919 _ (PtCert.mkQ (15) 2 (Nat.succ_pos 1) (1) (-7) rfl) (PtCert.mkQ (23) 2 (Nat.succ_pos 1) (1) (-11) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 4: x = -3268967/36
def tp4 : TP := ⟨PtCert.mkQ (-3268967) 36 (Nat.succ_pos 35) (11) (-998851) rfl, PtCert.mkQ (4477470283) 216 (Nat.succ_pos 215) (91) (-1886341647) rfl, ⟨true, [false, false, false, true, false]⟩, ⟨true, [false, false, true, true, false]⟩⟩
theorem ok4 : TPok n113919 P113919 inV113919 tp4 :=
  ⟨onE_of_intZ 113919 _ _ rfl, nd_ofZ 113919 _ rfl rfl rfl,
   hc_of_intZ 113919 P113919 _ (PtCert.mkQ (377) 6 (Nat.succ_pos 5) (-1) (63) rfl) (PtCert.mkQ (157) 6 (Nat.succ_pos 5) (1) (-26) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

end TP113919

#print axioms TP113919.beqB_eq
#print axioms TP113919.vtor113919
#print axioms TP113919.inv_of_chk
#print axioms TP113919.ne_ofNat
#print axioms TP113919.ok1
#print axioms TP113919.ok2
#print axioms TP113919.ok3
#print axioms TP113919.ok4
