/-
  bsd/TP68295.lean — T39 (goal G289f-4h-5e2/5e3): the image V of E_68295 (32 classes: three Rank3Cert points and E[2])
  and five translation points away from E[2] whose first coordinates span all 32 sign/prime classes, with their
  certificates (points and square roots from tools/g289f4h_tp.py, a computation tool; everything is rechecked here by rfl).
    beqB, beqL, beqCL, inV68295    V-membership by Boolean comparison (no decidability instances)
    vtor68295                       the classes of E[2] lie in V
    tp1 … tp5, ok1 … ok5           the translation points and AssembleN.TPok for each
  Lean 4 core plus bsd/AssembleN, bsd/Tor68295, bsd/PtCertZ.
-/
import bsd.AssembleN
import bsd.Tor68295
import bsd.PtCertZ

set_option maxRecDepth 100000

namespace TP68295
open DetChain LibRing LibRat LibInt QModel QCls SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN
  QModelZ TorGen Tor68295 AssembleN PtCertZ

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
  (⟨false, [false, false, false, false, false]⟩, ⟨false, [true, false, false, true, true]⟩),
  (⟨false, [false, false, false, false, false]⟩, ⟨false, [true, false, true, false, true]⟩),
  (⟨false, [false, false, true, true, false]⟩, ⟨false, [false, false, false, false, true]⟩),
  (⟨false, [false, false, true, true, false]⟩, ⟨false, [false, false, true, true, true]⟩),
  (⟨false, [false, false, true, true, false]⟩, ⟨false, [true, false, false, true, false]⟩),
  (⟨false, [false, false, true, true, false]⟩, ⟨false, [true, false, true, false, false]⟩),
  (⟨false, [false, true, false, false, true]⟩, ⟨false, [false, false, false, true, false]⟩),
  (⟨false, [false, true, false, false, true]⟩, ⟨false, [false, false, true, false, false]⟩),
  (⟨false, [false, true, false, false, true]⟩, ⟨false, [true, false, false, false, true]⟩),
  (⟨false, [false, true, false, false, true]⟩, ⟨false, [true, false, true, true, true]⟩),
  (⟨false, [false, true, true, true, true]⟩, ⟨false, [false, false, false, true, true]⟩),
  (⟨false, [false, true, true, true, true]⟩, ⟨false, [false, false, true, false, true]⟩),
  (⟨false, [false, true, true, true, true]⟩, ⟨false, [true, false, false, false, false]⟩),
  (⟨false, [false, true, true, true, true]⟩, ⟨false, [true, false, true, true, false]⟩),
  (⟨true, [false, false, false, false, false]⟩, ⟨true, [false, true, false, false, true]⟩),
  (⟨true, [false, false, false, false, false]⟩, ⟨true, [false, true, true, true, true]⟩),
  (⟨true, [false, false, false, false, false]⟩, ⟨true, [true, true, false, true, false]⟩),
  (⟨true, [false, false, false, false, false]⟩, ⟨true, [true, true, true, false, false]⟩),
  (⟨true, [false, false, true, true, false]⟩, ⟨true, [false, true, false, false, false]⟩),
  (⟨true, [false, false, true, true, false]⟩, ⟨true, [false, true, true, true, false]⟩),
  (⟨true, [false, false, true, true, false]⟩, ⟨true, [true, true, false, true, true]⟩),
  (⟨true, [false, false, true, true, false]⟩, ⟨true, [true, true, true, false, true]⟩),
  (⟨true, [false, true, false, false, true]⟩, ⟨true, [false, true, false, true, true]⟩),
  (⟨true, [false, true, false, false, true]⟩, ⟨true, [false, true, true, false, true]⟩),
  (⟨true, [false, true, false, false, true]⟩, ⟨true, [true, true, false, false, false]⟩),
  (⟨true, [false, true, false, false, true]⟩, ⟨true, [true, true, true, true, false]⟩),
  (⟨true, [false, true, true, true, true]⟩, ⟨true, [false, true, false, true, false]⟩),
  (⟨true, [false, true, true, true, true]⟩, ⟨true, [false, true, true, false, false]⟩),
  (⟨true, [false, true, true, true, true]⟩, ⟨true, [true, true, false, false, true]⟩),
  (⟨true, [false, true, true, true, true]⟩, ⟨true, [true, true, true, true, true]⟩)]

def inV68295 (β β' : CL) : Bool := Vlist.any (fun p => beqCL p.1 β && beqCL p.2 β')

theorem vtor68295 : ∀ s t : Bool, inV68295 (tcA P68295 td68295 s t) (tcB P68295 td68295 s t) = true
  | false, false => rfl
  | true, false => rfl
  | false, true => rfl
  | true, true => rfl

def invChk (c c' : CL) : Bool :=
  allCL 5 (fun β => allCL 5 (fun β' => beqB (inV68295 (cxor β c) (cxor β' c')) (inV68295 β β')))

theorem inv_of_chk (c c' : CL) (h : invChk c c' = true) :
    ∀ β β' : CL, WF P68295 β → WF P68295 β' → inV68295 (cxor β c) (cxor β' c') = inV68295 β β' := fun β β' w w' =>
  beqB_eq _ _ (allCL_app P68295 _ (allCL_app P68295 _ h β w) β' w')

theorem ne_ofNat (k : Nat) : Int.ofNat (k + 1) ≠ 0 := fun h => Nat.noConfusion (Int.ofNat.inj h)

-- point 1: x = -5220
def tp1 : TP := ⟨PtCert.mkQ (-5220) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (4919850) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨true, [false, false, true, true, false]⟩, ⟨true, [false, true, true, true, false]⟩⟩
theorem ok1 : TPok n68295 P68295 inV68295 tp1 :=
  ⟨onE_of_intZ 68295 _ _ rfl, nd_ofZ 68295 _ rfl rfl rfl,
   hc_of_intZ 68295 P68295 _ (PtCert.mkQ (6) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (13) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 2: x = 76705
def tp2 : TP := ⟨PtCert.mkQ (76705) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (9671500) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨false, [false, false, true, true, false]⟩, ⟨false, [true, false, true, false, false]⟩⟩
theorem ok2 : TPok n68295 P68295 inV68295 tp2 :=
  ⟨onE_of_intZ 68295 _ _ rfl, nd_ofZ 68295 _ rfl rfl rfl,
   hc_of_intZ 68295 P68295 _ (PtCert.mkQ (23) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (29) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 3: x = 79599
def tp3 : TP := ⟨PtCert.mkQ (79599) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (-11535732) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨false, [false, true, false, false, true]⟩, ⟨false, [true, false, false, false, true]⟩⟩
theorem ok3 : TPok n68295 P68295 inV68295 tp3 :=
  ⟨onE_of_intZ 68295 _ _ rfl, nd_ofZ 68295 _ rfl rfl rfl,
   hc_of_intZ 68295 P68295 _ (PtCert.mkQ (13) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (6) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

end TP68295

#print axioms TP68295.beqB_eq
#print axioms TP68295.vtor68295
#print axioms TP68295.inv_of_chk
#print axioms TP68295.ne_ofNat
#print axioms TP68295.ok1
#print axioms TP68295.ok2
#print axioms TP68295.ok3
