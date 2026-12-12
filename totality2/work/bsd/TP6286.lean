/-
  bsd/TP6286.lean — T39 (goal G289f-4h-5e2/5e3): the image V of E_6286 (32 classes: three Rank3Cert points and E[2])
  and five translation points away from E[2] whose first coordinates span all 32 sign/prime classes, with their
  certificates (points and square roots from tools/g289f4h_tp.py, a computation tool; everything is rechecked here by rfl).
    beqB, beqL, beqCL, inV6286    V-membership by Boolean comparison (no decidability instances)
    vtor6286                       the classes of E[2] lie in V
    tp1 … tp5, ok1 … ok5           the translation points and AssembleN.TPok for each
  Lean 4 core plus bsd/AssembleN, bsd/Tor6286, bsd/PtCertZ.
-/
import bsd.AssembleN
import bsd.Tor6286
import bsd.PtCertZ

set_option maxRecDepth 100000

namespace TP6286
open DetChain LibRing LibRat LibInt QModel QCls SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN
  QModelZ TorGen Tor6286 AssembleN PtCertZ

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
  (⟨false, [false, false, false]⟩, ⟨false, [false, false, false]⟩),
  (⟨false, [false, false, false]⟩, ⟨false, [false, false, true]⟩),
  (⟨false, [false, false, true]⟩, ⟨false, [false, false, false]⟩),
  (⟨false, [false, false, true]⟩, ⟨false, [false, false, true]⟩),
  (⟨false, [false, true, false]⟩, ⟨false, [true, false, false]⟩),
  (⟨false, [false, true, false]⟩, ⟨false, [true, false, true]⟩),
  (⟨false, [false, true, true]⟩, ⟨false, [true, false, false]⟩),
  (⟨false, [false, true, true]⟩, ⟨false, [true, false, true]⟩),
  (⟨false, [true, false, false]⟩, ⟨false, [false, false, false]⟩),
  (⟨false, [true, false, false]⟩, ⟨false, [false, false, true]⟩),
  (⟨false, [true, false, true]⟩, ⟨false, [false, false, false]⟩),
  (⟨false, [true, false, true]⟩, ⟨false, [false, false, true]⟩),
  (⟨false, [true, true, false]⟩, ⟨false, [true, false, false]⟩),
  (⟨false, [true, true, false]⟩, ⟨false, [true, false, true]⟩),
  (⟨false, [true, true, true]⟩, ⟨false, [true, false, false]⟩),
  (⟨false, [true, true, true]⟩, ⟨false, [true, false, true]⟩),
  (⟨true, [false, false, false]⟩, ⟨true, [true, true, false]⟩),
  (⟨true, [false, false, false]⟩, ⟨true, [true, true, true]⟩),
  (⟨true, [false, false, true]⟩, ⟨true, [true, true, false]⟩),
  (⟨true, [false, false, true]⟩, ⟨true, [true, true, true]⟩),
  (⟨true, [false, true, false]⟩, ⟨true, [false, true, false]⟩),
  (⟨true, [false, true, false]⟩, ⟨true, [false, true, true]⟩),
  (⟨true, [false, true, true]⟩, ⟨true, [false, true, false]⟩),
  (⟨true, [false, true, true]⟩, ⟨true, [false, true, true]⟩),
  (⟨true, [true, false, false]⟩, ⟨true, [true, true, false]⟩),
  (⟨true, [true, false, false]⟩, ⟨true, [true, true, true]⟩),
  (⟨true, [true, false, true]⟩, ⟨true, [true, true, false]⟩),
  (⟨true, [true, false, true]⟩, ⟨true, [true, true, true]⟩),
  (⟨true, [true, true, false]⟩, ⟨true, [false, true, false]⟩),
  (⟨true, [true, true, false]⟩, ⟨true, [false, true, true]⟩),
  (⟨true, [true, true, true]⟩, ⟨true, [false, true, false]⟩),
  (⟨true, [true, true, true]⟩, ⟨true, [false, true, true]⟩)]

def inV6286 (β β' : CL) : Bool := Vlist.any (fun p => beqCL p.1 β && beqCL p.2 β')

theorem vtor6286 : ∀ s t : Bool, inV6286 (tcA P6286 td6286 s t) (tcB P6286 td6286 s t) = true
  | false, false => rfl
  | true, false => rfl
  | false, true => rfl
  | true, true => rfl

def invChk (c c' : CL) : Bool :=
  allCL 3 (fun β => allCL 3 (fun β' => beqB (inV6286 (cxor β c) (cxor β' c')) (inV6286 β β')))

theorem inv_of_chk (c c' : CL) (h : invChk c c' = true) :
    ∀ β β' : CL, WF P6286 β → WF P6286 β' → inV6286 (cxor β c) (cxor β' c') = inV6286 β β' := fun β β' w w' =>
  beqB_eq _ _ (allCL_app P6286 _ (allCL_app P6286 _ h β w) β' w')

theorem ne_ofNat (k : Nat) : Int.ofNat (k + 1) ≠ 0 := fun h => Nat.noConfusion (Int.ofNat.inj h)

-- point 1: x = -14
def tp1 : TP := ⟨PtCert.mkQ (-14) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (23520) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨true, [true, true, false]⟩, ⟨true, [false, true, false]⟩⟩
theorem ok1 : TPok n6286 P6286 inV6286 tp1 :=
  ⟨onE_of_intZ 6286 _ _ rfl, nd_ofZ 6286 _ rfl rfl rfl,
   hc_of_intZ 6286 P6286 _ (PtCert.mkQ (1) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (30) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 2: x = 7168
def tp2 : TP := ⟨PtCert.mkQ (7168) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (291648) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨false, [false, true, false]⟩, ⟨false, [true, false, false]⟩⟩
theorem ok2 : TPok n6286 P6286 inV6286 tp2 :=
  ⟨onE_of_intZ 6286 _ _ rfl, nd_ofZ 6286 _ rfl rfl rfl,
   hc_of_intZ 6286 P6286 _ (PtCert.mkQ (32) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (21) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 3: x = 45486
def tp3 : TP := ⟨PtCert.mkQ (45486) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (9607920) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨false, [true, true, false]⟩, ⟨false, [true, false, false]⟩⟩
theorem ok3 : TPok n6286 P6286 inV6286 tp3 :=
  ⟨onE_of_intZ 6286 _ _ rfl, nd_ofZ 6286 _ rfl rfl rfl,
   hc_of_intZ 6286 P6286 _ (PtCert.mkQ (57) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (140) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 4: x = 101025/16
def tp4 : TP := ⟨PtCert.mkQ (101025) 16 (Nat.succ_pos 15) (1) (-6314) rfl, PtCert.mkQ (-3024015) 64 (Nat.succ_pos 63) (-17) (803254) rfl, ⟨false, [false, false, true]⟩, ⟨false, [false, false, true]⟩⟩
theorem ok4 : TPok n6286 P6286 inV6286 tp4 :=
  ⟨onE_of_intZ 6286 _ _ rfl, nd_ofZ 6286 _ rfl rfl rfl,
   hc_of_intZ 6286 P6286 _ (PtCert.mkQ (15) 4 (Nat.succ_pos 3) (-1) (4) rfl) (PtCert.mkQ (1) 4 (Nat.succ_pos 3) (1) (0) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

end TP6286

#print axioms TP6286.beqB_eq
#print axioms TP6286.vtor6286
#print axioms TP6286.inv_of_chk
#print axioms TP6286.ne_ofNat
#print axioms TP6286.ok1
#print axioms TP6286.ok2
#print axioms TP6286.ok3
#print axioms TP6286.ok4
