/-
  bsd/TP33286.lean — T39 (goal G289f-4h-5e2/5e3): the image V of E_33286 (32 classes: three Rank3Cert points and E[2])
  and five translation points away from E[2] whose first coordinates span all 32 sign/prime classes, with their
  certificates (points and square roots from tools/g289f4h_tp.py, a computation tool; everything is rechecked here by rfl).
    beqB, beqL, beqCL, inV33286    V-membership by Boolean comparison (no decidability instances)
    vtor33286                       the classes of E[2] lie in V
    tp1 … tp5, ok1 … ok5           the translation points and AssembleN.TPok for each
  Lean 4 core plus bsd/AssembleN, bsd/Tor33286, bsd/PtCertZ.
-/
import bsd.AssembleN
import bsd.Tor33286
import bsd.PtCertZ

set_option maxRecDepth 100000

namespace TP33286
open DetChain LibRing LibRat LibInt QModel QCls SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN
  QModelZ TorGen Tor33286 AssembleN PtCertZ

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
  (⟨false, [false, true, true, false]⟩, ⟨false, [true, true, true, false]⟩),
  (⟨false, [false, true, true, false]⟩, ⟨false, [true, true, true, true]⟩),
  (⟨false, [false, true, true, true]⟩, ⟨false, [true, true, true, false]⟩),
  (⟨false, [false, true, true, true]⟩, ⟨false, [true, true, true, true]⟩),
  (⟨false, [true, false, false, false]⟩, ⟨false, [false, true, true, false]⟩),
  (⟨false, [true, false, false, false]⟩, ⟨false, [false, true, true, true]⟩),
  (⟨false, [true, false, false, true]⟩, ⟨false, [false, true, true, false]⟩),
  (⟨false, [true, false, false, true]⟩, ⟨false, [false, true, true, true]⟩),
  (⟨false, [true, true, true, false]⟩, ⟨false, [true, false, false, false]⟩),
  (⟨false, [true, true, true, false]⟩, ⟨false, [true, false, false, true]⟩),
  (⟨false, [true, true, true, true]⟩, ⟨false, [true, false, false, false]⟩),
  (⟨false, [true, true, true, true]⟩, ⟨false, [true, false, false, true]⟩),
  (⟨true, [false, false, false, false]⟩, ⟨true, [true, true, true, false]⟩),
  (⟨true, [false, false, false, false]⟩, ⟨true, [true, true, true, true]⟩),
  (⟨true, [false, false, false, true]⟩, ⟨true, [true, true, true, false]⟩),
  (⟨true, [false, false, false, true]⟩, ⟨true, [true, true, true, true]⟩),
  (⟨true, [false, true, true, false]⟩, ⟨true, [false, false, false, false]⟩),
  (⟨true, [false, true, true, false]⟩, ⟨true, [false, false, false, true]⟩),
  (⟨true, [false, true, true, true]⟩, ⟨true, [false, false, false, false]⟩),
  (⟨true, [false, true, true, true]⟩, ⟨true, [false, false, false, true]⟩),
  (⟨true, [true, false, false, false]⟩, ⟨true, [true, false, false, false]⟩),
  (⟨true, [true, false, false, false]⟩, ⟨true, [true, false, false, true]⟩),
  (⟨true, [true, false, false, true]⟩, ⟨true, [true, false, false, false]⟩),
  (⟨true, [true, false, false, true]⟩, ⟨true, [true, false, false, true]⟩),
  (⟨true, [true, true, true, false]⟩, ⟨true, [false, true, true, false]⟩),
  (⟨true, [true, true, true, false]⟩, ⟨true, [false, true, true, true]⟩),
  (⟨true, [true, true, true, true]⟩, ⟨true, [false, true, true, false]⟩),
  (⟨true, [true, true, true, true]⟩, ⟨true, [false, true, true, true]⟩)]

def inV33286 (β β' : CL) : Bool := Vlist.any (fun p => beqCL p.1 β && beqCL p.2 β')

theorem vtor33286 : ∀ s t : Bool, inV33286 (tcA P33286 td33286 s t) (tcB P33286 td33286 s t) = true
  | false, false => rfl
  | true, false => rfl
  | false, true => rfl
  | true, true => rfl

def invChk (c c' : CL) : Bool :=
  allCL 4 (fun β => allCL 4 (fun β' => beqB (inV33286 (cxor β c) (cxor β' c')) (inV33286 β β')))

theorem inv_of_chk (c c' : CL) (h : invChk c c' = true) :
    ∀ β β' : CL, WF P33286 β → WF P33286 β' → inV33286 (cxor β c) (cxor β' c') = inV33286 β β' := fun β β' w w' =>
  beqB_eq _ _ (allCL_app P33286 _ (allCL_app P33286 _ h β w) β' w')

theorem ne_ofNat (k : Nat) : Int.ofNat (k + 1) ≠ 0 := fun h => Nat.noConfusion (Int.ofNat.inj h)

-- point 1: x = -1683
def tp1 : TP := ⟨PtCert.mkQ (-1683) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (1363791) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨true, [false, true, true, false]⟩, ⟨true, [false, false, false, false]⟩⟩
theorem ok1 : TPok n33286 P33286 inV33286 tp1 :=
  ⟨onE_of_intZ 33286 _ _ rfl, nd_ofZ 33286 _ rfl rfl rfl,
   hc_of_intZ 33286 P33286 _ (PtCert.mkQ (3) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (187) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 2: x = -1602
def tp2 : TP := ⟨PtCert.mkQ (-1602) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (1330728) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨true, [true, false, false, true]⟩, ⟨true, [true, false, false, true]⟩⟩
theorem ok2 : TPok n33286 P33286 inV33286 tp2 :=
  ⟨onE_of_intZ 33286 _ _ rfl, nd_ofZ 33286 _ rfl rfl rfl,
   hc_of_intZ 33286 P33286 _ (PtCert.mkQ (3) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (14) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 3: x = 36652
def tp3 : TP := ⟨PtCert.mkQ (36652) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (-2937396) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨false, [false, true, true, false]⟩, ⟨false, [true, true, true, false]⟩⟩
theorem ok3 : TPok n33286 P33286 inV33286 tp3 :=
  ⟨onE_of_intZ 33286 _ _ rfl, nd_ofZ 33286 _ rfl rfl rfl,
   hc_of_intZ 33286 P33286 _ (PtCert.mkQ (14) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (3) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 4: x = 17937414
def tp4 : TP := ⟨PtCert.mkQ (17937414) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (75969453120) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨false, [true, true, true, false]⟩, ⟨false, [true, false, false, false]⟩⟩
theorem ok4 : TPok n33286 P33286 inV33286 tp4 :=
  ⟨onE_of_intZ 33286 _ _ rfl, nd_ofZ 33286 _ rfl rfl rfl,
   hc_of_intZ 33286 P33286 _ (PtCert.mkQ (219) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (2992) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

end TP33286

#print axioms TP33286.beqB_eq
#print axioms TP33286.vtor33286
#print axioms TP33286.inv_of_chk
#print axioms TP33286.ne_ofNat
#print axioms TP33286.ok1
#print axioms TP33286.ok2
#print axioms TP33286.ok3
#print axioms TP33286.ok4
