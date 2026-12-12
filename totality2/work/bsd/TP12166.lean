/-
  bsd/TP12166.lean — T39 (goal G289f-4h-5e2/5e3): the image V of E_12166 (32 classes: three Rank3Cert points and E[2])
  and five translation points away from E[2] whose first coordinates span all 32 sign/prime classes, with their
  certificates (points and square roots from tools/g289f4h_tp.py, a computation tool; everything is rechecked here by rfl).
    beqB, beqL, beqCL, inV12166    V-membership by Boolean comparison (no decidability instances)
    vtor12166                       the classes of E[2] lie in V
    tp1 … tp5, ok1 … ok5           the translation points and AssembleN.TPok for each
  Lean 4 core plus bsd/AssembleN, bsd/Tor12166, bsd/PtCertZ.
-/
import bsd.AssembleN
import bsd.Tor12166
import bsd.PtCertZ

set_option maxRecDepth 100000

namespace TP12166
open DetChain LibRing LibRat LibInt QModel QCls SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN
  QModelZ TorGen Tor12166 AssembleN PtCertZ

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
  (⟨false, [false, false, false, true]⟩, ⟨false, [true, false, true, true]⟩),
  (⟨false, [false, false, true, false]⟩, ⟨false, [true, false, true, false]⟩),
  (⟨false, [false, false, true, true]⟩, ⟨false, [false, false, false, true]⟩),
  (⟨false, [false, true, false, false]⟩, ⟨false, [true, false, true, true]⟩),
  (⟨false, [false, true, false, true]⟩, ⟨false, [false, false, false, false]⟩),
  (⟨false, [false, true, true, false]⟩, ⟨false, [false, false, false, true]⟩),
  (⟨false, [false, true, true, true]⟩, ⟨false, [true, false, true, false]⟩),
  (⟨false, [true, false, false, false]⟩, ⟨false, [false, false, true, false]⟩),
  (⟨false, [true, false, false, true]⟩, ⟨false, [true, false, false, true]⟩),
  (⟨false, [true, false, true, false]⟩, ⟨false, [true, false, false, false]⟩),
  (⟨false, [true, false, true, true]⟩, ⟨false, [false, false, true, true]⟩),
  (⟨false, [true, true, false, false]⟩, ⟨false, [true, false, false, true]⟩),
  (⟨false, [true, true, false, true]⟩, ⟨false, [false, false, true, false]⟩),
  (⟨false, [true, true, true, false]⟩, ⟨false, [false, false, true, true]⟩),
  (⟨false, [true, true, true, true]⟩, ⟨false, [true, false, false, false]⟩),
  (⟨true, [false, false, false, false]⟩, ⟨true, [true, true, true, true]⟩),
  (⟨true, [false, false, false, true]⟩, ⟨true, [false, true, false, false]⟩),
  (⟨true, [false, false, true, false]⟩, ⟨true, [false, true, false, true]⟩),
  (⟨true, [false, false, true, true]⟩, ⟨true, [true, true, true, false]⟩),
  (⟨true, [false, true, false, false]⟩, ⟨true, [false, true, false, false]⟩),
  (⟨true, [false, true, false, true]⟩, ⟨true, [true, true, true, true]⟩),
  (⟨true, [false, true, true, false]⟩, ⟨true, [true, true, true, false]⟩),
  (⟨true, [false, true, true, true]⟩, ⟨true, [false, true, false, true]⟩),
  (⟨true, [true, false, false, false]⟩, ⟨true, [true, true, false, true]⟩),
  (⟨true, [true, false, false, true]⟩, ⟨true, [false, true, true, false]⟩),
  (⟨true, [true, false, true, false]⟩, ⟨true, [false, true, true, true]⟩),
  (⟨true, [true, false, true, true]⟩, ⟨true, [true, true, false, false]⟩),
  (⟨true, [true, true, false, false]⟩, ⟨true, [false, true, true, false]⟩),
  (⟨true, [true, true, false, true]⟩, ⟨true, [true, true, false, true]⟩),
  (⟨true, [true, true, true, false]⟩, ⟨true, [true, true, false, false]⟩),
  (⟨true, [true, true, true, true]⟩, ⟨true, [false, true, true, true]⟩)]

def inV12166 (β β' : CL) : Bool := Vlist.any (fun p => beqCL p.1 β && beqCL p.2 β')

theorem vtor12166 : ∀ s t : Bool, inV12166 (tcA P12166 td12166 s t) (tcB P12166 td12166 s t) = true
  | false, false => rfl
  | true, false => rfl
  | false, true => rfl
  | true, true => rfl

def invChk (c c' : CL) : Bool :=
  allCL 4 (fun β => allCL 4 (fun β' => beqB (inV12166 (cxor β c) (cxor β' c')) (inV12166 β β')))

theorem inv_of_chk (c c' : CL) (h : invChk c c' = true) :
    ∀ β β' : CL, WF P12166 β → WF P12166 β' → inV12166 (cxor β c) (cxor β' c') = inV12166 β β' := fun β β' w w' =>
  beqB_eq _ _ (allCL_app P12166 _ (allCL_app P12166 _ h β w) β' w')

theorem ne_ofNat (k : Nat) : Int.ofNat (k + 1) ≠ 0 := fun h => Nat.noConfusion (Int.ofNat.inj h)

-- point 1: x = -308
def tp1 : TP := ⟨PtCert.mkQ (-308) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (213444) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨true, [false, true, true, false]⟩, ⟨true, [true, true, true, false]⟩⟩
theorem ok1 : TPok n12166 P12166 inV12166 tp1 :=
  ⟨onE_of_intZ 12166 _ _ rfl, nd_ofZ 12166 _ rfl rfl rfl,
   hc_of_intZ 12166 P12166 _ (PtCert.mkQ (2) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (9) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 2: x = 42284
def tp2 : TP := ⟨PtCert.mkQ (42284) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (8327220) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨false, [false, false, true, false]⟩, ⟨false, [true, false, true, false]⟩⟩
theorem ok2 : TPok n12166 P12166 inV12166 tp2 :=
  ⟨onE_of_intZ 12166 _ _ rfl, nd_ofZ 12166 _ rfl rfl rfl,
   hc_of_intZ 12166 P12166 _ (PtCert.mkQ (62) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (37) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 3: x = 19602
def tp3 : TP := ⟨PtCert.mkQ (19602) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (2151864) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨false, [true, false, false, false]⟩, ⟨false, [false, false, true, false]⟩⟩
theorem ok3 : TPok n12166 P12166 inV12166 tp3 :=
  ⟨onE_of_intZ 12166 _ _ rfl, nd_ofZ 12166 _ rfl rfl rfl,
   hc_of_intZ 12166 P12166 _ (PtCert.mkQ (99) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (26) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 4: x = 12798
def tp4 : TP := ⟨PtCert.mkQ (12798) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (-449352) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨false, [true, false, false, true]⟩, ⟨false, [true, false, false, true]⟩⟩
theorem ok4 : TPok n12166 P12166 inV12166 tp4 :=
  ⟨onE_of_intZ 12166 _ _ rfl, nd_ofZ 12166 _ rfl rfl rfl,
   hc_of_intZ 12166 P12166 _ (PtCert.mkQ (9) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (2) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 5: x = 480557
def tp5 : TP := ⟨PtCert.mkQ (480557) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (333026001) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨false, [false, true, true, false]⟩, ⟨false, [false, false, false, true]⟩⟩
theorem ok5 : TPok n12166 P12166 inV12166 tp5 :=
  ⟨onE_of_intZ 12166 _ _ rfl, nd_ofZ 12166 _ rfl rfl rfl,
   hc_of_intZ 12166 P12166 _ (PtCert.mkQ (79) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (77) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

end TP12166

#print axioms TP12166.beqB_eq
#print axioms TP12166.vtor12166
#print axioms TP12166.inv_of_chk
#print axioms TP12166.ne_ofNat
#print axioms TP12166.ok1
#print axioms TP12166.ok2
#print axioms TP12166.ok3
#print axioms TP12166.ok4
#print axioms TP12166.ok5
