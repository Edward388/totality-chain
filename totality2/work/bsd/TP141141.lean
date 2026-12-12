/-
  bsd/TP141141.lean — T39 (goal G289f-4h-5e2/5e3): the image V of E_141141 (32 classes: three Rank3Cert points and E[2])
  and five translation points away from E[2] whose first coordinates span all 32 sign/prime classes, with their
  certificates (points and square roots from tools/g289f4h_tp.py, a computation tool; everything is rechecked here by rfl).
    beqB, beqL, beqCL, inV141141    V-membership by Boolean comparison (no decidability instances)
    vtor141141                       the classes of E[2] lie in V
    tp1 … tp5, ok1 … ok5           the translation points and AssembleN.TPok for each
  Lean 4 core plus bsd/AssembleN, bsd/Tor141141, bsd/PtCertZ.
-/
import bsd.AssembleN
import bsd.Tor141141
import bsd.PtCertZ

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace TP141141
open DetChain LibRing LibRat LibInt QModel QCls SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN
  QModelZ TorGen Tor141141 AssembleN PtCertZ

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
  (⟨false, [false, false, false, false, false, false]⟩, ⟨false, [false, false, false, false, false, false]⟩),
  (⟨false, [false, false, false, false, true, true]⟩, ⟨false, [true, true, false, true, false, true]⟩),
  (⟨false, [false, false, false, true, false, true]⟩, ⟨false, [true, false, true, false, true, true]⟩),
  (⟨false, [false, false, false, true, true, false]⟩, ⟨false, [false, true, true, true, true, false]⟩),
  (⟨false, [false, false, true, false, false, true]⟩, ⟨false, [false, true, false, true, true, false]⟩),
  (⟨false, [false, false, true, false, true, false]⟩, ⟨false, [true, false, false, false, true, true]⟩),
  (⟨false, [false, false, true, true, false, false]⟩, ⟨false, [true, true, true, true, false, true]⟩),
  (⟨false, [false, false, true, true, true, true]⟩, ⟨false, [false, false, true, false, false, false]⟩),
  (⟨false, [false, true, false, false, false, false]⟩, ⟨false, [true, false, true, false, false, false]⟩),
  (⟨false, [false, true, false, false, true, true]⟩, ⟨false, [false, true, true, true, false, true]⟩),
  (⟨false, [false, true, false, true, false, true]⟩, ⟨false, [false, false, false, false, true, true]⟩),
  (⟨false, [false, true, false, true, true, false]⟩, ⟨false, [true, true, false, true, true, false]⟩),
  (⟨false, [false, true, true, false, false, true]⟩, ⟨false, [true, true, true, true, true, false]⟩),
  (⟨false, [false, true, true, false, true, false]⟩, ⟨false, [false, false, true, false, true, true]⟩),
  (⟨false, [false, true, true, true, false, false]⟩, ⟨false, [false, true, false, true, false, true]⟩),
  (⟨false, [false, true, true, true, true, true]⟩, ⟨false, [true, false, false, false, false, false]⟩),
  (⟨true, [false, false, false, false, false, false]⟩, ⟨true, [false, true, true, true, true, true]⟩),
  (⟨true, [false, false, false, false, true, true]⟩, ⟨true, [true, false, true, false, true, false]⟩),
  (⟨true, [false, false, false, true, false, true]⟩, ⟨true, [true, true, false, true, false, false]⟩),
  (⟨true, [false, false, false, true, true, false]⟩, ⟨true, [false, false, false, false, false, true]⟩),
  (⟨true, [false, false, true, false, false, true]⟩, ⟨true, [false, false, true, false, false, true]⟩),
  (⟨true, [false, false, true, false, true, false]⟩, ⟨true, [true, true, true, true, false, false]⟩),
  (⟨true, [false, false, true, true, false, false]⟩, ⟨true, [true, false, false, false, true, false]⟩),
  (⟨true, [false, false, true, true, true, true]⟩, ⟨true, [false, true, false, true, true, true]⟩),
  (⟨true, [false, true, false, false, false, false]⟩, ⟨true, [true, true, false, true, true, true]⟩),
  (⟨true, [false, true, false, false, true, true]⟩, ⟨true, [false, false, false, false, true, false]⟩),
  (⟨true, [false, true, false, true, false, true]⟩, ⟨true, [false, true, true, true, false, false]⟩),
  (⟨true, [false, true, false, true, true, false]⟩, ⟨true, [true, false, true, false, false, true]⟩),
  (⟨true, [false, true, true, false, false, true]⟩, ⟨true, [true, false, false, false, false, true]⟩),
  (⟨true, [false, true, true, false, true, false]⟩, ⟨true, [false, true, false, true, false, false]⟩),
  (⟨true, [false, true, true, true, false, false]⟩, ⟨true, [false, false, true, false, true, false]⟩),
  (⟨true, [false, true, true, true, true, true]⟩, ⟨true, [true, true, true, true, true, true]⟩)]

def inV141141 (β β' : CL) : Bool := Vlist.any (fun p => beqCL p.1 β && beqCL p.2 β')

theorem vtor141141 : ∀ s t : Bool, inV141141 (tcA P141141 td141141 s t) (tcB P141141 td141141 s t) = true
  | false, false => rfl
  | true, false => rfl
  | false, true => rfl
  | true, true => rfl

def invChk (c c' : CL) : Bool :=
  allCL 6 (fun β => allCL 6 (fun β' => beqB (inV141141 (cxor β c) (cxor β' c')) (inV141141 β β')))

theorem inv_of_chk (c c' : CL) (h : invChk c c' = true) :
    ∀ β β' : CL, WF P141141 β → WF P141141 β' → inV141141 (cxor β c) (cxor β' c') = inV141141 β β' := fun β β' w w' =>
  beqB_eq _ _ (allCL_app P141141 _ (allCL_app P141141 _ h β w) β' w')

theorem ne_ofNat (k : Nat) : Int.ofNat (k + 1) ≠ 0 := fun h => Nat.noConfusion (Int.ofNat.inj h)

-- point 1: x = -4653
def tp1 : TP := ⟨PtCert.mkQ (-4653) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (9622404) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨true, [false, false, false, true, false, true]⟩, ⟨true, [true, true, false, true, false, false]⟩⟩
theorem ok1 : TPok n141141 P141141 inV141141 tp1 :=
  ⟨onE_of_intZ 141141 _ _ rfl, nd_ofZ 141141 _ rfl rfl rfl,
   hc_of_intZ 141141 P141141 _ (PtCert.mkQ (3) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (47) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 2: x = 141267
def tp2 : TP := ⟨PtCert.mkQ (141267) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (2242044) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨false, [false, true, false, false, false, false]⟩, ⟨false, [true, false, true, false, false, false]⟩⟩
theorem ok2 : TPok n141141 P141141 inV141141 tp2 :=
  ⟨onE_of_intZ 141141 _ _ rfl, nd_ofZ 141141 _ rfl rfl rfl,
   hc_of_intZ 141141 P141141 _ (PtCert.mkQ (217) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (3) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 3: x = -13013
def tp3 : TP := ⟨PtCert.mkQ (-13013) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (16032016) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨true, [false, false, true, true, false, false]⟩, ⟨true, [true, false, false, false, true, false]⟩⟩
theorem ok3 : TPok n141141 P141141 inV141141 tp3 :=
  ⟨onE_of_intZ 141141 _ _ rfl, nd_ofZ 141141 _ rfl rfl rfl,
   hc_of_intZ 141141 P141141 _ (PtCert.mkQ (13) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (77) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 4: x = -32900
def tp4 : TP := ⟨PtCert.mkQ (-32900) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (24895430) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨true, [false, false, true, false, false, true]⟩, ⟨true, [false, false, true, false, false, true]⟩⟩
theorem ok4 : TPok n141141 P141141 inV141141 tp4 :=
  ⟨onE_of_intZ 141141 _ _ rfl, nd_ofZ 141141 _ rfl rfl rfl,
   hc_of_intZ 141141 P141141 _ (PtCert.mkQ (10) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (23) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 5: x = 226941
def tp5 : TP := ⟨PtCert.mkQ (226941) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (-84658860) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨false, [false, true, false, true, true, false]⟩, ⟨false, [true, true, false, true, true, false]⟩⟩
theorem ok5 : TPok n141141 P141141 inV141141 tp5 :=
  ⟨onE_of_intZ 141141 _ _ rfl, nd_ofZ 141141 _ rfl rfl rfl,
   hc_of_intZ 141141 P141141 _ (PtCert.mkQ (23) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (10) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

end TP141141

#print axioms TP141141.beqB_eq
#print axioms TP141141.vtor141141
#print axioms TP141141.inv_of_chk
#print axioms TP141141.ne_ofNat
#print axioms TP141141.ok1
#print axioms TP141141.ok2
#print axioms TP141141.ok3
#print axioms TP141141.ok4
#print axioms TP141141.ok5
