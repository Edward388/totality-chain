/-
  bsd/TP78526.lean — T39 (goal G289f-4h-5e2/5e3): the image V of E_78526 (32 classes: three Rank3Cert points and E[2])
  and five translation points away from E[2] whose first coordinates span all 32 sign/prime classes, with their
  certificates (points and square roots from tools/g289f4h_tp.py, a computation tool; everything is rechecked here by rfl).
    beqB, beqL, beqCL, inV78526    V-membership by Boolean comparison (no decidability instances)
    vtor78526                       the classes of E[2] lie in V
    tp1 … tp5, ok1 … ok5           the translation points and AssembleN.TPok for each
  Lean 4 core plus bsd/AssembleN, bsd/Tor78526, bsd/PtCertZ.
-/
import bsd.AssembleN
import bsd.Tor78526
import bsd.PtCertZ

set_option maxRecDepth 100000

namespace TP78526
open DetChain LibRing LibRat LibInt QModel QCls SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN
  QModelZ TorGen Tor78526 AssembleN PtCertZ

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
  (⟨false, [false, false, false, true]⟩, ⟨false, [true, false, false, false]⟩),
  (⟨false, [false, false, true, false]⟩, ⟨false, [true, false, true, true]⟩),
  (⟨false, [false, false, true, true]⟩, ⟨false, [false, false, true, true]⟩),
  (⟨false, [false, true, false, false]⟩, ⟨false, [true, false, true, true]⟩),
  (⟨false, [false, true, false, true]⟩, ⟨false, [false, false, true, true]⟩),
  (⟨false, [false, true, true, false]⟩, ⟨false, [false, false, false, false]⟩),
  (⟨false, [false, true, true, true]⟩, ⟨false, [true, false, false, false]⟩),
  (⟨false, [true, false, false, false]⟩, ⟨false, [false, false, false, false]⟩),
  (⟨false, [true, false, false, true]⟩, ⟨false, [true, false, false, false]⟩),
  (⟨false, [true, false, true, false]⟩, ⟨false, [true, false, true, true]⟩),
  (⟨false, [true, false, true, true]⟩, ⟨false, [false, false, true, true]⟩),
  (⟨false, [true, true, false, false]⟩, ⟨false, [true, false, true, true]⟩),
  (⟨false, [true, true, false, true]⟩, ⟨false, [false, false, true, true]⟩),
  (⟨false, [true, true, true, false]⟩, ⟨false, [false, false, false, false]⟩),
  (⟨false, [true, true, true, true]⟩, ⟨false, [true, false, false, false]⟩),
  (⟨true, [false, false, false, false]⟩, ⟨true, [true, true, true, true]⟩),
  (⟨true, [false, false, false, true]⟩, ⟨true, [false, true, true, true]⟩),
  (⟨true, [false, false, true, false]⟩, ⟨true, [false, true, false, false]⟩),
  (⟨true, [false, false, true, true]⟩, ⟨true, [true, true, false, false]⟩),
  (⟨true, [false, true, false, false]⟩, ⟨true, [false, true, false, false]⟩),
  (⟨true, [false, true, false, true]⟩, ⟨true, [true, true, false, false]⟩),
  (⟨true, [false, true, true, false]⟩, ⟨true, [true, true, true, true]⟩),
  (⟨true, [false, true, true, true]⟩, ⟨true, [false, true, true, true]⟩),
  (⟨true, [true, false, false, false]⟩, ⟨true, [true, true, true, true]⟩),
  (⟨true, [true, false, false, true]⟩, ⟨true, [false, true, true, true]⟩),
  (⟨true, [true, false, true, false]⟩, ⟨true, [false, true, false, false]⟩),
  (⟨true, [true, false, true, true]⟩, ⟨true, [true, true, false, false]⟩),
  (⟨true, [true, true, false, false]⟩, ⟨true, [false, true, false, false]⟩),
  (⟨true, [true, true, false, true]⟩, ⟨true, [true, true, false, false]⟩),
  (⟨true, [true, true, true, false]⟩, ⟨true, [true, true, true, true]⟩),
  (⟨true, [true, true, true, true]⟩, ⟨true, [false, true, true, true]⟩)]

def inV78526 (β β' : CL) : Bool := Vlist.any (fun p => beqCL p.1 β && beqCL p.2 β')

theorem vtor78526 : ∀ s t : Bool, inV78526 (tcA P78526 td78526 s t) (tcB P78526 td78526 s t) = true
  | false, false => rfl
  | true, false => rfl
  | false, true => rfl
  | true, true => rfl

def invChk (c c' : CL) : Bool :=
  allCL 4 (fun β => allCL 4 (fun β' => beqB (inV78526 (cxor β c) (cxor β' c')) (inV78526 β β')))

theorem inv_of_chk (c c' : CL) (h : invChk c c' = true) :
    ∀ β β' : CL, WF P78526 β → WF P78526 β' → inV78526 (cxor β c) (cxor β' c') = inV78526 β β' := fun β β' w w' =>
  beqB_eq _ _ (allCL_app P78526 _ (allCL_app P78526 _ h β w) β' w')

theorem ne_ofNat (k : Nat) : Int.ofNat (k + 1) ≠ 0 := fun h => Nat.noConfusion (Int.ofNat.inj h)

-- point 1: x = -8848
def tp1 : TP := ⟨PtCert.mkQ (-8848) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (7339416) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨true, [false, true, false, true]⟩, ⟨true, [true, true, false, false]⟩⟩
theorem ok1 : TPok n78526 P78526 inV78526 tp1 :=
  ⟨onE_of_intZ 78526 _ _ rfl, nd_ofZ 78526 _ rfl rfl rfl,
   hc_of_intZ 78526 P78526 _ (PtCert.mkQ (4) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (79) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 2: x = 87362
def tp2 : TP := ⟨PtCert.mkQ (87362) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (11316096) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨false, [true, false, false, false]⟩, ⟨false, [false, false, false, false]⟩⟩
theorem ok2 : TPok n78526 P78526 inV78526 tp2 :=
  ⟨onE_of_intZ 78526 _ _ rfl, nd_ofZ 78526 _ rfl rfl rfl,
   hc_of_intZ 78526 P78526 _ (PtCert.mkQ (209) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (94) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 3: x = -62622
def tp3 : TP := ⟨PtCert.mkQ (-62622) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (-11856432) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨true, [true, false, true, false]⟩, ⟨true, [false, true, false, false]⟩⟩
theorem ok3 : TPok n78526 P78526 inV78526 tp3 :=
  ⟨onE_of_intZ 78526 _ _ rfl, nd_ofZ 78526 _ rfl rfl rfl,
   hc_of_intZ 78526 P78526 _ (PtCert.mkQ (21) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (142) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 4: x = -52983/4
def tp4 : TP := ⟨PtCert.mkQ (-52983) 4 (Nat.succ_pos 3) (-1) (13246) rfl, PtCert.mkQ (71264571) 8 (Nat.succ_pos 7) (3) (-26724214) rfl, ⟨true, [false, true, false, false]⟩, ⟨true, [false, true, false, false]⟩⟩
theorem ok4 : TPok n78526 P78526 inV78526 tp4 :=
  ⟨onE_of_intZ 78526 _ _ rfl, nd_ofZ 78526 _ rfl rfl rfl,
   hc_of_intZ 78526 P78526 _ (PtCert.mkQ (87) 2 (Nat.succ_pos 1) (1) (-43) rfl) (PtCert.mkQ (229) 2 (Nat.succ_pos 1) (1) (-114) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 5: x = 7089776
def tp5 : TP := ⟨PtCert.mkQ (7089776) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (18876528600) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨false, [false, false, true, false]⟩, ⟨false, [true, false, true, true]⟩⟩
theorem ok5 : TPok n78526 P78526 inV78526 tp5 :=
  ⟨onE_of_intZ 78526 _ _ rfl, nd_ofZ 78526 _ rfl rfl rfl,
   hc_of_intZ 78526 P78526 _ (PtCert.mkQ (316) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (25) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

end TP78526

#print axioms TP78526.beqB_eq
#print axioms TP78526.vtor78526
#print axioms TP78526.inv_of_chk
#print axioms TP78526.ne_ofNat
#print axioms TP78526.ok1
#print axioms TP78526.ok2
#print axioms TP78526.ok3
#print axioms TP78526.ok4
#print axioms TP78526.ok5
