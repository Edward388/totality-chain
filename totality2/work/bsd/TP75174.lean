/-
  bsd/TP75174.lean — T39 (goal G289f-4h-5e2/5e3): the image V of E_75174 (32 classes: three Rank3Cert points and E[2])
  and five translation points away from E[2] whose first coordinates span all 32 sign/prime classes, with their
  certificates (points and square roots from tools/g289f4h_tp.py, a computation tool; everything is rechecked here by rfl).
    beqB, beqL, beqCL, inV75174    V-membership by Boolean comparison (no decidability instances)
    vtor75174                       the classes of E[2] lie in V
    tp1 … tp5, ok1 … ok5           the translation points and AssembleN.TPok for each
  Lean 4 core plus bsd/AssembleN, bsd/Tor75174, bsd/PtCertZ.
-/
import bsd.AssembleN
import bsd.Tor75174
import bsd.PtCertZ

set_option maxRecDepth 100000

namespace TP75174
open DetChain LibRing LibRat LibInt QModel QCls SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN
  QModelZ TorGen Tor75174 AssembleN PtCertZ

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
  (⟨false, [false, false, false, false, true]⟩, ⟨false, [true, false, false, true, true]⟩),
  (⟨false, [false, false, false, true, false]⟩, ⟨false, [false, true, true, true, false]⟩),
  (⟨false, [false, false, false, true, true]⟩, ⟨false, [true, true, true, false, true]⟩),
  (⟨false, [false, true, true, false, false]⟩, ⟨false, [false, false, false, true, false]⟩),
  (⟨false, [false, true, true, false, true]⟩, ⟨false, [true, false, false, false, true]⟩),
  (⟨false, [false, true, true, true, false]⟩, ⟨false, [false, true, true, false, false]⟩),
  (⟨false, [false, true, true, true, true]⟩, ⟨false, [true, true, true, true, true]⟩),
  (⟨false, [true, false, false, false, false]⟩, ⟨false, [false, true, true, true, true]⟩),
  (⟨false, [true, false, false, false, true]⟩, ⟨false, [true, true, true, false, false]⟩),
  (⟨false, [true, false, false, true, false]⟩, ⟨false, [false, false, false, false, true]⟩),
  (⟨false, [true, false, false, true, true]⟩, ⟨false, [true, false, false, true, false]⟩),
  (⟨false, [true, true, true, false, false]⟩, ⟨false, [false, true, true, false, true]⟩),
  (⟨false, [true, true, true, false, true]⟩, ⟨false, [true, true, true, true, false]⟩),
  (⟨false, [true, true, true, true, false]⟩, ⟨false, [false, false, false, true, true]⟩),
  (⟨false, [true, true, true, true, true]⟩, ⟨false, [true, false, false, false, false]⟩),
  (⟨true, [false, false, false, false, false]⟩, ⟨true, [true, true, true, true, true]⟩),
  (⟨true, [false, false, false, false, true]⟩, ⟨true, [false, true, true, false, false]⟩),
  (⟨true, [false, false, false, true, false]⟩, ⟨true, [true, false, false, false, true]⟩),
  (⟨true, [false, false, false, true, true]⟩, ⟨true, [false, false, false, true, false]⟩),
  (⟨true, [false, true, true, false, false]⟩, ⟨true, [true, true, true, false, true]⟩),
  (⟨true, [false, true, true, false, true]⟩, ⟨true, [false, true, true, true, false]⟩),
  (⟨true, [false, true, true, true, false]⟩, ⟨true, [true, false, false, true, true]⟩),
  (⟨true, [false, true, true, true, true]⟩, ⟨true, [false, false, false, false, false]⟩),
  (⟨true, [true, false, false, false, false]⟩, ⟨true, [true, false, false, false, false]⟩),
  (⟨true, [true, false, false, false, true]⟩, ⟨true, [false, false, false, true, true]⟩),
  (⟨true, [true, false, false, true, false]⟩, ⟨true, [true, true, true, true, false]⟩),
  (⟨true, [true, false, false, true, true]⟩, ⟨true, [false, true, true, false, true]⟩),
  (⟨true, [true, true, true, false, false]⟩, ⟨true, [true, false, false, true, false]⟩),
  (⟨true, [true, true, true, false, true]⟩, ⟨true, [false, false, false, false, true]⟩),
  (⟨true, [true, true, true, true, false]⟩, ⟨true, [true, true, true, false, false]⟩),
  (⟨true, [true, true, true, true, true]⟩, ⟨true, [false, true, true, true, true]⟩)]

def inV75174 (β β' : CL) : Bool := Vlist.any (fun p => beqCL p.1 β && beqCL p.2 β')

theorem vtor75174 : ∀ s t : Bool, inV75174 (tcA P75174 td75174 s t) (tcB P75174 td75174 s t) = true
  | false, false => rfl
  | true, false => rfl
  | false, true => rfl
  | true, true => rfl

def invChk (c c' : CL) : Bool :=
  allCL 5 (fun β => allCL 5 (fun β' => beqB (inV75174 (cxor β c) (cxor β' c')) (inV75174 β β')))

theorem inv_of_chk (c c' : CL) (h : invChk c c' = true) :
    ∀ β β' : CL, WF P75174 β → WF P75174 β' → inV75174 (cxor β c) (cxor β' c') = inV75174 β β' := fun β β' w w' =>
  beqB_eq _ _ (allCL_app P75174 _ (allCL_app P75174 _ h β w) β' w')

theorem ne_ofNat (k : Nat) : Int.ofNat (k + 1) ≠ 0 := fun h => Nat.noConfusion (Int.ofNat.inj h)

-- point 1: x = -98
def tp1 : TP := ⟨PtCert.mkQ (-98) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (744184) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨true, [true, false, false, false, false]⟩, ⟨true, [true, false, false, false, false]⟩⟩
theorem ok1 : TPok n75174 P75174 inV75174 tp1 :=
  ⟨onE_of_intZ 75174 _ _ rfl, nd_ofZ 75174 _ rfl rfl rfl,
   hc_of_intZ 75174 P75174 _ (PtCert.mkQ (7) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (194) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 2: x = 77452
def tp2 : TP := ⟨PtCert.mkQ (77452) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (5189284) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨false, [false, false, false, false, true]⟩, ⟨false, [true, false, false, true, true]⟩⟩
theorem ok2 : TPok n75174 P75174 inV75174 tp2 :=
  ⟨onE_of_intZ 75174 _ _ rfl, nd_ofZ 75174 _ rfl rfl rfl,
   hc_of_intZ 75174 P75174 _ (PtCert.mkQ (34) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (1) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 3: x = -72963
def tp3 : TP := ⟨PtCert.mkQ (-72963) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (4888521) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨true, [false, false, false, false, true]⟩, ⟨true, [false, true, true, false, false]⟩⟩
theorem ok3 : TPok n75174 P75174 inV75174 tp3 :=
  ⟨onE_of_intZ 75174 _ _ rfl, nd_ofZ 75174 _ rfl rfl rfl,
   hc_of_intZ 75174 P75174 _ (PtCert.mkQ (33) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (67) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 4: x = -1122
def tp4 : TP := ⟨PtCert.mkQ (-1122) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (-2517768) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨true, [true, true, true, true, false]⟩, ⟨true, [true, true, true, false, false]⟩⟩
theorem ok4 : TPok n75174 P75174 inV75174 tp4 :=
  ⟨onE_of_intZ 75174 _ _ rfl, nd_ofZ 75174 _ rfl rfl rfl,
   hc_of_intZ 75174 P75174 _ (PtCert.mkQ (1) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (34) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 5: x = 152626
def tp5 : TP := ⟨PtCert.mkQ (152626) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (51892840) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨false, [true, false, false, true, false]⟩, ⟨false, [false, false, false, false, true]⟩⟩
theorem ok5 : TPok n75174 P75174 inV75174 tp5 :=
  ⟨onE_of_intZ 75174 _ _ rfl, nd_ofZ 75174 _ rfl rfl rfl,
   hc_of_intZ 75174 P75174 _ (PtCert.mkQ (67) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (34) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

end TP75174

#print axioms TP75174.beqB_eq
#print axioms TP75174.vtor75174
#print axioms TP75174.inv_of_chk
#print axioms TP75174.ne_ofNat
#print axioms TP75174.ok1
#print axioms TP75174.ok2
#print axioms TP75174.ok3
#print axioms TP75174.ok4
#print axioms TP75174.ok5
