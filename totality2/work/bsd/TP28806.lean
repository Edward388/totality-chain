/-
  bsd/TP28806.lean — T39 (goal G289f-4h-5e2/5e3): the image V of E_28806 (32 classes: three Rank3Cert points and E[2])
  and five translation points away from E[2] whose first coordinates span all 32 sign/prime classes, with their
  certificates (points and square roots from tools/g289f4h_tp.py, a computation tool; everything is rechecked here by rfl).
    beqB, beqL, beqCL, inV28806    V-membership by Boolean comparison (no decidability instances)
    vtor28806                       the classes of E[2] lie in V
    tp1 … tp5, ok1 … ok5           the translation points and AssembleN.TPok for each
  Lean 4 core plus bsd/AssembleN, bsd/Tor28806, bsd/PtCertZ.
-/
import bsd.AssembleN
import bsd.Tor28806
import bsd.PtCertZ

set_option maxRecDepth 100000

namespace TP28806
open DetChain LibRing LibRat LibInt QModel QCls SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN
  QModelZ TorGen Tor28806 AssembleN PtCertZ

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
  (⟨false, [false, true, false]⟩, ⟨false, [true, true, false]⟩),
  (⟨false, [false, true, false]⟩, ⟨false, [true, true, true]⟩),
  (⟨false, [false, true, true]⟩, ⟨false, [true, true, false]⟩),
  (⟨false, [false, true, true]⟩, ⟨false, [true, true, true]⟩),
  (⟨false, [true, false, false]⟩, ⟨false, [false, true, false]⟩),
  (⟨false, [true, false, false]⟩, ⟨false, [false, true, true]⟩),
  (⟨false, [true, false, true]⟩, ⟨false, [false, true, false]⟩),
  (⟨false, [true, false, true]⟩, ⟨false, [false, true, true]⟩),
  (⟨false, [true, true, false]⟩, ⟨false, [true, false, false]⟩),
  (⟨false, [true, true, false]⟩, ⟨false, [true, false, true]⟩),
  (⟨false, [true, true, true]⟩, ⟨false, [true, false, false]⟩),
  (⟨false, [true, true, true]⟩, ⟨false, [true, false, true]⟩),
  (⟨true, [false, false, false]⟩, ⟨true, [true, true, false]⟩),
  (⟨true, [false, false, false]⟩, ⟨true, [true, true, true]⟩),
  (⟨true, [false, false, true]⟩, ⟨true, [true, true, false]⟩),
  (⟨true, [false, false, true]⟩, ⟨true, [true, true, true]⟩),
  (⟨true, [false, true, false]⟩, ⟨true, [false, false, false]⟩),
  (⟨true, [false, true, false]⟩, ⟨true, [false, false, true]⟩),
  (⟨true, [false, true, true]⟩, ⟨true, [false, false, false]⟩),
  (⟨true, [false, true, true]⟩, ⟨true, [false, false, true]⟩),
  (⟨true, [true, false, false]⟩, ⟨true, [true, false, false]⟩),
  (⟨true, [true, false, false]⟩, ⟨true, [true, false, true]⟩),
  (⟨true, [true, false, true]⟩, ⟨true, [true, false, false]⟩),
  (⟨true, [true, false, true]⟩, ⟨true, [true, false, true]⟩),
  (⟨true, [true, true, false]⟩, ⟨true, [false, true, false]⟩),
  (⟨true, [true, true, false]⟩, ⟨true, [false, true, true]⟩),
  (⟨true, [true, true, true]⟩, ⟨true, [false, true, false]⟩),
  (⟨true, [true, true, true]⟩, ⟨true, [false, true, true]⟩)]

def inV28806 (β β' : CL) : Bool := Vlist.any (fun p => beqCL p.1 β && beqCL p.2 β')

theorem vtor28806 : ∀ s t : Bool, inV28806 (tcA P28806 td28806 s t) (tcB P28806 td28806 s t) = true
  | false, false => rfl
  | true, false => rfl
  | false, true => rfl
  | true, true => rfl

def invChk (c c' : CL) : Bool :=
  allCL 3 (fun β => allCL 3 (fun β' => beqB (inV28806 (cxor β c) (cxor β' c')) (inV28806 β β')))

theorem inv_of_chk (c c' : CL) (h : invChk c c' = true) :
    ∀ β β' : CL, WF P28806 β → WF P28806 β' → inV28806 (cxor β c) (cxor β' c') = inV28806 β β' := fun β β' w w' =>
  beqB_eq _ _ (allCL_app P28806 _ (allCL_app P28806 _ h β w) β' w')

theorem ne_ofNat (k : Nat) : Int.ofNat (k + 1) ≠ 0 := fun h => Nat.noConfusion (Int.ofNat.inj h)

-- point 1: x = -6
def tp1 : TP := ⟨PtCert.mkQ (-6) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (70560) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨true, [true, true, false]⟩, ⟨true, [false, true, false]⟩⟩
theorem ok1 : TPok n28806 P28806 inV28806 tp1 :=
  ⟨onE_of_intZ 28806 _ _ rfl, nd_ofZ 28806 _ rfl rfl rfl,
   hc_of_intZ 28806 P28806 _ (PtCert.mkQ (1) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (98) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 2: x = 223494
def tp2 : TP := ⟨PtCert.mkQ (223494) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (104775840) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨false, [true, true, false]⟩, ⟨false, [true, false, false]⟩⟩
theorem ok2 : TPok n28806 P28806 inV28806 tp2 :=
  ⟨onE_of_intZ 28806 _ _ rfl, nd_ofZ 28806 _ rfl rfl rfl,
   hc_of_intZ 28806 P28806 _ (PtCert.mkQ (193) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (312) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 3: x = -7738178/289
def tp3 : TP := ⟨PtCert.mkQ (-7738178) 289 (Nat.succ_pos 288) (84) (-2249159) rfl, PtCert.mkQ (8540100296) 4913 (Nat.succ_pos 4912) (271) (-471070055) rfl, ⟨true, [true, false, false]⟩, ⟨true, [true, false, false]⟩⟩
theorem ok3 : TPok n28806 P28806 inV28806 tp3 :=
  ⟨onE_of_intZ 28806 _ _ rfl, nd_ofZ 28806 _ rfl rfl rfl,
   hc_of_intZ 28806 P28806 _ (PtCert.mkQ (1967) 17 (Nat.succ_pos 16) (-7) (810) rfl) (PtCert.mkQ (2834) 17 (Nat.succ_pos 16) (-7) (1167) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 4: x = 11527201/400
def tp4 : TP := ⟨PtCert.mkQ (11527201) 400 (Nat.succ_pos 399) (1) (-28818) rfl, PtCert.mkQ (-1129430449) 8000 (Nat.succ_pos 7999) (-3951) (557797463) rfl, ⟨false, [false, false, true]⟩, ⟨false, [false, false, true]⟩⟩
theorem ok4 : TPok n28806 P28806 inV28806 tp4 :=
  ⟨onE_of_intZ 28806 _ _ rfl, nd_ofZ 28806 _ rfl rfl rfl,
   hc_of_intZ 28806 P28806 _ (PtCert.mkQ (49) 20 (Nat.succ_pos 19) (9) (-22) rfl) (PtCert.mkQ (1) 20 (Nat.succ_pos 19) (1) (0) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

end TP28806

#print axioms TP28806.beqB_eq
#print axioms TP28806.vtor28806
#print axioms TP28806.inv_of_chk
#print axioms TP28806.ne_ofNat
#print axioms TP28806.ok1
#print axioms TP28806.ok2
#print axioms TP28806.ok3
#print axioms TP28806.ok4
