/-
  bsd/TP181589.lean — T39 (goal G289f-4h-5e2/5e3): the image V of E_181589 (32 classes: three Rank3Cert points and E[2])
  and five translation points away from E[2] whose first coordinates span all 32 sign/prime classes, with their
  certificates (points and square roots from tools/g289f4h_tp.py, a computation tool; everything is rechecked here by rfl).
    beqB, beqL, beqCL, inV181589    V-membership by Boolean comparison (no decidability instances)
    vtor181589                       the classes of E[2] lie in V
    tp1 … tp5, ok1 … ok5           the translation points and AssembleN.TPok for each
  Lean 4 core plus bsd/AssembleN, bsd/Tor181589, bsd/PtCertZ.
-/
import bsd.AssembleN
import bsd.Tor181589
import bsd.PtCertZ

set_option maxRecDepth 100000

namespace TP181589
open DetChain LibRing LibRat LibInt QModel QCls SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN
  QModelZ TorGen Tor181589 AssembleN PtCertZ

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
  (⟨false, [false, false, true, false]⟩, ⟨false, [true, false, false, true]⟩),
  (⟨false, [false, false, true, false]⟩, ⟨false, [true, true, false, true]⟩),
  (⟨false, [false, false, true, true]⟩, ⟨false, [true, false, false, false]⟩),
  (⟨false, [false, false, true, true]⟩, ⟨false, [true, true, false, false]⟩),
  (⟨false, [false, true, false, false]⟩, ⟨false, [false, false, false, false]⟩),
  (⟨false, [false, true, false, false]⟩, ⟨false, [false, true, false, false]⟩),
  (⟨false, [false, true, false, true]⟩, ⟨false, [false, false, false, true]⟩),
  (⟨false, [false, true, false, true]⟩, ⟨false, [false, true, false, true]⟩),
  (⟨false, [false, true, true, false]⟩, ⟨false, [true, false, false, true]⟩),
  (⟨false, [false, true, true, false]⟩, ⟨false, [true, true, false, true]⟩),
  (⟨false, [false, true, true, true]⟩, ⟨false, [true, false, false, false]⟩),
  (⟨false, [false, true, true, true]⟩, ⟨false, [true, true, false, false]⟩),
  (⟨true, [false, false, false, false]⟩, ⟨true, [false, false, true, true]⟩),
  (⟨true, [false, false, false, false]⟩, ⟨true, [false, true, true, true]⟩),
  (⟨true, [false, false, false, true]⟩, ⟨true, [false, false, true, false]⟩),
  (⟨true, [false, false, false, true]⟩, ⟨true, [false, true, true, false]⟩),
  (⟨true, [false, false, true, false]⟩, ⟨true, [true, false, true, false]⟩),
  (⟨true, [false, false, true, false]⟩, ⟨true, [true, true, true, false]⟩),
  (⟨true, [false, false, true, true]⟩, ⟨true, [true, false, true, true]⟩),
  (⟨true, [false, false, true, true]⟩, ⟨true, [true, true, true, true]⟩),
  (⟨true, [false, true, false, false]⟩, ⟨true, [false, false, true, true]⟩),
  (⟨true, [false, true, false, false]⟩, ⟨true, [false, true, true, true]⟩),
  (⟨true, [false, true, false, true]⟩, ⟨true, [false, false, true, false]⟩),
  (⟨true, [false, true, false, true]⟩, ⟨true, [false, true, true, false]⟩),
  (⟨true, [false, true, true, false]⟩, ⟨true, [true, false, true, false]⟩),
  (⟨true, [false, true, true, false]⟩, ⟨true, [true, true, true, false]⟩),
  (⟨true, [false, true, true, true]⟩, ⟨true, [true, false, true, true]⟩),
  (⟨true, [false, true, true, true]⟩, ⟨true, [true, true, true, true]⟩)]

def inV181589 (β β' : CL) : Bool := Vlist.any (fun p => beqCL p.1 β && beqCL p.2 β')

theorem vtor181589 : ∀ s t : Bool, inV181589 (tcA P181589 td181589 s t) (tcB P181589 td181589 s t) = true
  | false, false => rfl
  | true, false => rfl
  | false, true => rfl
  | true, true => rfl

def invChk (c c' : CL) : Bool :=
  allCL 4 (fun β => allCL 4 (fun β' => beqB (inV181589 (cxor β c) (cxor β' c')) (inV181589 β β')))

theorem inv_of_chk (c c' : CL) (h : invChk c c' = true) :
    ∀ β β' : CL, WF P181589 β → WF P181589 β' → inV181589 (cxor β c) (cxor β' c') = inV181589 β β' := fun β β' w w' =>
  beqB_eq _ _ (allCL_app P181589 _ (allCL_app P181589 _ h β w) β' w')

theorem ne_ofNat (k : Nat) : Int.ofNat (k + 1) ≠ 0 := fun h => Nat.noConfusion (Int.ofNat.inj h)

-- point 1: x = -387
def tp1 : TP := ⟨PtCert.mkQ (-387) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (3572268) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨true, [false, false, true, false]⟩, ⟨true, [true, false, true, false]⟩⟩
theorem ok1 : TPok n181589 P181589 inV181589 tp1 :=
  ⟨onE_of_intZ 181589 _ _ rfl, nd_ofZ 181589 _ rfl rfl rfl,
   hc_of_intZ 181589 P181589 _ (PtCert.mkQ (3) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (46) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 2: x = 8935868/49
def tp2 : TP := ⟨PtCert.mkQ (8935868) 49 (Nat.succ_pos 48) (23) (-4194387) rfl, PtCert.mkQ (-2461054602) 343 (Nat.succ_pos 342) (-155) (1112138377) rfl, ⟨false, [false, true, false, true]⟩, ⟨false, [false, true, false, true]⟩⟩
theorem ok2 : TPok n181589 P181589 inV181589 tp2 :=
  ⟨onE_of_intZ 181589 _ _ rfl, nd_ofZ 181589 _ rfl rfl rfl,
   hc_of_intZ 181589 P181589 _ (PtCert.mkQ (46) 7 (Nat.succ_pos 6) (2) (-13) rfl) (PtCert.mkQ (3) 7 (Nat.succ_pos 6) (-2) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 3: x = 766850347/9
def tp3 : TP := ⟨PtCert.mkQ (766850347) 9 (Nat.succ_pos 8) (1) (-85205594) rfl, PtCert.mkQ (21235619809124) 27 (Nat.succ_pos 26) (-1) (786504437375) rfl, ⟨false, [false, false, true, false]⟩, ⟨false, [true, true, false, true]⟩⟩
theorem ok3 : TPok n181589 P181589 inV181589 tp3 :=
  ⟨onE_of_intZ 181589 _ _ rfl, nd_ofZ 181589 _ rfl rfl rfl,
   hc_of_intZ 181589 P181589 _ (PtCert.mkQ (4223) 3 (Nat.succ_pos 2) (-1) (1408) rfl) (PtCert.mkQ (301) 3 (Nat.succ_pos 2) (1) (-100) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 4: x = -1992135347/77841
def tp4 : TP := ⟨PtCert.mkQ (-1992135347) 77841 (Nat.succ_pos 77840) (22796) (-583403571) rfl, PtCert.mkQ (624598284563468) 21717639 (Nat.succ_pos 21717638) (3338630) (-96018843060801) rfl, ⟨true, [false, true, true, false]⟩, ⟨true, [true, false, true, false]⟩⟩
theorem ok4 : TPok n181589 P181589 inV181589 tp4 :=
  ⟨onE_of_intZ 181589 _ _ rfl, nd_ofZ 181589 _ rfl rfl rfl,
   hc_of_intZ 181589 P181589 _ (PtCert.mkQ (1063) 279 (Nat.succ_pos 278) (100) (-381) rfl) (PtCert.mkQ (13694) 279 (Nat.succ_pos 278) (-97) (4761) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

end TP181589

#print axioms TP181589.beqB_eq
#print axioms TP181589.vtor181589
#print axioms TP181589.inv_of_chk
#print axioms TP181589.ne_ofNat
#print axioms TP181589.ok1
#print axioms TP181589.ok2
#print axioms TP181589.ok3
#print axioms TP181589.ok4
