/-
  bsd/TP143526.lean — T39 (goal G289f-4h-5e2/5e3): the image V of E_143526 (32 classes: three Rank3Cert points and E[2])
  and five translation points away from E[2] whose first coordinates span all 32 sign/prime classes, with their
  certificates (points and square roots from tools/g289f4h_tp.py, a computation tool; everything is rechecked here by rfl).
    beqB, beqL, beqCL, inV143526    V-membership by Boolean comparison (no decidability instances)
    vtor143526                       the classes of E[2] lie in V
    tp1 … tp5, ok1 … ok5           the translation points and AssembleN.TPok for each
  Lean 4 core plus bsd/AssembleN, bsd/Tor143526, bsd/PtCertZ.
-/
import bsd.AssembleN
import bsd.Tor143526
import bsd.PtCertZ

set_option maxRecDepth 100000

namespace TP143526
open DetChain LibRing LibRat LibInt QModel QCls SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN
  QModelZ TorGen Tor143526 AssembleN PtCertZ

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
  (⟨false, [false, false, false, true]⟩, ⟨false, [true, true, false, false]⟩),
  (⟨false, [false, false, true, false]⟩, ⟨false, [true, false, false, true]⟩),
  (⟨false, [false, false, true, true]⟩, ⟨false, [false, true, false, true]⟩),
  (⟨false, [false, true, false, false]⟩, ⟨false, [true, false, true, false]⟩),
  (⟨false, [false, true, false, true]⟩, ⟨false, [false, true, true, false]⟩),
  (⟨false, [false, true, true, false]⟩, ⟨false, [false, false, true, true]⟩),
  (⟨false, [false, true, true, true]⟩, ⟨false, [true, true, true, true]⟩),
  (⟨false, [true, false, false, false]⟩, ⟨false, [false, true, true, true]⟩),
  (⟨false, [true, false, false, true]⟩, ⟨false, [true, false, true, true]⟩),
  (⟨false, [true, false, true, false]⟩, ⟨false, [true, true, true, false]⟩),
  (⟨false, [true, false, true, true]⟩, ⟨false, [false, false, true, false]⟩),
  (⟨false, [true, true, false, false]⟩, ⟨false, [true, true, false, true]⟩),
  (⟨false, [true, true, false, true]⟩, ⟨false, [false, false, false, true]⟩),
  (⟨false, [true, true, true, false]⟩, ⟨false, [false, true, false, false]⟩),
  (⟨false, [true, true, true, true]⟩, ⟨false, [true, false, false, false]⟩),
  (⟨true, [false, false, false, false]⟩, ⟨true, [true, true, true, true]⟩),
  (⟨true, [false, false, false, true]⟩, ⟨true, [false, false, true, true]⟩),
  (⟨true, [false, false, true, false]⟩, ⟨true, [false, true, true, false]⟩),
  (⟨true, [false, false, true, true]⟩, ⟨true, [true, false, true, false]⟩),
  (⟨true, [false, true, false, false]⟩, ⟨true, [false, true, false, true]⟩),
  (⟨true, [false, true, false, true]⟩, ⟨true, [true, false, false, true]⟩),
  (⟨true, [false, true, true, false]⟩, ⟨true, [true, true, false, false]⟩),
  (⟨true, [false, true, true, true]⟩, ⟨true, [false, false, false, false]⟩),
  (⟨true, [true, false, false, false]⟩, ⟨true, [true, false, false, false]⟩),
  (⟨true, [true, false, false, true]⟩, ⟨true, [false, true, false, false]⟩),
  (⟨true, [true, false, true, false]⟩, ⟨true, [false, false, false, true]⟩),
  (⟨true, [true, false, true, true]⟩, ⟨true, [true, true, false, true]⟩),
  (⟨true, [true, true, false, false]⟩, ⟨true, [false, false, true, false]⟩),
  (⟨true, [true, true, false, true]⟩, ⟨true, [true, true, true, false]⟩),
  (⟨true, [true, true, true, false]⟩, ⟨true, [true, false, true, true]⟩),
  (⟨true, [true, true, true, true]⟩, ⟨true, [false, true, true, true]⟩)]

def inV143526 (β β' : CL) : Bool := Vlist.any (fun p => beqCL p.1 β && beqCL p.2 β')

theorem vtor143526 : ∀ s t : Bool, inV143526 (tcA P143526 td143526 s t) (tcB P143526 td143526 s t) = true
  | false, false => rfl
  | true, false => rfl
  | false, true => rfl
  | true, true => rfl

def invChk (c c' : CL) : Bool :=
  allCL 4 (fun β => allCL 4 (fun β' => beqB (inV143526 (cxor β c) (cxor β' c')) (inV143526 β β')))

theorem inv_of_chk (c c' : CL) (h : invChk c c' = true) :
    ∀ β β' : CL, WF P143526 β → WF P143526 β' → inV143526 (cxor β c) (cxor β' c') = inV143526 β β' := fun β β' w w' =>
  beqB_eq _ _ (allCL_app P143526 _ (allCL_app P143526 _ h β w) β' w')

theorem ne_ofNat (k : Nat) : Int.ofNat (k + 1) ≠ 0 := fun h => Nat.noConfusion (Int.ofNat.inj h)

-- point 1: x = -54150
def tp1 : TP := ⟨PtCert.mkQ (-54150) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (30930480) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨true, [true, true, false, false]⟩, ⟨true, [false, false, true, false]⟩⟩
theorem ok1 : TPok n143526 P143526 inV143526 tp1 :=
  ⟨onE_of_intZ 143526 _ _ rfl, nd_ofZ 143526 _ rfl rfl rfl,
   hc_of_intZ 143526 P143526 _ (PtCert.mkQ (95) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (102) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 2: x = 251826
def tp2 : TP := ⟨PtCert.mkQ (251826) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (103838040) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨false, [true, true, true, false]⟩, ⟨false, [false, true, false, false]⟩⟩
theorem ok2 : TPok n143526 P143526 inV143526 tp2 :=
  ⟨onE_of_intZ 143526 _ _ rfl, nd_ofZ 143526 _ rfl rfl rfl,
   hc_of_intZ 143526 P143526 _ (PtCert.mkQ (47) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (190) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 3: x = 9510486/25
def tp3 : TP := ⟨PtCert.mkQ (9510486) 25 (Nat.succ_pos 24) (-9) (3423775) rfl, PtCert.mkQ (27161948016) 125 (Nat.succ_pos 124) (-39) (8474527781) rfl, ⟨false, [true, true, false, false]⟩, ⟨false, [true, true, false, true]⟩⟩
theorem ok3 : TPok n143526 P143526 inV143526 tp3 :=
  ⟨onE_of_intZ 143526 _ _ rfl, nd_ofZ 143526 _ rfl rfl rfl,
   hc_of_intZ 143526 P143526 _ (PtCert.mkQ (1259) 5 (Nat.succ_pos 4) (-1) (252) rfl) (PtCert.mkQ (28) 5 (Nat.succ_pos 4) (2) (-11) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 4: x = 13098636/25
def tp4 : TP := ⟨PtCert.mkQ (13098636) 25 (Nat.succ_pos 24) (-9) (4715509) rfl, PtCert.mkQ (-45593269884) 125 (Nat.succ_pos 124) (14) (-5106446227) rfl, ⟨false, [false, false, false, true]⟩, ⟨false, [true, true, false, false]⟩⟩
theorem ok4 : TPok n143526 P143526 inV143526 tp4 :=
  ⟨onE_of_intZ 143526 _ _ rfl, nd_ofZ 143526 _ rfl rfl rfl,
   hc_of_intZ 143526 P143526 _ (PtCert.mkQ (102) 5 (Nat.succ_pos 4) (-2) (41) rfl) (PtCert.mkQ (1259) 5 (Nat.succ_pos 4) (-1) (252) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 5: x = 215426028/121
def tp5 : TP := ⟨PtCert.mkQ (215426028) 121 (Nat.succ_pos 120) (58) (-103262063) rfl, PtCert.mkQ (-3151602608652) 1331 (Nat.succ_pos 1330) (-293) (693778786127) rfl, ⟨false, [false, true, false, false]⟩, ⟨false, [true, false, true, false]⟩⟩
theorem ok5 : TPok n143526 P143526 inV143526 tp5 :=
  ⟨onE_of_intZ 143526 _ _ rfl, nd_ofZ 143526 _ rfl rfl rfl,
   hc_of_intZ 143526 P143526 _ (PtCert.mkQ (8474) 11 (Nat.succ_pos 10) (3) (-2311) rfl) (PtCert.mkQ (2283) 11 (Nat.succ_pos 10) (2) (-415) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

end TP143526

#print axioms TP143526.beqB_eq
#print axioms TP143526.vtor143526
#print axioms TP143526.inv_of_chk
#print axioms TP143526.ne_ofNat
#print axioms TP143526.ok1
#print axioms TP143526.ok2
#print axioms TP143526.ok3
#print axioms TP143526.ok4
#print axioms TP143526.ok5
