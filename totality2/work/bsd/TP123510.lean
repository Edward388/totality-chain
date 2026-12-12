/-
  bsd/TP123510.lean — T39 (goal G289f-4h-5e2/5e3): the image V of E_123510 (32 classes: three Rank3Cert points and E[2])
  and five translation points away from E[2] whose first coordinates span all 32 sign/prime classes, with their
  certificates (points and square roots from tools/g289f4h_tp.py, a computation tool; everything is rechecked here by rfl).
    beqB, beqL, beqCL, inV123510    V-membership by Boolean comparison (no decidability instances)
    vtor123510                       the classes of E[2] lie in V
    tp1 … tp5, ok1 … ok5           the translation points and AssembleN.TPok for each
  Lean 4 core plus bsd/AssembleN, bsd/Tor123510, bsd/PtCertZ.
-/
import bsd.AssembleN
import bsd.Tor123510
import bsd.PtCertZ

set_option maxRecDepth 100000

namespace TP123510
open DetChain LibRing LibRat LibInt QModel QCls SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN
  QModelZ TorGen Tor123510 AssembleN PtCertZ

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
  (⟨false, [false, false, false, false, true]⟩, ⟨false, [true, true, false, false, false]⟩),
  (⟨false, [false, false, true, true, false]⟩, ⟨false, [true, false, false, false, true]⟩),
  (⟨false, [false, false, true, true, true]⟩, ⟨false, [false, true, false, false, true]⟩),
  (⟨false, [false, true, false, true, false]⟩, ⟨false, [false, true, false, true, true]⟩),
  (⟨false, [false, true, false, true, true]⟩, ⟨false, [true, false, false, true, true]⟩),
  (⟨false, [false, true, true, false, false]⟩, ⟨false, [true, true, false, true, false]⟩),
  (⟨false, [false, true, true, false, true]⟩, ⟨false, [false, false, false, true, false]⟩),
  (⟨false, [true, false, false, true, false]⟩, ⟨false, [true, false, false, true, false]⟩),
  (⟨false, [true, false, false, true, true]⟩, ⟨false, [false, true, false, true, false]⟩),
  (⟨false, [true, false, true, false, false]⟩, ⟨false, [false, false, false, true, true]⟩),
  (⟨false, [true, false, true, false, true]⟩, ⟨false, [true, true, false, true, true]⟩),
  (⟨false, [true, true, false, false, false]⟩, ⟨false, [true, true, false, false, true]⟩),
  (⟨false, [true, true, false, false, true]⟩, ⟨false, [false, false, false, false, true]⟩),
  (⟨false, [true, true, true, true, false]⟩, ⟨false, [false, true, false, false, false]⟩),
  (⟨false, [true, true, true, true, true]⟩, ⟨false, [true, false, false, false, false]⟩),
  (⟨true, [false, false, false, false, false]⟩, ⟨true, [true, true, true, true, true]⟩),
  (⟨true, [false, false, false, false, true]⟩, ⟨true, [false, false, true, true, true]⟩),
  (⟨true, [false, false, true, true, false]⟩, ⟨true, [false, true, true, true, false]⟩),
  (⟨true, [false, false, true, true, true]⟩, ⟨true, [true, false, true, true, false]⟩),
  (⟨true, [false, true, false, true, false]⟩, ⟨true, [true, false, true, false, false]⟩),
  (⟨true, [false, true, false, true, true]⟩, ⟨true, [false, true, true, false, false]⟩),
  (⟨true, [false, true, true, false, false]⟩, ⟨true, [false, false, true, false, true]⟩),
  (⟨true, [false, true, true, false, true]⟩, ⟨true, [true, true, true, false, true]⟩),
  (⟨true, [true, false, false, true, false]⟩, ⟨true, [false, true, true, false, true]⟩),
  (⟨true, [true, false, false, true, true]⟩, ⟨true, [true, false, true, false, true]⟩),
  (⟨true, [true, false, true, false, false]⟩, ⟨true, [true, true, true, false, false]⟩),
  (⟨true, [true, false, true, false, true]⟩, ⟨true, [false, false, true, false, false]⟩),
  (⟨true, [true, true, false, false, false]⟩, ⟨true, [false, false, true, true, false]⟩),
  (⟨true, [true, true, false, false, true]⟩, ⟨true, [true, true, true, true, false]⟩),
  (⟨true, [true, true, true, true, false]⟩, ⟨true, [true, false, true, true, true]⟩),
  (⟨true, [true, true, true, true, true]⟩, ⟨true, [false, true, true, true, true]⟩)]

def inV123510 (β β' : CL) : Bool := Vlist.any (fun p => beqCL p.1 β && beqCL p.2 β')

theorem vtor123510 : ∀ s t : Bool, inV123510 (tcA P123510 td123510 s t) (tcB P123510 td123510 s t) = true
  | false, false => rfl
  | true, false => rfl
  | false, true => rfl
  | true, true => rfl

def invChk (c c' : CL) : Bool :=
  allCL 5 (fun β => allCL 5 (fun β' => beqB (inV123510 (cxor β c) (cxor β' c')) (inV123510 β β')))

theorem inv_of_chk (c c' : CL) (h : invChk c c' = true) :
    ∀ β β' : CL, WF P123510 β → WF P123510 β' → inV123510 (cxor β c) (cxor β' c') = inV123510 β β' := fun β β' w w' =>
  beqB_eq _ _ (allCL_app P123510 _ (allCL_app P123510 _ h β w) β' w')

theorem ne_ofNat (k : Nat) : Int.ofNat (k + 1) ≠ 0 := fun h => Nat.noConfusion (Int.ofNat.inj h)

-- point 1: x = -15210
def tp1 : TP := ⟨PtCert.mkQ (-15210) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (15116400) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨true, [true, false, true, false, false]⟩, ⟨true, [true, true, true, false, false]⟩⟩
theorem ok1 : TPok n123510 P123510 inV123510 tp1 :=
  ⟨onE_of_intZ 123510 _ _ rfl, nd_ofZ 123510 _ rfl rfl rfl,
   hc_of_intZ 123510 P123510 _ (PtCert.mkQ (39) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (68) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 2: x = 192246
def tp2 : TP := ⟨PtCert.mkQ (192246) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (64594656) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨false, [true, true, false, false, false]⟩, ⟨false, [true, true, false, false, true]⟩⟩
theorem ok2 : TPok n123510 P123510 inV123510 tp2 :=
  ⟨onE_of_intZ 123510 _ _ rfl, nd_ofZ 123510 _ rfl rfl rfl,
   hc_of_intZ 123510 P123510 _ (PtCert.mkQ (179) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (8) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 3: x = -79350
def tp3 : TP := ⟨PtCert.mkQ (-79350) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (26661600) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨true, [true, true, false, false, false]⟩, ⟨true, [false, false, true, true, false]⟩⟩
theorem ok3 : TPok n123510 P123510 inV123510 tp3 :=
  ⟨onE_of_intZ 123510 _ _ rfl, nd_ofZ 123510 _ rfl rfl rfl,
   hc_of_intZ 123510 P123510 _ (PtCert.mkQ (115) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (42) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 4: x = 8966826
def tp4 : TP := ⟨PtCert.mkQ (8966826) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (-26848307376) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨false, [true, false, false, true, true]⟩, ⟨false, [false, true, false, true, false]⟩⟩
theorem ok4 : TPok n123510 P123510 inV123510 tp4 :=
  ⟨onE_of_intZ 123510 _ _ rfl, nd_ofZ 123510 _ rfl rfl rfl,
   hc_of_intZ 123510 P123510 _ (PtCert.mkQ (33) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (358) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 5: x = 672296076/25
def tp5 : TP := ⟨PtCert.mkQ (672296076) 25 (Nat.succ_pos 24) (1) (-26891843) rfl, PtCert.mkQ (17431561160676) 125 (Nat.succ_pos 124) (-49) (6833171974985) rfl, ⟨false, [false, false, false, false, true]⟩, ⟨false, [true, true, false, false, false]⟩⟩
theorem ok5 : TPok n123510 P123510 inV123510 tp5 :=
  ⟨onE_of_intZ 123510 _ _ rfl, nd_ofZ 123510 _ rfl rfl rfl,
   hc_of_intZ 123510 P123510 _ (PtCert.mkQ (1938) 5 (Nat.succ_pos 4) (2) (-775) rfl) (PtCert.mkQ (10561) 5 (Nat.succ_pos 4) (1) (-2112) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

end TP123510

#print axioms TP123510.beqB_eq
#print axioms TP123510.vtor123510
#print axioms TP123510.inv_of_chk
#print axioms TP123510.ne_ofNat
#print axioms TP123510.ok1
#print axioms TP123510.ok2
#print axioms TP123510.ok3
#print axioms TP123510.ok4
#print axioms TP123510.ok5
