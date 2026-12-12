/-
  bsd/TP115102.lean — T39 (goal G289f-4h-5e2/5e3): the image V of E_115102 (32 classes: three Rank3Cert points and E[2])
  and five translation points away from E[2] whose first coordinates span all 32 sign/prime classes, with their
  certificates (points and square roots from tools/g289f4h_tp.py, a computation tool; everything is rechecked here by rfl).
    beqB, beqL, beqCL, inV115102    V-membership by Boolean comparison (no decidability instances)
    vtor115102                       the classes of E[2] lie in V
    tp1 … tp5, ok1 … ok5           the translation points and AssembleN.TPok for each
  Lean 4 core plus bsd/AssembleN, bsd/Tor115102, bsd/PtCertZ.
-/
import bsd.AssembleN
import bsd.Tor115102
import bsd.PtCertZ

set_option maxRecDepth 100000

namespace TP115102
open DetChain LibRing LibRat LibInt QModel QCls SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN
  QModelZ TorGen Tor115102 AssembleN PtCertZ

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
  (⟨false, [false, true, false, false]⟩, ⟨false, [false, true, true, false]⟩),
  (⟨false, [false, true, false, false]⟩, ⟨false, [false, true, true, true]⟩),
  (⟨false, [false, true, false, true]⟩, ⟨false, [false, true, true, false]⟩),
  (⟨false, [false, true, false, true]⟩, ⟨false, [false, true, true, true]⟩),
  (⟨false, [true, false, true, false]⟩, ⟨false, [true, true, true, false]⟩),
  (⟨false, [true, false, true, false]⟩, ⟨false, [true, true, true, true]⟩),
  (⟨false, [true, false, true, true]⟩, ⟨false, [true, true, true, false]⟩),
  (⟨false, [true, false, true, true]⟩, ⟨false, [true, true, true, true]⟩),
  (⟨false, [true, true, true, false]⟩, ⟨false, [true, false, false, false]⟩),
  (⟨false, [true, true, true, false]⟩, ⟨false, [true, false, false, true]⟩),
  (⟨false, [true, true, true, true]⟩, ⟨false, [true, false, false, false]⟩),
  (⟨false, [true, true, true, true]⟩, ⟨false, [true, false, false, true]⟩),
  (⟨true, [false, false, false, false]⟩, ⟨true, [true, true, true, false]⟩),
  (⟨true, [false, false, false, false]⟩, ⟨true, [true, true, true, true]⟩),
  (⟨true, [false, false, false, true]⟩, ⟨true, [true, true, true, false]⟩),
  (⟨true, [false, false, false, true]⟩, ⟨true, [true, true, true, true]⟩),
  (⟨true, [false, true, false, false]⟩, ⟨true, [true, false, false, false]⟩),
  (⟨true, [false, true, false, false]⟩, ⟨true, [true, false, false, true]⟩),
  (⟨true, [false, true, false, true]⟩, ⟨true, [true, false, false, false]⟩),
  (⟨true, [false, true, false, true]⟩, ⟨true, [true, false, false, true]⟩),
  (⟨true, [true, false, true, false]⟩, ⟨true, [false, false, false, false]⟩),
  (⟨true, [true, false, true, false]⟩, ⟨true, [false, false, false, true]⟩),
  (⟨true, [true, false, true, true]⟩, ⟨true, [false, false, false, false]⟩),
  (⟨true, [true, false, true, true]⟩, ⟨true, [false, false, false, true]⟩),
  (⟨true, [true, true, true, false]⟩, ⟨true, [false, true, true, false]⟩),
  (⟨true, [true, true, true, false]⟩, ⟨true, [false, true, true, true]⟩),
  (⟨true, [true, true, true, true]⟩, ⟨true, [false, true, true, false]⟩),
  (⟨true, [true, true, true, true]⟩, ⟨true, [false, true, true, true]⟩)]

def inV115102 (β β' : CL) : Bool := Vlist.any (fun p => beqCL p.1 β && beqCL p.2 β')

theorem vtor115102 : ∀ s t : Bool, inV115102 (tcA P115102 td115102 s t) (tcB P115102 td115102 s t) = true
  | false, false => rfl
  | true, false => rfl
  | false, true => rfl
  | true, true => rfl

def invChk (c c' : CL) : Bool :=
  allCL 4 (fun β => allCL 4 (fun β' => beqB (inV115102 (cxor β c) (cxor β' c')) (inV115102 β β')))

theorem inv_of_chk (c c' : CL) (h : invChk c c' = true) :
    ∀ β β' : CL, WF P115102 β → WF P115102 β' → inV115102 (cxor β c) (cxor β' c') = inV115102 β β' := fun β β' w w' =>
  beqB_eq _ _ (allCL_app P115102 _ (allCL_app P115102 _ h β w) β' w')

theorem ne_ofNat (k : Nat) : Int.ofNat (k + 1) ≠ 0 := fun h => Nat.noConfusion (Int.ofNat.inj h)

-- point 1: x = -96148
def tp1 : TP := ⟨PtCert.mkQ (-96148) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (19620900) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨true, [false, true, false, false]⟩, ⟨true, [true, false, false, false]⟩⟩
theorem ok1 : TPok n115102 P115102 inV115102 tp1 :=
  ⟨onE_of_intZ 115102 _ _ rfl, nd_ofZ 115102 _ rfl rfl rfl,
   hc_of_intZ 115102 P115102 _ (PtCert.mkQ (86) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (325) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 2: x = 4501793/16
def tp2 : TP := ⟨PtCert.mkQ (4501793) 16 (Nat.succ_pos 15) (1) (-281362) rfl, PtCert.mkQ (8715827505) 64 (Nat.succ_pos 63) (17) (-2315141681) rfl, ⟨false, [false, false, false, true]⟩, ⟨false, [false, false, false, false]⟩⟩
theorem ok2 : TPok n115102 P115102 inV115102 tp2 :=
  ⟨onE_of_intZ 115102 _ _ rfl, nd_ofZ 115102 _ rfl rfl rfl,
   hc_of_intZ 115102 P115102 _ (PtCert.mkQ (139) 4 (Nat.succ_pos 3) (-1) (35) rfl) (PtCert.mkQ (1631) 4 (Nat.succ_pos 3) (-1) (408) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 3: x = 13449150/49
def tp3 : TP := ⟨PtCert.mkQ (13449150) 49 (Nat.succ_pos 48) (-20) (5489449) rfl, PtCert.mkQ (-44775725280) 343 (Nat.succ_pos 342) (-92) (12009815527) rfl, ⟨false, [true, true, true, false]⟩, ⟨false, [true, false, false, false]⟩⟩
theorem ok3 : TPok n115102 P115102 inV115102 tp3 :=
  ⟨onE_of_intZ 115102 _ _ rfl, nd_ofZ 115102 _ rfl rfl rfl,
   hc_of_intZ 115102 P115102 _ (PtCert.mkQ (165) 7 (Nat.succ_pos 6) (2) (-47) rfl) (PtCert.mkQ (1976) 7 (Nat.succ_pos 6) (-3) (847) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 4: x = 254778277/1849
def tp4 : TP := ⟨PtCert.mkQ (254778277) 1849 (Nat.succ_pos 1848) (583) (-80333010) rfl, PtCert.mkQ (2235679380675) 79507 (Nat.succ_pos 79506) (15015) (-422210948732) rfl, ⟨false, [false, true, false, false]⟩, ⟨false, [false, true, true, true]⟩⟩
theorem ok4 : TPok n115102 P115102 inV115102 tp4 :=
  ⟨onE_of_intZ 115102 _ _ rfl, nd_ofZ 115102 _ rfl rfl rfl,
   hc_of_intZ 115102 P115102 _ (PtCert.mkQ (4427) 43 (Nat.succ_pos 42) (21) (-2162) rfl) (PtCert.mkQ (27) 43 (Nat.succ_pos 42) (8) (-5) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

end TP115102

#print axioms TP115102.beqB_eq
#print axioms TP115102.vtor115102
#print axioms TP115102.inv_of_chk
#print axioms TP115102.ne_ofNat
#print axioms TP115102.ok1
#print axioms TP115102.ok2
#print axioms TP115102.ok3
#print axioms TP115102.ok4
