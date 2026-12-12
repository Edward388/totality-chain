/-
  bsd/TP114086.lean — T39 (goal G289f-4h-5e2/5e3): the image V of E_114086 (32 classes: three Rank3Cert points and E[2])
  and five translation points away from E[2] whose first coordinates span all 32 sign/prime classes, with their
  certificates (points and square roots from tools/g289f4h_tp.py, a computation tool; everything is rechecked here by rfl).
    beqB, beqL, beqCL, inV114086    V-membership by Boolean comparison (no decidability instances)
    vtor114086                       the classes of E[2] lie in V
    tp1 … tp5, ok1 … ok5           the translation points and AssembleN.TPok for each
  Lean 4 core plus bsd/AssembleN, bsd/Tor114086, bsd/PtCertZ.
-/
import bsd.AssembleN
import bsd.Tor114086
import bsd.PtCertZ

set_option maxRecDepth 100000

namespace TP114086
open DetChain LibRing LibRat LibInt QModel QCls SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN
  QModelZ TorGen Tor114086 AssembleN PtCertZ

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
  (⟨false, [false, true, false, false]⟩, ⟨false, [true, false, true, false]⟩),
  (⟨false, [false, true, false, false]⟩, ⟨false, [true, false, true, true]⟩),
  (⟨false, [false, true, false, true]⟩, ⟨false, [true, false, true, false]⟩),
  (⟨false, [false, true, false, true]⟩, ⟨false, [true, false, true, true]⟩),
  (⟨false, [true, false, true, false]⟩, ⟨false, [false, false, true, false]⟩),
  (⟨false, [true, false, true, false]⟩, ⟨false, [false, false, true, true]⟩),
  (⟨false, [true, false, true, true]⟩, ⟨false, [false, false, true, false]⟩),
  (⟨false, [true, false, true, true]⟩, ⟨false, [false, false, true, true]⟩),
  (⟨false, [true, true, true, false]⟩, ⟨false, [true, false, false, false]⟩),
  (⟨false, [true, true, true, false]⟩, ⟨false, [true, false, false, true]⟩),
  (⟨false, [true, true, true, true]⟩, ⟨false, [true, false, false, false]⟩),
  (⟨false, [true, true, true, true]⟩, ⟨false, [true, false, false, true]⟩),
  (⟨true, [false, false, false, false]⟩, ⟨true, [true, true, true, false]⟩),
  (⟨true, [false, false, false, false]⟩, ⟨true, [true, true, true, true]⟩),
  (⟨true, [false, false, false, true]⟩, ⟨true, [true, true, true, false]⟩),
  (⟨true, [false, false, false, true]⟩, ⟨true, [true, true, true, true]⟩),
  (⟨true, [false, true, false, false]⟩, ⟨true, [false, true, false, false]⟩),
  (⟨true, [false, true, false, false]⟩, ⟨true, [false, true, false, true]⟩),
  (⟨true, [false, true, false, true]⟩, ⟨true, [false, true, false, false]⟩),
  (⟨true, [false, true, false, true]⟩, ⟨true, [false, true, false, true]⟩),
  (⟨true, [true, false, true, false]⟩, ⟨true, [true, true, false, false]⟩),
  (⟨true, [true, false, true, false]⟩, ⟨true, [true, true, false, true]⟩),
  (⟨true, [true, false, true, true]⟩, ⟨true, [true, true, false, false]⟩),
  (⟨true, [true, false, true, true]⟩, ⟨true, [true, true, false, true]⟩),
  (⟨true, [true, true, true, false]⟩, ⟨true, [false, true, true, false]⟩),
  (⟨true, [true, true, true, false]⟩, ⟨true, [false, true, true, true]⟩),
  (⟨true, [true, true, true, true]⟩, ⟨true, [false, true, true, false]⟩),
  (⟨true, [true, true, true, true]⟩, ⟨true, [false, true, true, true]⟩)]

def inV114086 (β β' : CL) : Bool := Vlist.any (fun p => beqCL p.1 β && beqCL p.2 β')

theorem vtor114086 : ∀ s t : Bool, inV114086 (tcA P114086 td114086 s t) (tcB P114086 td114086 s t) = true
  | false, false => rfl
  | true, false => rfl
  | false, true => rfl
  | true, true => rfl

def invChk (c c' : CL) : Bool :=
  allCL 4 (fun β => allCL 4 (fun β' => beqB (inV114086 (cxor β c) (cxor β' c')) (inV114086 β β')))

theorem inv_of_chk (c c' : CL) (h : invChk c c' = true) :
    ∀ β β' : CL, WF P114086 β → WF P114086 β' → inV114086 (cxor β c) (cxor β' c') = inV114086 β β' := fun β β' w w' =>
  beqB_eq _ _ (allCL_app P114086 _ (allCL_app P114086 _ h β w) β' w')

theorem ne_ofNat (k : Nat) : Int.ofNat (k + 1) ≠ 0 := fun h => Nat.noConfusion (Int.ofNat.inj h)

-- point 1: x = 128122
def tp1 : TP := ⟨PtCert.mkQ (128122) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (20870256) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨false, [true, false, true, false]⟩, ⟨false, [false, false, true, false]⟩⟩
theorem ok1 : TPok n114086 P114086 inV114086 tp1 :=
  ⟨onE_of_intZ 114086 _ _ rfl, nd_ofZ 114086 _ rfl rfl rfl,
   hc_of_intZ 114086 P114086 _ (PtCert.mkQ (47) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (22) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 2: x = -348103/4
def tp2 : TP := ⟨PtCert.mkQ (-348103) 4 (Nat.succ_pos 3) (-1) (87026) rfl, PtCert.mkQ (174099891) 8 (Nat.succ_pos 7) (3) (-65287459) rfl, ⟨true, [false, true, false, false]⟩, ⟨true, [false, true, false, false]⟩⟩
theorem ok2 : TPok n114086 P114086 inV114086 tp2 :=
  ⟨onE_of_intZ 114086 _ _ rfl, nd_ofZ 114086 _ rfl rfl rfl,
   hc_of_intZ 114086 P114086 _ (PtCert.mkQ (223) 2 (Nat.succ_pos 1) (1) (-111) rfl) (PtCert.mkQ (339) 2 (Nat.succ_pos 1) (1) (-169) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 3: x = 1507072/9
def tp3 : TP := ⟨PtCert.mkQ (1507072) 9 (Nat.succ_pos 8) (-2) (334905) rfl, PtCert.mkQ (1354292576) 27 (Nat.succ_pos 26) (-10) (501589843) rfl, ⟨false, [false, true, false, false]⟩, ⟨false, [true, false, true, false]⟩⟩
theorem ok3 : TPok n114086 P114086 inV114086 tp3 :=
  ⟨onE_of_intZ 114086 _ _ rfl, nd_ofZ 114086 _ rfl rfl rfl,
   hc_of_intZ 114086 P114086 _ (PtCert.mkQ (464) 3 (Nat.succ_pos 2) (-1) (155) rfl) (PtCert.mkQ (91) 3 (Nat.succ_pos 2) (1) (-30) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 4: x = -238007/36
def tp4 : TP := ⟨PtCert.mkQ (-238007) 36 (Nat.succ_pos 35) (-13) (85947) rfl, PtCert.mkQ (-2000319013) 216 (Nat.succ_pos 215) (-35) (324125766) rfl, ⟨true, [false, true, false, true]⟩, ⟨true, [false, true, false, true]⟩⟩
theorem ok4 : TPok n114086 P114086 inV114086 tp4 :=
  ⟨onE_of_intZ 114086 _ _ rfl, nd_ofZ 114086 _ rfl rfl rfl,
   hc_of_intZ 114086 P114086 _ (PtCert.mkQ (11) 6 (Nat.succ_pos 5) (-1) (2) rfl) (PtCert.mkQ (47) 6 (Nat.succ_pos 5) (-1) (8) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

end TP114086

#print axioms TP114086.beqB_eq
#print axioms TP114086.vtor114086
#print axioms TP114086.inv_of_chk
#print axioms TP114086.ne_ofNat
#print axioms TP114086.ok1
#print axioms TP114086.ok2
#print axioms TP114086.ok3
#print axioms TP114086.ok4
