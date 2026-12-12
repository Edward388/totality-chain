/-
  bsd/TP114294.lean — T39 (goal G289f-4h-5e2/5e3): the image V of E_114294 (32 classes: three Rank3Cert points and E[2])
  and five translation points away from E[2] whose first coordinates span all 32 sign/prime classes, with their
  certificates (points and square roots from tools/g289f4h_tp.py, a computation tool; everything is rechecked here by rfl).
    beqB, beqL, beqCL, inV114294    V-membership by Boolean comparison (no decidability instances)
    vtor114294                       the classes of E[2] lie in V
    tp1 … tp5, ok1 … ok5           the translation points and AssembleN.TPok for each
  Lean 4 core plus bsd/AssembleN, bsd/Tor114294, bsd/PtCertZ.
-/
import bsd.AssembleN
import bsd.Tor114294
import bsd.PtCertZ

set_option maxRecDepth 100000

namespace TP114294
open DetChain LibRing LibRat LibInt QModel QCls SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN
  QModelZ TorGen Tor114294 AssembleN PtCertZ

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

def inV114294 (β β' : CL) : Bool := Vlist.any (fun p => beqCL p.1 β && beqCL p.2 β')

theorem vtor114294 : ∀ s t : Bool, inV114294 (tcA P114294 td114294 s t) (tcB P114294 td114294 s t) = true
  | false, false => rfl
  | true, false => rfl
  | false, true => rfl
  | true, true => rfl

def invChk (c c' : CL) : Bool :=
  allCL 4 (fun β => allCL 4 (fun β' => beqB (inV114294 (cxor β c) (cxor β' c')) (inV114294 β β')))

theorem inv_of_chk (c c' : CL) (h : invChk c c' = true) :
    ∀ β β' : CL, WF P114294 β → WF P114294 β' → inV114294 (cxor β c) (cxor β' c') = inV114294 β β' := fun β β' w w' =>
  beqB_eq _ _ (allCL_app P114294 _ (allCL_app P114294 _ h β w) β' w')

theorem ne_ofNat (k : Nat) : Int.ofNat (k + 1) ≠ 0 := fun h => Nat.noConfusion (Int.ofNat.inj h)

-- point 1: x = 136482
def tp1 : TP := ⟨PtCert.mkQ (136482) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (27557496) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨false, [true, true, true, false]⟩, ⟨false, [false, true, false, false]⟩⟩
theorem ok1 : TPok n114294 P114294 inV114294 tp1 :=
  ⟨onE_of_intZ 114294 _ _ rfl, nd_ofZ 114294 _ rfl rfl rfl,
   hc_of_intZ 114294 P114294 _ (PtCert.mkQ (23) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (86) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 2: x = -11094
def tp2 : TP := ⟨PtCert.mkQ (-11094) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (11981520) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨true, [true, true, false, false]⟩, ⟨true, [false, false, true, false]⟩⟩
theorem ok2 : TPok n114294 P114294 inV114294 tp2 :=
  ⟨onE_of_intZ 114294 _ _ rfl, nd_ofZ 114294 _ rfl rfl rfl,
   hc_of_intZ 114294 P114294 _ (PtCert.mkQ (43) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (54) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 3: x = 1177494
def tp3 : TP := ⟨PtCert.mkQ (1177494) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (1271693520) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨false, [true, true, false, false]⟩, ⟨false, [true, true, false, true]⟩⟩
theorem ok3 : TPok n114294 P114294 inV114294 tp3 :=
  ⟨onE_of_intZ 114294 _ _ rfl, nd_ofZ 114294 _ rfl rfl rfl,
   hc_of_intZ 114294 P114294 _ (PtCert.mkQ (443) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (20) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 4: x = 1291788
def tp4 : TP := ⟨PtCert.mkQ (1291788) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (-1462447548) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨false, [false, false, false, true]⟩, ⟨false, [true, true, false, false]⟩⟩
theorem ok4 : TPok n114294 P114294 inV114294 tp4 :=
  ⟨onE_of_intZ 114294 _ _ rfl, nd_ofZ 114294 _ rfl rfl rfl,
   hc_of_intZ 114294 P114294 _ (PtCert.mkQ (54) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (443) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 5: x = -257762/9
def tp5 : TP := ⟨PtCert.mkQ (-257762) 9 (Nat.succ_pos 8) (-4) (114561) rfl, PtCert.mkQ (505584008) 27 (Nat.succ_pos 26) (8) (-149802669) rfl, ⟨true, [true, false, false, false]⟩, ⟨true, [true, false, false, false]⟩⟩
theorem ok5 : TPok n114294 P114294 inV114294 tp5 :=
  ⟨onE_of_intZ 114294 _ _ rfl, nd_ofZ 114294 _ rfl rfl rfl,
   hc_of_intZ 114294 P114294 _ (PtCert.mkQ (359) 3 (Nat.succ_pos 2) (-1) (120) rfl) (PtCert.mkQ (802) 3 (Nat.succ_pos 2) (1) (-267) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

end TP114294

#print axioms TP114294.beqB_eq
#print axioms TP114294.vtor114294
#print axioms TP114294.inv_of_chk
#print axioms TP114294.ne_ofNat
#print axioms TP114294.ok1
#print axioms TP114294.ok2
#print axioms TP114294.ok3
#print axioms TP114294.ok4
#print axioms TP114294.ok5
