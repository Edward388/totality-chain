/-
  bsd/TP155062.lean — T39 (goal G289f-4h-5e2/5e3): the image V of E_155062 (32 classes: three Rank3Cert points and E[2])
  and five translation points away from E[2] whose first coordinates span all 32 sign/prime classes, with their
  certificates (points and square roots from tools/g289f4h_tp.py, a computation tool; everything is rechecked here by rfl).
    beqB, beqL, beqCL, inV155062    V-membership by Boolean comparison (no decidability instances)
    vtor155062                       the classes of E[2] lie in V
    tp1 … tp5, ok1 … ok5           the translation points and AssembleN.TPok for each
  Lean 4 core plus bsd/AssembleN, bsd/Tor155062, bsd/PtCertZ.
-/
import bsd.AssembleN
import bsd.Tor155062
import bsd.PtCertZ

set_option maxRecDepth 100000

namespace TP155062
open DetChain LibRing LibRat LibInt QModel QCls SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN
  QModelZ TorGen Tor155062 AssembleN PtCertZ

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
  (⟨false, [false, false, false, false]⟩, ⟨false, [false, false, true, false]⟩),
  (⟨false, [false, false, false, true]⟩, ⟨false, [false, true, false, false]⟩),
  (⟨false, [false, false, false, true]⟩, ⟨false, [false, true, true, false]⟩),
  (⟨false, [false, false, true, false]⟩, ⟨false, [false, false, false, false]⟩),
  (⟨false, [false, false, true, false]⟩, ⟨false, [false, false, true, false]⟩),
  (⟨false, [false, false, true, true]⟩, ⟨false, [false, true, false, false]⟩),
  (⟨false, [false, false, true, true]⟩, ⟨false, [false, true, true, false]⟩),
  (⟨false, [true, true, false, false]⟩, ⟨false, [true, true, false, false]⟩),
  (⟨false, [true, true, false, false]⟩, ⟨false, [true, true, true, false]⟩),
  (⟨false, [true, true, false, true]⟩, ⟨false, [true, false, false, false]⟩),
  (⟨false, [true, true, false, true]⟩, ⟨false, [true, false, true, false]⟩),
  (⟨false, [true, true, true, false]⟩, ⟨false, [true, true, false, false]⟩),
  (⟨false, [true, true, true, false]⟩, ⟨false, [true, true, true, false]⟩),
  (⟨false, [true, true, true, true]⟩, ⟨false, [true, false, false, false]⟩),
  (⟨false, [true, true, true, true]⟩, ⟨false, [true, false, true, false]⟩),
  (⟨true, [false, false, false, false]⟩, ⟨true, [true, true, false, true]⟩),
  (⟨true, [false, false, false, false]⟩, ⟨true, [true, true, true, true]⟩),
  (⟨true, [false, false, false, true]⟩, ⟨true, [true, false, false, true]⟩),
  (⟨true, [false, false, false, true]⟩, ⟨true, [true, false, true, true]⟩),
  (⟨true, [false, false, true, false]⟩, ⟨true, [true, true, false, true]⟩),
  (⟨true, [false, false, true, false]⟩, ⟨true, [true, true, true, true]⟩),
  (⟨true, [false, false, true, true]⟩, ⟨true, [true, false, false, true]⟩),
  (⟨true, [false, false, true, true]⟩, ⟨true, [true, false, true, true]⟩),
  (⟨true, [true, true, false, false]⟩, ⟨true, [false, false, false, true]⟩),
  (⟨true, [true, true, false, false]⟩, ⟨true, [false, false, true, true]⟩),
  (⟨true, [true, true, false, true]⟩, ⟨true, [false, true, false, true]⟩),
  (⟨true, [true, true, false, true]⟩, ⟨true, [false, true, true, true]⟩),
  (⟨true, [true, true, true, false]⟩, ⟨true, [false, false, false, true]⟩),
  (⟨true, [true, true, true, false]⟩, ⟨true, [false, false, true, true]⟩),
  (⟨true, [true, true, true, true]⟩, ⟨true, [false, true, false, true]⟩),
  (⟨true, [true, true, true, true]⟩, ⟨true, [false, true, true, true]⟩)]

def inV155062 (β β' : CL) : Bool := Vlist.any (fun p => beqCL p.1 β && beqCL p.2 β')

theorem vtor155062 : ∀ s t : Bool, inV155062 (tcA P155062 td155062 s t) (tcB P155062 td155062 s t) = true
  | false, false => rfl
  | true, false => rfl
  | false, true => rfl
  | true, true => rfl

def invChk (c c' : CL) : Bool :=
  allCL 4 (fun β => allCL 4 (fun β' => beqB (inV155062 (cxor β c) (cxor β' c')) (inV155062 β β')))

theorem inv_of_chk (c c' : CL) (h : invChk c c' = true) :
    ∀ β β' : CL, WF P155062 β → WF P155062 β' → inV155062 (cxor β c) (cxor β' c') = inV155062 β β' := fun β β' w w' =>
  beqB_eq _ _ (allCL_app P155062 _ (allCL_app P155062 _ h β w) β' w')

theorem ne_ofNat (k : Nat) : Int.ofNat (k + 1) ≠ 0 := fun h => Nat.noConfusion (Int.ofNat.inj h)

-- point 1: x = 12610862
def tp1 : TP := ⟨PtCert.mkQ (12610862) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (44780024520) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨false, [true, true, false, false]⟩, ⟨false, [true, true, true, false]⟩⟩
theorem ok1 : TPok n155062 P155062 inV155062 tp1 :=
  ⟨onE_of_intZ 155062 _ _ rfl, nd_ofZ 155062 _ rfl rfl rfl,
   hc_of_intZ 155062 P155062 _ (PtCert.mkQ (451) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (70) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 2: x = -230702/121
def tp2 : TP := ⟨PtCert.mkQ (-230702) 121 (Nat.succ_pos 120) (43) (-81985) rfl, PtCert.mkQ (9011220120) 1331 (Nat.succ_pos 1330) (298) (-2017538389) rfl, ⟨true, [true, true, false, false]⟩, ⟨true, [false, false, false, true]⟩⟩
theorem ok2 : TPok n155062 P155062 inV155062 tp2 :=
  ⟨onE_of_intZ 155062 _ _ rfl, nd_ofZ 155062 _ rfl rfl rfl,
   hc_of_intZ 155062 P155062 _ (PtCert.mkQ (61) 11 (Nat.succ_pos 10) (2) (-11) rfl) (PtCert.mkQ (558) 11 (Nat.succ_pos 10) (-4) (203) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 3: x = -12254900/81
def tp3 : TP := ⟨PtCert.mkQ (-12254900) 81 (Nat.succ_pos 80) (-16) (2420721) rfl, PtCert.mkQ (-9632701540) 729 (Nat.succ_pos 728) (64) (-845669271) rfl, ⟨true, [false, false, true, true]⟩, ⟨true, [true, false, false, true]⟩⟩
theorem ok3 : TPok n155062 P155062 inV155062 tp3 :=
  ⟨onE_of_intZ 155062 _ _ rfl, nd_ofZ 155062 _ rfl rfl rfl,
   hc_of_intZ 155062 P155062 _ (PtCert.mkQ (70) 9 (Nat.succ_pos 8) (4) (-31) rfl) (PtCert.mkQ (451) 9 (Nat.succ_pos 8) (1) (-50) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 4: x = 138960521/100
def tp4 : TP := ⟨PtCert.mkQ (138960521) 100 (Nat.succ_pos 99) (-19) (26402499) rfl, PtCert.mkQ (1627857287931) 1000 (Nat.succ_pos 999) (-29) (47207861350) rfl, ⟨false, [false, false, true, false]⟩, ⟨false, [false, false, false, false]⟩⟩
theorem ok4 : TPok n155062 P155062 inV155062 tp4 :=
  ⟨onE_of_intZ 155062 _ _ rfl, nd_ofZ 155062 _ rfl rfl rfl,
   hc_of_intZ 155062 P155062 _ (PtCert.mkQ (1841) 10 (Nat.succ_pos 9) (1) (-184) rfl) (PtCert.mkQ (11111) 10 (Nat.succ_pos 9) (1) (-1111) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

end TP155062

#print axioms TP155062.beqB_eq
#print axioms TP155062.vtor155062
#print axioms TP155062.inv_of_chk
#print axioms TP155062.ne_ofNat
#print axioms TP155062.ok1
#print axioms TP155062.ok2
#print axioms TP155062.ok3
#print axioms TP155062.ok4
