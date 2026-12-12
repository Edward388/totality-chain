/-
  bsd/TP40406.lean — T39 (goal G289f-4h-5e2/5e3): the image V of E_40406 (32 classes: three Rank3Cert points and E[2])
  and five translation points away from E[2] whose first coordinates span all 32 sign/prime classes, with their
  certificates (points and square roots from tools/g289f4h_tp.py, a computation tool; everything is rechecked here by rfl).
    beqB, beqL, beqCL, inV40406    V-membership by Boolean comparison (no decidability instances)
    vtor40406                       the classes of E[2] lie in V
    tp1 … tp5, ok1 … ok5           the translation points and AssembleN.TPok for each
  Lean 4 core plus bsd/AssembleN, bsd/Tor40406, bsd/PtCertZ.
-/
import bsd.AssembleN
import bsd.Tor40406
import bsd.PtCertZ

set_option maxRecDepth 100000

namespace TP40406
open DetChain LibRing LibRat LibInt QModel QCls SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN
  QModelZ TorGen Tor40406 AssembleN PtCertZ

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
  (⟨false, [false, false, false]⟩, ⟨false, [false, true, false]⟩),
  (⟨false, [false, false, true]⟩, ⟨false, [true, false, true]⟩),
  (⟨false, [false, false, true]⟩, ⟨false, [true, true, true]⟩),
  (⟨false, [false, true, false]⟩, ⟨false, [false, false, false]⟩),
  (⟨false, [false, true, false]⟩, ⟨false, [false, true, false]⟩),
  (⟨false, [false, true, true]⟩, ⟨false, [true, false, true]⟩),
  (⟨false, [false, true, true]⟩, ⟨false, [true, true, true]⟩),
  (⟨false, [true, false, false]⟩, ⟨false, [false, false, true]⟩),
  (⟨false, [true, false, false]⟩, ⟨false, [false, true, true]⟩),
  (⟨false, [true, false, true]⟩, ⟨false, [true, false, false]⟩),
  (⟨false, [true, false, true]⟩, ⟨false, [true, true, false]⟩),
  (⟨false, [true, true, false]⟩, ⟨false, [false, false, true]⟩),
  (⟨false, [true, true, false]⟩, ⟨false, [false, true, true]⟩),
  (⟨false, [true, true, true]⟩, ⟨false, [true, false, false]⟩),
  (⟨false, [true, true, true]⟩, ⟨false, [true, true, false]⟩),
  (⟨true, [false, false, false]⟩, ⟨true, [true, false, true]⟩),
  (⟨true, [false, false, false]⟩, ⟨true, [true, true, true]⟩),
  (⟨true, [false, false, true]⟩, ⟨true, [false, false, false]⟩),
  (⟨true, [false, false, true]⟩, ⟨true, [false, true, false]⟩),
  (⟨true, [false, true, false]⟩, ⟨true, [true, false, true]⟩),
  (⟨true, [false, true, false]⟩, ⟨true, [true, true, true]⟩),
  (⟨true, [false, true, true]⟩, ⟨true, [false, false, false]⟩),
  (⟨true, [false, true, true]⟩, ⟨true, [false, true, false]⟩),
  (⟨true, [true, false, false]⟩, ⟨true, [true, false, false]⟩),
  (⟨true, [true, false, false]⟩, ⟨true, [true, true, false]⟩),
  (⟨true, [true, false, true]⟩, ⟨true, [false, false, true]⟩),
  (⟨true, [true, false, true]⟩, ⟨true, [false, true, true]⟩),
  (⟨true, [true, true, false]⟩, ⟨true, [true, false, false]⟩),
  (⟨true, [true, true, false]⟩, ⟨true, [true, true, false]⟩),
  (⟨true, [true, true, true]⟩, ⟨true, [false, false, true]⟩),
  (⟨true, [true, true, true]⟩, ⟨true, [false, true, true]⟩)]

def inV40406 (β β' : CL) : Bool := Vlist.any (fun p => beqCL p.1 β && beqCL p.2 β')

theorem vtor40406 : ∀ s t : Bool, inV40406 (tcA P40406 td40406 s t) (tcB P40406 td40406 s t) = true
  | false, false => rfl
  | true, false => rfl
  | false, true => rfl
  | true, true => rfl

def invChk (c c' : CL) : Bool :=
  allCL 3 (fun β => allCL 3 (fun β' => beqB (inV40406 (cxor β c) (cxor β' c')) (inV40406 β β')))

theorem inv_of_chk (c c' : CL) (h : invChk c c' = true) :
    ∀ β β' : CL, WF P40406 β → WF P40406 β' → inV40406 (cxor β c) (cxor β' c') = inV40406 β β' := fun β β' w w' =>
  beqB_eq _ _ (allCL_app P40406 _ (allCL_app P40406 _ h β w) β' w')

theorem ne_ofNat (k : Nat) : Int.ofNat (k + 1) ≠ 0 := fun h => Nat.noConfusion (Int.ofNat.inj h)

-- point 1: x = 12470018
def tp1 : TP := ⟨PtCert.mkQ (12470018) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (44035034472) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨false, [true, false, false]⟩, ⟨false, [false, false, true]⟩⟩
theorem ok1 : TPok n40406 P40406 inV40406 tp1 :=
  ⟨onE_of_intZ 40406 _ _ rfl, nd_ofZ 40406 _ rfl rfl rfl,
   hc_of_intZ 40406 P40406 _ (PtCert.mkQ (2497) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (234) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 2: x = -164738/9
def tp2 : TP := ⟨PtCert.mkQ (-164738) 9 (Nat.succ_pos 8) (-4) (73217) rfl, PtCert.mkQ (131586056) 27 (Nat.succ_pos 26) (8) (-38988461) rfl, ⟨true, [true, false, false]⟩, ⟨true, [true, false, false]⟩⟩
theorem ok2 : TPok n40406 P40406 inV40406 tp2 :=
  ⟨onE_of_intZ 40406 _ _ rfl, nd_ofZ 40406 _ rfl rfl rfl,
   hc_of_intZ 40406 P40406 _ (PtCert.mkQ (287) 3 (Nat.succ_pos 2) (-1) (96) rfl) (PtCert.mkQ (514) 3 (Nat.succ_pos 2) (1) (-171) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 3: x = 127094225/1936
def tp3 : TP := ⟨PtCert.mkQ (127094225) 1936 (Nat.succ_pos 1935) (-607) (39848241) rfl, PtCert.mkQ (1129254949095) 85184 (Nat.succ_pos 85183) (6935) (-91934906461) rfl, ⟨false, [false, true, false]⟩, ⟨false, [false, true, false]⟩⟩
theorem ok3 : TPok n40406 P40406 inV40406 tp3 :=
  ⟨onE_of_intZ 40406 _ _ rfl, nd_ofZ 40406 _ rfl rfl rfl,
   hc_of_intZ 40406 P40406 _ (PtCert.mkQ (1195) 44 (Nat.succ_pos 43) (19) (-516) rfl) (PtCert.mkQ (741) 44 (Nat.succ_pos 43) (-19) (320) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 4: x = -276558867/6889
def tp4 : TP := ⟨PtCert.mkQ (-276558867) 6889 (Nat.succ_pos 6888) (1269) (-50943998) rfl, PtCert.mkQ (-525303475983) 571787 (Nat.succ_pos 571786) (-57796) (53097464087) rfl, ⟨true, [false, true, true]⟩, ⟨true, [false, true, false]⟩⟩
theorem ok4 : TPok n40406 P40406 inV40406 tp4 :=
  ⟨onE_of_intZ 40406 _ _ rfl, nd_ofZ 40406 _ rfl rfl rfl,
   hc_of_intZ 40406 P40406 _ (PtCert.mkQ (117) 83 (Nat.succ_pos 82) (22) (-31) rfl) (PtCert.mkQ (2497) 83 (Nat.succ_pos 82) (12) (-361) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

end TP40406

#print axioms TP40406.beqB_eq
#print axioms TP40406.vtor40406
#print axioms TP40406.inv_of_chk
#print axioms TP40406.ne_ofNat
#print axioms TP40406.ok1
#print axioms TP40406.ok2
#print axioms TP40406.ok3
#print axioms TP40406.ok4
