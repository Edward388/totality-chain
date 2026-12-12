/-
  bsd/TP134246.lean — T39 (goal G289f-4h-5e2/5e3): the image V of E_134246 (32 classes: three Rank3Cert points and E[2])
  and five translation points away from E[2] whose first coordinates span all 32 sign/prime classes, with their
  certificates (points and square roots from tools/g289f4h_tp.py, a computation tool; everything is rechecked here by rfl).
    beqB, beqL, beqCL, inV134246    V-membership by Boolean comparison (no decidability instances)
    vtor134246                       the classes of E[2] lie in V
    tp1 … tp5, ok1 … ok5           the translation points and AssembleN.TPok for each
  Lean 4 core plus bsd/AssembleN, bsd/Tor134246, bsd/PtCertZ.
-/
import bsd.AssembleN
import bsd.Tor134246
import bsd.PtCertZ

set_option maxRecDepth 100000

namespace TP134246
open DetChain LibRing LibRat LibInt QModel QCls SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN
  QModelZ TorGen Tor134246 AssembleN PtCertZ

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
  (⟨false, [false, false, false, true]⟩, ⟨false, [true, true, true, false]⟩),
  (⟨false, [false, false, true, false]⟩, ⟨false, [true, false, true, false]⟩),
  (⟨false, [false, false, true, true]⟩, ⟨false, [false, true, false, false]⟩),
  (⟨false, [false, true, false, false]⟩, ⟨false, [true, true, true, false]⟩),
  (⟨false, [false, true, false, true]⟩, ⟨false, [false, false, false, false]⟩),
  (⟨false, [false, true, true, false]⟩, ⟨false, [false, true, false, false]⟩),
  (⟨false, [false, true, true, true]⟩, ⟨false, [true, false, true, false]⟩),
  (⟨false, [true, false, false, false]⟩, ⟨false, [false, false, true, false]⟩),
  (⟨false, [true, false, false, true]⟩, ⟨false, [true, true, false, false]⟩),
  (⟨false, [true, false, true, false]⟩, ⟨false, [true, false, false, false]⟩),
  (⟨false, [true, false, true, true]⟩, ⟨false, [false, true, true, false]⟩),
  (⟨false, [true, true, false, false]⟩, ⟨false, [true, true, false, false]⟩),
  (⟨false, [true, true, false, true]⟩, ⟨false, [false, false, true, false]⟩),
  (⟨false, [true, true, true, false]⟩, ⟨false, [false, true, true, false]⟩),
  (⟨false, [true, true, true, true]⟩, ⟨false, [true, false, false, false]⟩),
  (⟨true, [false, false, false, false]⟩, ⟨true, [true, true, true, true]⟩),
  (⟨true, [false, false, false, true]⟩, ⟨true, [false, false, false, true]⟩),
  (⟨true, [false, false, true, false]⟩, ⟨true, [false, true, false, true]⟩),
  (⟨true, [false, false, true, true]⟩, ⟨true, [true, false, true, true]⟩),
  (⟨true, [false, true, false, false]⟩, ⟨true, [false, false, false, true]⟩),
  (⟨true, [false, true, false, true]⟩, ⟨true, [true, true, true, true]⟩),
  (⟨true, [false, true, true, false]⟩, ⟨true, [true, false, true, true]⟩),
  (⟨true, [false, true, true, true]⟩, ⟨true, [false, true, false, true]⟩),
  (⟨true, [true, false, false, false]⟩, ⟨true, [true, true, false, true]⟩),
  (⟨true, [true, false, false, true]⟩, ⟨true, [false, false, true, true]⟩),
  (⟨true, [true, false, true, false]⟩, ⟨true, [false, true, true, true]⟩),
  (⟨true, [true, false, true, true]⟩, ⟨true, [true, false, false, true]⟩),
  (⟨true, [true, true, false, false]⟩, ⟨true, [false, false, true, true]⟩),
  (⟨true, [true, true, false, true]⟩, ⟨true, [true, true, false, true]⟩),
  (⟨true, [true, true, true, false]⟩, ⟨true, [true, false, false, true]⟩),
  (⟨true, [true, true, true, true]⟩, ⟨true, [false, true, true, true]⟩)]

def inV134246 (β β' : CL) : Bool := Vlist.any (fun p => beqCL p.1 β && beqCL p.2 β')

theorem vtor134246 : ∀ s t : Bool, inV134246 (tcA P134246 td134246 s t) (tcB P134246 td134246 s t) = true
  | false, false => rfl
  | true, false => rfl
  | false, true => rfl
  | true, true => rfl

def invChk (c c' : CL) : Bool :=
  allCL 4 (fun β => allCL 4 (fun β' => beqB (inV134246 (cxor β c) (cxor β' c')) (inV134246 β β')))

theorem inv_of_chk (c c' : CL) (h : invChk c c' = true) :
    ∀ β β' : CL, WF P134246 β → WF P134246 β' → inV134246 (cxor β c) (cxor β' c') = inV134246 β β' := fun β β' w w' =>
  beqB_eq _ _ (allCL_app P134246 _ (allCL_app P134246 _ h β w) β' w')

theorem ne_ofNat (k : Nat) : Int.ofNat (k + 1) ≠ 0 := fun h => Nat.noConfusion (Int.ofNat.inj h)

-- point 1: x = 165292
def tp1 : TP := ⟨PtCert.mkQ (165292) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (39206196) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨false, [false, false, true, false]⟩, ⟨false, [true, false, true, false]⟩⟩
theorem ok1 : TPok n134246 P134246 inV134246 tp1 :=
  ⟨onE_of_intZ 134246 _ _ rfl, nd_ofZ 134246 _ rfl rfl rfl,
   hc_of_intZ 134246 P134246 _ (PtCert.mkQ (62) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (19) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 2: x = 207088
def tp2 : TP := ⟨PtCert.mkQ (207088) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (71755992) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨false, [false, true, false, false]⟩, ⟨false, [true, true, true, false]⟩⟩
theorem ok2 : TPok n134246 P134246 inV134246 tp2 :=
  ⟨onE_of_intZ 134246 _ _ rfl, nd_ofZ 134246 _ rfl rfl rfl,
   hc_of_intZ 134246 P134246 _ (PtCert.mkQ (172) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (11) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 3: x = -348103/4
def tp3 : TP := ⟨PtCert.mkQ (-348103) 4 (Nat.succ_pos 3) (-1) (87026) rfl, PtCert.mkQ (241235379) 8 (Nat.succ_pos 7) (3) (-90463267) rfl, ⟨true, [false, true, false, false]⟩, ⟨true, [false, false, false, true]⟩⟩
theorem ok3 : TPok n134246 P134246 inV134246 tp3 :=
  ⟨onE_of_intZ 134246 _ _ rfl, nd_ofZ 134246 _ rfl rfl rfl,
   hc_of_intZ 134246 P134246 _ (PtCert.mkQ (223) 2 (Nat.succ_pos 1) (1) (-111) rfl) (PtCert.mkQ (63) 2 (Nat.succ_pos 1) (1) (-31) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 4: x = 15098246/49
def tp4 : TP := ⟨PtCert.mkQ (15098246) 49 (Nat.succ_pos 48) (-17) (5238167) rfl, PtCert.mkQ (52805664960) 343 (Nat.succ_pos 342) (-43) (6619952167) rfl, ⟨false, [true, false, true, false]⟩, ⟨false, [true, false, false, false]⟩⟩
theorem ok4 : TPok n134246 P134246 inV134246 tp4 :=
  ⟨onE_of_intZ 134246 _ _ rfl, nd_ofZ 134246 _ rfl rfl rfl,
   hc_of_intZ 134246 P134246 _ (PtCert.mkQ (419) 7 (Nat.succ_pos 6) (-1) (60) rfl) (PtCert.mkQ (2064) 7 (Nat.succ_pos 6) (-1) (295) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 5: x = -1127042/81
def tp5 : TP := ⟨PtCert.mkQ (-1127042) 81 (Nat.succ_pos 80) (-10) (139141) rfl, PtCert.mkQ (-11481829352) 729 (Nat.succ_pos 728) (107) (-1685261647) rfl, ⟨true, [true, true, false, true]⟩, ⟨true, [true, true, false, true]⟩⟩
theorem ok5 : TPok n134246 P134246 inV134246 tp5 :=
  ⟨onE_of_intZ 134246 _ _ rfl, nd_ofZ 134246 _ rfl rfl rfl,
   hc_of_intZ 134246 P134246 _ (PtCert.mkQ (19) 9 (Nat.succ_pos 8) (1) (-2) rfl) (PtCert.mkQ (62) 9 (Nat.succ_pos 8) (-1) (7) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

end TP134246

#print axioms TP134246.beqB_eq
#print axioms TP134246.vtor134246
#print axioms TP134246.inv_of_chk
#print axioms TP134246.ne_ofNat
#print axioms TP134246.ok1
#print axioms TP134246.ok2
#print axioms TP134246.ok3
#print axioms TP134246.ok4
#print axioms TP134246.ok5
