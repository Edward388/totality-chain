/-
  bsd/TP48622.lean — T39 (goal G289f-4h-5e2/5e3): the image V of E_48622 (32 classes: three Rank3Cert points and E[2])
  and five translation points away from E[2] whose first coordinates span all 32 sign/prime classes, with their
  certificates (points and square roots from tools/g289f4h_tp.py, a computation tool; everything is rechecked here by rfl).
    beqB, beqL, beqCL, inV48622    V-membership by Boolean comparison (no decidability instances)
    vtor48622                       the classes of E[2] lie in V
    tp1 … tp5, ok1 … ok5           the translation points and AssembleN.TPok for each
  Lean 4 core plus bsd/AssembleN, bsd/Tor48622, bsd/PtCertZ.
-/
import bsd.AssembleN
import bsd.Tor48622
import bsd.PtCertZ

set_option maxRecDepth 100000

namespace TP48622
open DetChain LibRing LibRat LibInt QModel QCls SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN
  QModelZ TorGen Tor48622 AssembleN PtCertZ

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
  (⟨false, [false, false, false, true]⟩, ⟨false, [true, false, false, false]⟩),
  (⟨false, [false, false, true, false]⟩, ⟨false, [true, false, true, true]⟩),
  (⟨false, [false, false, true, true]⟩, ⟨false, [false, false, true, true]⟩),
  (⟨false, [false, true, false, false]⟩, ⟨false, [true, false, true, true]⟩),
  (⟨false, [false, true, false, true]⟩, ⟨false, [false, false, true, true]⟩),
  (⟨false, [false, true, true, false]⟩, ⟨false, [false, false, false, false]⟩),
  (⟨false, [false, true, true, true]⟩, ⟨false, [true, false, false, false]⟩),
  (⟨false, [true, false, false, false]⟩, ⟨false, [false, false, false, false]⟩),
  (⟨false, [true, false, false, true]⟩, ⟨false, [true, false, false, false]⟩),
  (⟨false, [true, false, true, false]⟩, ⟨false, [true, false, true, true]⟩),
  (⟨false, [true, false, true, true]⟩, ⟨false, [false, false, true, true]⟩),
  (⟨false, [true, true, false, false]⟩, ⟨false, [true, false, true, true]⟩),
  (⟨false, [true, true, false, true]⟩, ⟨false, [false, false, true, true]⟩),
  (⟨false, [true, true, true, false]⟩, ⟨false, [false, false, false, false]⟩),
  (⟨false, [true, true, true, true]⟩, ⟨false, [true, false, false, false]⟩),
  (⟨true, [false, false, false, false]⟩, ⟨true, [true, true, true, true]⟩),
  (⟨true, [false, false, false, true]⟩, ⟨true, [false, true, true, true]⟩),
  (⟨true, [false, false, true, false]⟩, ⟨true, [false, true, false, false]⟩),
  (⟨true, [false, false, true, true]⟩, ⟨true, [true, true, false, false]⟩),
  (⟨true, [false, true, false, false]⟩, ⟨true, [false, true, false, false]⟩),
  (⟨true, [false, true, false, true]⟩, ⟨true, [true, true, false, false]⟩),
  (⟨true, [false, true, true, false]⟩, ⟨true, [true, true, true, true]⟩),
  (⟨true, [false, true, true, true]⟩, ⟨true, [false, true, true, true]⟩),
  (⟨true, [true, false, false, false]⟩, ⟨true, [true, true, true, true]⟩),
  (⟨true, [true, false, false, true]⟩, ⟨true, [false, true, true, true]⟩),
  (⟨true, [true, false, true, false]⟩, ⟨true, [false, true, false, false]⟩),
  (⟨true, [true, false, true, true]⟩, ⟨true, [true, true, false, false]⟩),
  (⟨true, [true, true, false, false]⟩, ⟨true, [false, true, false, false]⟩),
  (⟨true, [true, true, false, true]⟩, ⟨true, [true, true, false, false]⟩),
  (⟨true, [true, true, true, false]⟩, ⟨true, [true, true, true, true]⟩),
  (⟨true, [true, true, true, true]⟩, ⟨true, [false, true, true, true]⟩)]

def inV48622 (β β' : CL) : Bool := Vlist.any (fun p => beqCL p.1 β && beqCL p.2 β')

theorem vtor48622 : ∀ s t : Bool, inV48622 (tcA P48622 td48622 s t) (tcB P48622 td48622 s t) = true
  | false, false => rfl
  | true, false => rfl
  | false, true => rfl
  | true, true => rfl

def invChk (c c' : CL) : Bool :=
  allCL 4 (fun β => allCL 4 (fun β' => beqB (inV48622 (cxor β c) (cxor β' c')) (inV48622 β β')))

theorem inv_of_chk (c c' : CL) (h : invChk c c' = true) :
    ∀ β β' : CL, WF P48622 β → WF P48622 β' → inV48622 (cxor β c) (cxor β' c') = inV48622 β β' := fun β β' w w' =>
  beqB_eq _ _ (allCL_app P48622 _ (allCL_app P48622 _ h β w) β' w')

theorem ne_ofNat (k : Nat) : Int.ofNat (k + 1) ≠ 0 := fun h => Nat.noConfusion (Int.ofNat.inj h)

-- point 1: x = -42350
def tp1 : TP := ⟨PtCert.mkQ (-42350) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (4915680) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨true, [true, true, false, false]⟩, ⟨true, [false, true, false, false]⟩⟩
theorem ok1 : TPok n48622 P48622 inV48622 tp1 :=
  ⟨onE_of_intZ 48622 _ _ rfl, nd_ofZ 48622 _ rfl rfl rfl,
   hc_of_intZ 48622 P48622 _ (PtCert.mkQ (55) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (114) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 2: x = -55223/16
def tp2 : TP := ⟨PtCert.mkQ (-55223) 16 (Nat.succ_pos 15) (7) (-24160) rfl, PtCert.mkQ (182354235) 64 (Nat.succ_pos 63) (-13) (37040704) rfl, ⟨true, [false, false, true, false]⟩, ⟨true, [false, true, false, false]⟩⟩
theorem ok2 : TPok n48622 P48622 inV48622 tp2 :=
  ⟨onE_of_intZ 48622 _ _ rfl, nd_ofZ 48622 _ rfl rfl rfl,
   hc_of_intZ 48622 P48622 _ (PtCert.mkQ (49) 4 (Nat.succ_pos 3) (1) (-12) rfl) (PtCert.mkQ (345) 4 (Nat.succ_pos 3) (1) (-86) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 3: x = 3250969600
def tp3 : TP := ⟨PtCert.mkQ (3250969600) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (185361426298560) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨false, [false, false, false, true]⟩, ⟨false, [true, false, false, false]⟩⟩
theorem ok3 : TPok n48622 P48622 inV48622 tp3 :=
  ⟨onE_of_intZ 48622 _ _ rfl, nd_ofZ 48622 _ rfl rfl rfl,
   hc_of_intZ 48622 P48622 _ (PtCert.mkQ (4640) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (40317) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 4: x = 11283777/16
def tp4 : TP := ⟨PtCert.mkQ (11283777) 16 (Nat.succ_pos 15) (1) (-705236) rfl, PtCert.mkQ (-37813520415) 64 (Nat.succ_pos 63) (31) (-18315923951) rfl, ⟨false, [false, false, true, true]⟩, ⟨false, [false, false, true, true]⟩⟩
theorem ok4 : TPok n48622 P48622 inV48622 tp4 :=
  ⟨onE_of_intZ 48622 _ _ rfl, nd_ofZ 48622 _ rfl rfl rfl,
   hc_of_intZ 48622 P48622 _ (PtCert.mkQ (57) 4 (Nat.succ_pos 3) (1) (-14) rfl) (PtCert.mkQ (55) 4 (Nat.succ_pos 3) (-1) (14) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 5: x = 12353369/100
def tp5 : TP := ⟨PtCert.mkQ (12353369) 100 (Nat.succ_pos 99) (29) (-3582477) rfl, PtCert.mkQ (39914270403) 1000 (Nat.succ_pos 999) (67) (-2674256117) rfl, ⟨false, [false, true, true, false]⟩, ⟨false, [false, false, false, false]⟩⟩
theorem ok5 : TPok n48622 P48622 inV48622 tp5 :=
  ⟨onE_of_intZ 48622 _ _ rfl, nd_ofZ 48622 _ rfl rfl rfl,
   hc_of_intZ 48622 P48622 _ (PtCert.mkQ (277) 10 (Nat.succ_pos 9) (3) (-83) rfl) (PtCert.mkQ (2737) 10 (Nat.succ_pos 9) (3) (-821) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

end TP48622

#print axioms TP48622.beqB_eq
#print axioms TP48622.vtor48622
#print axioms TP48622.inv_of_chk
#print axioms TP48622.ne_ofNat
#print axioms TP48622.ok1
#print axioms TP48622.ok2
#print axioms TP48622.ok3
#print axioms TP48622.ok4
#print axioms TP48622.ok5
