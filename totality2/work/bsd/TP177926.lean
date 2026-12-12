/-
  bsd/TP177926.lean — T39 (goal G289f-4h-5e2/5e3): the image V of E_177926 (32 classes: three Rank3Cert points and E[2])
  and five translation points away from E[2] whose first coordinates span all 32 sign/prime classes, with their
  certificates (points and square roots from tools/g289f4h_tp.py, a computation tool; everything is rechecked here by rfl).
    beqB, beqL, beqCL, inV177926    V-membership by Boolean comparison (no decidability instances)
    vtor177926                       the classes of E[2] lie in V
    tp1 … tp5, ok1 … ok5           the translation points and AssembleN.TPok for each
  Lean 4 core plus bsd/AssembleN, bsd/Tor177926, bsd/PtCertZ.
-/
import bsd.AssembleN
import bsd.Tor177926
import bsd.PtCertZ

set_option maxRecDepth 100000

namespace TP177926
open DetChain LibRing LibRat LibInt QModel QCls SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN
  QModelZ TorGen Tor177926 AssembleN PtCertZ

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
  (⟨false, [false, false, false, true]⟩, ⟨false, [true, false, false, true]⟩),
  (⟨false, [false, false, true, false]⟩, ⟨false, [true, false, true, true]⟩),
  (⟨false, [false, false, true, true]⟩, ⟨false, [false, false, true, false]⟩),
  (⟨false, [false, true, false, false]⟩, ⟨false, [true, false, true, true]⟩),
  (⟨false, [false, true, false, true]⟩, ⟨false, [false, false, true, false]⟩),
  (⟨false, [false, true, true, false]⟩, ⟨false, [false, false, false, false]⟩),
  (⟨false, [false, true, true, true]⟩, ⟨false, [true, false, false, true]⟩),
  (⟨false, [true, false, false, false]⟩, ⟨false, [false, false, false, true]⟩),
  (⟨false, [true, false, false, true]⟩, ⟨false, [true, false, false, false]⟩),
  (⟨false, [true, false, true, false]⟩, ⟨false, [true, false, true, false]⟩),
  (⟨false, [true, false, true, true]⟩, ⟨false, [false, false, true, true]⟩),
  (⟨false, [true, true, false, false]⟩, ⟨false, [true, false, true, false]⟩),
  (⟨false, [true, true, false, true]⟩, ⟨false, [false, false, true, true]⟩),
  (⟨false, [true, true, true, false]⟩, ⟨false, [false, false, false, true]⟩),
  (⟨false, [true, true, true, true]⟩, ⟨false, [true, false, false, false]⟩),
  (⟨true, [false, false, false, false]⟩, ⟨true, [true, true, true, true]⟩),
  (⟨true, [false, false, false, true]⟩, ⟨true, [false, true, true, false]⟩),
  (⟨true, [false, false, true, false]⟩, ⟨true, [false, true, false, false]⟩),
  (⟨true, [false, false, true, true]⟩, ⟨true, [true, true, false, true]⟩),
  (⟨true, [false, true, false, false]⟩, ⟨true, [false, true, false, false]⟩),
  (⟨true, [false, true, false, true]⟩, ⟨true, [true, true, false, true]⟩),
  (⟨true, [false, true, true, false]⟩, ⟨true, [true, true, true, true]⟩),
  (⟨true, [false, true, true, true]⟩, ⟨true, [false, true, true, false]⟩),
  (⟨true, [true, false, false, false]⟩, ⟨true, [true, true, true, false]⟩),
  (⟨true, [true, false, false, true]⟩, ⟨true, [false, true, true, true]⟩),
  (⟨true, [true, false, true, false]⟩, ⟨true, [false, true, false, true]⟩),
  (⟨true, [true, false, true, true]⟩, ⟨true, [true, true, false, false]⟩),
  (⟨true, [true, true, false, false]⟩, ⟨true, [false, true, false, true]⟩),
  (⟨true, [true, true, false, true]⟩, ⟨true, [true, true, false, false]⟩),
  (⟨true, [true, true, true, false]⟩, ⟨true, [true, true, true, false]⟩),
  (⟨true, [true, true, true, true]⟩, ⟨true, [false, true, true, true]⟩)]

def inV177926 (β β' : CL) : Bool := Vlist.any (fun p => beqCL p.1 β && beqCL p.2 β')

theorem vtor177926 : ∀ s t : Bool, inV177926 (tcA P177926 td177926 s t) (tcB P177926 td177926 s t) = true
  | false, false => rfl
  | true, false => rfl
  | false, true => rfl
  | true, true => rfl

def invChk (c c' : CL) : Bool :=
  allCL 4 (fun β => allCL 4 (fun β' => beqB (inV177926 (cxor β c) (cxor β' c')) (inV177926 β β')))

theorem inv_of_chk (c c' : CL) (h : invChk c c' = true) :
    ∀ β β' : CL, WF P177926 β → WF P177926 β' → inV177926 (cxor β c) (cxor β' c') = inV177926 β β' := fun β β' w w' =>
  beqB_eq _ _ (allCL_app P177926 _ (allCL_app P177926 _ h β w) β' w')

theorem ne_ofNat (k : Nat) : Int.ofNat (k + 1) ≠ 0 := fun h => Nat.noConfusion (Int.ofNat.inj h)

-- point 1: x = -170471/4
def tp1 : TP := ⟨PtCert.mkQ (-170471) 4 (Nat.succ_pos 3) (-1) (42618) rfl, PtCert.mkQ (285295395) 8 (Nat.succ_pos 7) (3) (-106985773) rfl, ⟨true, [false, false, true, false]⟩, ⟨true, [false, true, false, false]⟩⟩
theorem ok1 : TPok n177926 P177926 inV177926 tp1 :=
  ⟨onE_of_intZ 177926 _ _ rfl, nd_ofZ 177926 _ rfl rfl rfl,
   hc_of_intZ 177926 P177926 _ (PtCert.mkQ (49) 2 (Nat.succ_pos 1) (1) (-24) rfl) (PtCert.mkQ (355) 2 (Nat.succ_pos 1) (1) (-177) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 2: x = -1059247/16
def tp2 : TP := ⟨PtCert.mkQ (-1059247) 16 (Nat.succ_pos 15) (-1) (66203) rfl, PtCert.mkQ (2719566297) 64 (Nat.succ_pos 63) (-23) (977344138) rfl, ⟨true, [false, true, false, false]⟩, ⟨true, [false, true, false, false]⟩⟩
theorem ok2 : TPok n177926 P177926 inV177926 tp2 :=
  ⟨onE_of_intZ 177926 _ _ rfl, nd_ofZ 177926 _ rfl rfl rfl,
   hc_of_intZ 177926 P177926 _ (PtCert.mkQ (389) 4 (Nat.succ_pos 3) (1) (-97) rfl) (PtCert.mkQ (747) 4 (Nat.succ_pos 3) (-1) (187) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 3: x = 9801324/49
def tp3 : TP := ⟨PtCert.mkQ (9801324) 49 (Nat.succ_pos 48) (1) (-200027) rfl, PtCert.mkQ (14020500780) 343 (Nat.succ_pos 342) (146) (-5967909953) rfl, ⟨false, [false, false, false, true]⟩, ⟨false, [true, false, false, true]⟩⟩
theorem ok3 : TPok n177926 P177926 inV177926 tp3 :=
  ⟨onE_of_intZ 177926 _ _ rfl, nd_ofZ 177926 _ rfl rfl rfl,
   hc_of_intZ 177926 P177926 _ (PtCert.mkQ (234) 7 (Nat.succ_pos 6) (-2) (67) rfl) (PtCert.mkQ (55) 7 (Nat.succ_pos 6) (-1) (8) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 4: x = -2729034/25
def tp4 : TP := ⟨PtCert.mkQ (-2729034) 25 (Nat.succ_pos 24) (-11) (1200775) rfl, PtCert.mkQ (-5802753264) 125 (Nat.succ_pos 124) (9) (-417798235) rfl, ⟨true, [true, true, false, true]⟩, ⟨true, [true, true, false, false]⟩⟩
theorem ok4 : TPok n177926 P177926 inV177926 tp4 :=
  ⟨onE_of_intZ 177926 _ _ rfl, nd_ofZ 177926 _ rfl rfl rfl,
   hc_of_intZ 177926 P177926 _ (PtCert.mkQ (33) 5 (Nat.succ_pos 4) (2) (-13) rfl) (PtCert.mkQ (716) 5 (Nat.succ_pos 4) (1) (-143) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 5: x = 36398576/49
def tp5 : TP := ⟨PtCert.mkQ (36398576) 49 (Nat.succ_pos 48) (-12) (8913937) rfl, PtCert.mkQ (213204658920) 343 (Nat.succ_pos 342) (92) (-57186089273) rfl, ⟨false, [false, false, true, false]⟩, ⟨false, [true, false, true, true]⟩⟩
theorem ok5 : TPok n177926 P177926 inV177926 tp5 :=
  ⟨onE_of_intZ 177926 _ _ rfl, nd_ofZ 177926 _ rfl rfl rfl,
   hc_of_intZ 177926 P177926 _ (PtCert.mkQ (716) 7 (Nat.succ_pos 6) (-3) (307) rfl) (PtCert.mkQ (33) 7 (Nat.succ_pos 6) (3) (-14) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

end TP177926

#print axioms TP177926.beqB_eq
#print axioms TP177926.vtor177926
#print axioms TP177926.inv_of_chk
#print axioms TP177926.ne_ofNat
#print axioms TP177926.ok1
#print axioms TP177926.ok2
#print axioms TP177926.ok3
#print axioms TP177926.ok4
#print axioms TP177926.ok5
