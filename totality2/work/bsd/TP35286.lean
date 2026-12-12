/-
  bsd/TP35286.lean — T39 (goal G289f-4h-5e2/5e3): the image V of E_35286 (32 classes: three Rank3Cert points and E[2])
  and five translation points away from E[2] whose first coordinates span all 32 sign/prime classes, with their
  certificates (points and square roots from tools/g289f4h_tp.py, a computation tool; everything is rechecked here by rfl).
    beqB, beqL, beqCL, inV35286    V-membership by Boolean comparison (no decidability instances)
    vtor35286                       the classes of E[2] lie in V
    tp1 … tp5, ok1 … ok5           the translation points and AssembleN.TPok for each
  Lean 4 core plus bsd/AssembleN, bsd/Tor35286, bsd/PtCertZ.
-/
import bsd.AssembleN
import bsd.Tor35286
import bsd.PtCertZ

set_option maxRecDepth 100000

namespace TP35286
open DetChain LibRing LibRat LibInt QModel QCls SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN
  QModelZ TorGen Tor35286 AssembleN PtCertZ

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
  (⟨false, [false, false, false]⟩, ⟨false, [false, false, true]⟩),
  (⟨false, [false, false, true]⟩, ⟨false, [false, false, false]⟩),
  (⟨false, [false, false, true]⟩, ⟨false, [false, false, true]⟩),
  (⟨false, [false, true, false]⟩, ⟨false, [true, true, false]⟩),
  (⟨false, [false, true, false]⟩, ⟨false, [true, true, true]⟩),
  (⟨false, [false, true, true]⟩, ⟨false, [true, true, false]⟩),
  (⟨false, [false, true, true]⟩, ⟨false, [true, true, true]⟩),
  (⟨false, [true, false, false]⟩, ⟨false, [false, true, false]⟩),
  (⟨false, [true, false, false]⟩, ⟨false, [false, true, true]⟩),
  (⟨false, [true, false, true]⟩, ⟨false, [false, true, false]⟩),
  (⟨false, [true, false, true]⟩, ⟨false, [false, true, true]⟩),
  (⟨false, [true, true, false]⟩, ⟨false, [true, false, false]⟩),
  (⟨false, [true, true, false]⟩, ⟨false, [true, false, true]⟩),
  (⟨false, [true, true, true]⟩, ⟨false, [true, false, false]⟩),
  (⟨false, [true, true, true]⟩, ⟨false, [true, false, true]⟩),
  (⟨true, [false, false, false]⟩, ⟨true, [true, true, false]⟩),
  (⟨true, [false, false, false]⟩, ⟨true, [true, true, true]⟩),
  (⟨true, [false, false, true]⟩, ⟨true, [true, true, false]⟩),
  (⟨true, [false, false, true]⟩, ⟨true, [true, true, true]⟩),
  (⟨true, [false, true, false]⟩, ⟨true, [false, false, false]⟩),
  (⟨true, [false, true, false]⟩, ⟨true, [false, false, true]⟩),
  (⟨true, [false, true, true]⟩, ⟨true, [false, false, false]⟩),
  (⟨true, [false, true, true]⟩, ⟨true, [false, false, true]⟩),
  (⟨true, [true, false, false]⟩, ⟨true, [true, false, false]⟩),
  (⟨true, [true, false, false]⟩, ⟨true, [true, false, true]⟩),
  (⟨true, [true, false, true]⟩, ⟨true, [true, false, false]⟩),
  (⟨true, [true, false, true]⟩, ⟨true, [true, false, true]⟩),
  (⟨true, [true, true, false]⟩, ⟨true, [false, true, false]⟩),
  (⟨true, [true, true, false]⟩, ⟨true, [false, true, true]⟩),
  (⟨true, [true, true, true]⟩, ⟨true, [false, true, false]⟩),
  (⟨true, [true, true, true]⟩, ⟨true, [false, true, true]⟩)]

def inV35286 (β β' : CL) : Bool := Vlist.any (fun p => beqCL p.1 β && beqCL p.2 β')

theorem vtor35286 : ∀ s t : Bool, inV35286 (tcA P35286 td35286 s t) (tcB P35286 td35286 s t) = true
  | false, false => rfl
  | true, false => rfl
  | false, true => rfl
  | true, true => rfl

def invChk (c c' : CL) : Bool :=
  allCL 3 (fun β => allCL 3 (fun β' => beqB (inV35286 (cxor β c) (cxor β' c')) (inV35286 β β')))

theorem inv_of_chk (c c' : CL) (h : invChk c c' = true) :
    ∀ β β' : CL, WF P35286 β → WF P35286 β' → inV35286 (cxor β c) (cxor β' c') = inV35286 β β' := fun β β' w w' =>
  beqB_eq _ _ (allCL_app P35286 _ (allCL_app P35286 _ h β w) β' w')

theorem ne_ofNat (k : Nat) : Int.ofNat (k + 1) ≠ 0 := fun h => Nat.noConfusion (Int.ofNat.inj h)

-- point 1: x = -14400
def tp1 : TP := ⟨PtCert.mkQ (-14400) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (3865680) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨true, [false, false, false]⟩, ⟨true, [true, true, false]⟩⟩
theorem ok1 : TPok n35286 P35286 inV35286 tp1 :=
  ⟨onE_of_intZ 35286 _ _ rfl, nd_ofZ 35286 _ rfl rfl rfl,
   hc_of_intZ 35286 P35286 _ (PtCert.mkQ (120) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (91) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 2: x = 28531458
def tp2 : TP := ⟨PtCert.mkQ (28531458) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (-152400227688) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨false, [true, false, false]⟩, ⟨false, [false, true, false]⟩⟩
theorem ok2 : TPok n35286 P35286 inV35286 tp2 :=
  ⟨onE_of_intZ 35286 _ _ rfl, nd_ofZ 35286 _ rfl rfl rfl,
   hc_of_intZ 35286 P35286 _ (PtCert.mkQ (3777) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (3082) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 3: x = -192027/169
def tp3 : TP := ⟨PtCert.mkQ (-192027) 169 (Nat.succ_pos 168) (-55) (62494) rfl, PtCert.mkQ (2611830573) 2197 (Nat.succ_pos 2196) (-298) (354267415) rfl, ⟨true, [false, true, false]⟩, ⟨true, [false, false, false]⟩⟩
theorem ok3 : TPok n35286 P35286 inV35286 tp3 :=
  ⟨onE_of_intZ 35286 _ _ rfl, nd_ofZ 35286 _ rfl rfl rfl,
   hc_of_intZ 35286 P35286 _ (PtCert.mkQ (253) 13 (Nat.succ_pos 12) (-2) (39) rfl) (PtCert.mkQ (2481) 13 (Nat.succ_pos 12) (6) (-1145) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 4: x = 292203366/3481
def tp4 : TP := ⟨PtCert.mkQ (292203366) 3481 (Nat.succ_pos 3480) (-1567) (131537683) rfl, PtCert.mkQ (-4532170537440) 205379 (Nat.succ_pos 205378) (-11665) (257415652619) rfl, ⟨false, [true, true, true]⟩, ⟨false, [true, false, true]⟩⟩
theorem ok4 : TPok n35286 P35286 inV35286 tp4 :=
  ⟨onE_of_intZ 35286 _ _ rfl, nd_ofZ 35286 _ rfl rfl rfl,
   hc_of_intZ 35286 P35286 _ (PtCert.mkQ (91) 59 (Nat.succ_pos 58) (24) (-37) rfl) (PtCert.mkQ (120) 59 (Nat.succ_pos 58) (-29) (59) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

end TP35286

#print axioms TP35286.beqB_eq
#print axioms TP35286.vtor35286
#print axioms TP35286.inv_of_chk
#print axioms TP35286.ne_ofNat
#print axioms TP35286.ok1
#print axioms TP35286.ok2
#print axioms TP35286.ok3
#print axioms TP35286.ok4
