/-
  bsd/TP72854.lean — T39 (goal G289f-4h-5e2/5e3): the image V of E_72854 (32 classes: three Rank3Cert points and E[2])
  and five translation points away from E[2] whose first coordinates span all 32 sign/prime classes, with their
  certificates (points and square roots from tools/g289f4h_tp.py, a computation tool; everything is rechecked here by rfl).
    beqB, beqL, beqCL, inV72854    V-membership by Boolean comparison (no decidability instances)
    vtor72854                       the classes of E[2] lie in V
    tp1 … tp5, ok1 … ok5           the translation points and AssembleN.TPok for each
  Lean 4 core plus bsd/AssembleN, bsd/Tor72854, bsd/PtCertZ.
-/
import bsd.AssembleN
import bsd.Tor72854
import bsd.PtCertZ

set_option maxRecDepth 100000

namespace TP72854
open DetChain LibRing LibRat LibInt QModel QCls SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN
  QModelZ TorGen Tor72854 AssembleN PtCertZ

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

def inV72854 (β β' : CL) : Bool := Vlist.any (fun p => beqCL p.1 β && beqCL p.2 β')

theorem vtor72854 : ∀ s t : Bool, inV72854 (tcA P72854 td72854 s t) (tcB P72854 td72854 s t) = true
  | false, false => rfl
  | true, false => rfl
  | false, true => rfl
  | true, true => rfl

def invChk (c c' : CL) : Bool :=
  allCL 3 (fun β => allCL 3 (fun β' => beqB (inV72854 (cxor β c) (cxor β' c')) (inV72854 β β')))

theorem inv_of_chk (c c' : CL) (h : invChk c c' = true) :
    ∀ β β' : CL, WF P72854 β → WF P72854 β' → inV72854 (cxor β c) (cxor β' c') = inV72854 β β' := fun β β' w w' =>
  beqB_eq _ _ (allCL_app P72854 _ (allCL_app P72854 _ h β w) β' w')

theorem ne_ofNat (k : Nat) : Int.ofNat (k + 1) ≠ 0 := fun h => Nat.noConfusion (Int.ofNat.inj h)

-- point 1: x = -12482/9
def tp1 : TP := ⟨PtCert.mkQ (-12482) 9 (Nat.succ_pos 8) (-1) (1387) rfl, PtCert.mkQ (73241848) 27 (Nat.succ_pos 26) (1) (-2712661) rfl, ⟨true, [true, false, false]⟩, ⟨true, [true, false, false]⟩⟩
theorem ok1 : TPok n72854 P72854 inV72854 tp1 :=
  ⟨onE_of_intZ 72854 _ _ rfl, nd_ofZ 72854 _ rfl rfl rfl,
   hc_of_intZ 72854 P72854 _ (PtCert.mkQ (79) 3 (Nat.succ_pos 2) (1) (-26) rfl) (PtCert.mkQ (578) 3 (Nat.succ_pos 2) (-1) (193) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 2: x = -410114/9
def tp2 : TP := ⟨PtCert.mkQ (-410114) 9 (Nat.succ_pos 8) (-4) (182273) rfl, PtCert.mkQ (327626920) 27 (Nat.succ_pos 26) (-8) (97074643) rfl, ⟨true, [true, true, false]⟩, ⟨true, [true, false, false]⟩⟩
theorem ok2 : TPok n72854 P72854 inV72854 tp2 :=
  ⟨onE_of_intZ 72854 _ _ rfl, nd_ofZ 72854 _ rfl rfl rfl,
   hc_of_intZ 72854 P72854 _ (PtCert.mkQ (53) 3 (Nat.succ_pos 2) (-1) (18) rfl) (PtCert.mkQ (730) 3 (Nat.succ_pos 2) (1) (-243) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 3: x = -419659/25
def tp3 : TP := ⟨PtCert.mkQ (-419659) 25 (Nat.succ_pos 24) (-11) (184650) rfl, PtCert.mkQ (-1148143611) 125 (Nat.succ_pos 124) (-9) (82666340) rfl, ⟨true, [false, false, true]⟩, ⟨true, [false, false, false]⟩⟩
theorem ok3 : TPok n72854 P72854 inV72854 tp3 :=
  ⟨onE_of_intZ 72854 _ _ rfl, nd_ofZ 72854 _ rfl rfl rfl,
   hc_of_intZ 72854 P72854 _ (PtCert.mkQ (29) 5 (Nat.succ_pos 4) (-1) (6) rfl) (PtCert.mkQ (1497) 5 (Nat.succ_pos 4) (-2) (599) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 4: x = 265917100/841
def tp4 : TP := ⟨PtCert.mkQ (265917100) 841 (Nat.succ_pos 840) (-52) (16441961) rfl, PtCert.mkQ (-4219625726220) 24389 (Nat.succ_pos 24388) (-8449) (1461790879529) rfl, ⟨false, [false, false, true]⟩, ⟨false, [true, true, true]⟩⟩
theorem ok4 : TPok n72854 P72854 inV72854 tp4 :=
  ⟨onE_of_intZ 72854 _ _ rfl, nd_ofZ 72854 _ rfl rfl rfl,
   hc_of_intZ 72854 P72854 _ (PtCert.mkQ (730) 29 (Nat.succ_pos 28) (6) (-151) rfl) (PtCert.mkQ (53) 29 (Nat.succ_pos 28) (-6) (11) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

end TP72854

#print axioms TP72854.beqB_eq
#print axioms TP72854.vtor72854
#print axioms TP72854.inv_of_chk
#print axioms TP72854.ne_ofNat
#print axioms TP72854.ok1
#print axioms TP72854.ok2
#print axioms TP72854.ok3
#print axioms TP72854.ok4
