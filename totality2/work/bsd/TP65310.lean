/-
  bsd/TP65310.lean — T39 (goal G289f-4h-5e2/5e3): the image V of E_65310 (32 classes: three Rank3Cert points and E[2])
  and five translation points away from E[2] whose first coordinates span all 32 sign/prime classes, with their
  certificates (points and square roots from tools/g289f4h_tp.py, a computation tool; everything is rechecked here by rfl).
    beqB, beqL, beqCL, inV65310    V-membership by Boolean comparison (no decidability instances)
    vtor65310                       the classes of E[2] lie in V
    tp1 … tp5, ok1 … ok5           the translation points and AssembleN.TPok for each
  Lean 4 core plus bsd/AssembleN, bsd/Tor65310, bsd/PtCertZ.
-/
import bsd.AssembleN
import bsd.Tor65310
import bsd.PtCertZ

set_option maxRecDepth 100000

namespace TP65310
open DetChain LibRing LibRat LibInt QModel QCls SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN
  QModelZ TorGen Tor65310 AssembleN PtCertZ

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
  (⟨false, [false, false, false, false, false]⟩, ⟨false, [false, false, false, false, false]⟩),
  (⟨false, [false, false, false, false, true]⟩, ⟨false, [true, true, true, true, false]⟩),
  (⟨false, [false, false, true, true, false]⟩, ⟨false, [true, true, true, false, false]⟩),
  (⟨false, [false, false, true, true, true]⟩, ⟨false, [false, false, false, true, false]⟩),
  (⟨false, [false, true, false, true, false]⟩, ⟨false, [false, true, true, false, false]⟩),
  (⟨false, [false, true, false, true, true]⟩, ⟨false, [true, false, false, true, false]⟩),
  (⟨false, [false, true, true, false, false]⟩, ⟨false, [true, false, false, false, false]⟩),
  (⟨false, [false, true, true, false, true]⟩, ⟨false, [false, true, true, true, false]⟩),
  (⟨false, [true, false, false, true, false]⟩, ⟨false, [true, true, true, true, false]⟩),
  (⟨false, [true, false, false, true, true]⟩, ⟨false, [false, false, false, false, false]⟩),
  (⟨false, [true, false, true, false, false]⟩, ⟨false, [false, false, false, true, false]⟩),
  (⟨false, [true, false, true, false, true]⟩, ⟨false, [true, true, true, false, false]⟩),
  (⟨false, [true, true, false, false, false]⟩, ⟨false, [true, false, false, true, false]⟩),
  (⟨false, [true, true, false, false, true]⟩, ⟨false, [false, true, true, false, false]⟩),
  (⟨false, [true, true, true, true, false]⟩, ⟨false, [false, true, true, true, false]⟩),
  (⟨false, [true, true, true, true, true]⟩, ⟨false, [true, false, false, false, false]⟩),
  (⟨true, [false, false, false, false, false]⟩, ⟨true, [true, true, true, true, true]⟩),
  (⟨true, [false, false, false, false, true]⟩, ⟨true, [false, false, false, false, true]⟩),
  (⟨true, [false, false, true, true, false]⟩, ⟨true, [false, false, false, true, true]⟩),
  (⟨true, [false, false, true, true, true]⟩, ⟨true, [true, true, true, false, true]⟩),
  (⟨true, [false, true, false, true, false]⟩, ⟨true, [true, false, false, true, true]⟩),
  (⟨true, [false, true, false, true, true]⟩, ⟨true, [false, true, true, false, true]⟩),
  (⟨true, [false, true, true, false, false]⟩, ⟨true, [false, true, true, true, true]⟩),
  (⟨true, [false, true, true, false, true]⟩, ⟨true, [true, false, false, false, true]⟩),
  (⟨true, [true, false, false, true, false]⟩, ⟨true, [false, false, false, false, true]⟩),
  (⟨true, [true, false, false, true, true]⟩, ⟨true, [true, true, true, true, true]⟩),
  (⟨true, [true, false, true, false, false]⟩, ⟨true, [true, true, true, false, true]⟩),
  (⟨true, [true, false, true, false, true]⟩, ⟨true, [false, false, false, true, true]⟩),
  (⟨true, [true, true, false, false, false]⟩, ⟨true, [false, true, true, false, true]⟩),
  (⟨true, [true, true, false, false, true]⟩, ⟨true, [true, false, false, true, true]⟩),
  (⟨true, [true, true, true, true, false]⟩, ⟨true, [true, false, false, false, true]⟩),
  (⟨true, [true, true, true, true, true]⟩, ⟨true, [false, true, true, true, true]⟩)]

def inV65310 (β β' : CL) : Bool := Vlist.any (fun p => beqCL p.1 β && beqCL p.2 β')

theorem vtor65310 : ∀ s t : Bool, inV65310 (tcA P65310 td65310 s t) (tcB P65310 td65310 s t) = true
  | false, false => rfl
  | true, false => rfl
  | false, true => rfl
  | true, true => rfl

def invChk (c c' : CL) : Bool :=
  allCL 5 (fun β => allCL 5 (fun β' => beqB (inV65310 (cxor β c) (cxor β' c')) (inV65310 β β')))

theorem inv_of_chk (c c' : CL) (h : invChk c c' = true) :
    ∀ β β' : CL, WF P65310 β → WF P65310 β' → inV65310 (cxor β c) (cxor β' c') = inV65310 β β' := fun β β' w w' =>
  beqB_eq _ _ (allCL_app P65310 _ (allCL_app P65310 _ h β w) β' w')

theorem ne_ofNat (k : Nat) : Int.ofNat (k + 1) ≠ 0 := fun h => Nat.noConfusion (Int.ofNat.inj h)

-- point 1: x = 69360
def tp1 : TP := ⟨PtCert.mkQ (69360) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (6150600) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨false, [false, true, true, false, false]⟩, ⟨false, [true, false, false, false, false]⟩⟩
theorem ok1 : TPok n65310 P65310 inV65310 tp1 :=
  ⟨onE_of_intZ 65310 _ _ rfl, nd_ofZ 65310 _ rfl rfl rfl,
   hc_of_intZ 65310 P65310 _ (PtCert.mkQ (68) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (45) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 2: x = 78750
def tp2 : TP := ⟨PtCert.mkQ (78750) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (12348000) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨false, [true, false, false, true, false]⟩, ⟨false, [true, true, true, true, false]⟩⟩
theorem ok2 : TPok n65310 P65310 inV65310 tp2 :=
  ⟨onE_of_intZ 65310 _ _ rfl, nd_ofZ 65310 _ rfl rfl rfl,
   hc_of_intZ 65310 P65310 _ (PtCert.mkQ (75) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (8) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 3: x = 82810
def tp3 : TP := ⟨PtCert.mkQ (82810) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (14651000) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨false, [true, false, true, false, false]⟩, ⟨false, [false, false, false, true, false]⟩⟩
theorem ok3 : TPok n65310 P65310 inV65310 tp3 :=
  ⟨onE_of_intZ 65310 _ _ rfl, nd_ofZ 65310 _ rfl rfl rfl,
   hc_of_intZ 65310 P65310 _ (PtCert.mkQ (91) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (50) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 4: x = -164519/4
def tp4 : TP := ⟨PtCert.mkQ (-164519) 4 (Nat.succ_pos 3) (-1) (41130) rfl, PtCert.mkQ (82309571) 8 (Nat.succ_pos 7) (3) (-30866089) rfl, ⟨true, [false, false, false, false, true]⟩, ⟨true, [false, false, false, false, true]⟩⟩
theorem ok4 : TPok n65310 P65310 inV65310 tp4 :=
  ⟨onE_of_intZ 65310 _ _ rfl, nd_ofZ 65310 _ rfl rfl rfl,
   hc_of_intZ 65310 P65310 _ (PtCert.mkQ (23) 2 (Nat.succ_pos 1) (1) (-11) rfl) (PtCert.mkQ (37) 2 (Nat.succ_pos 1) (1) (-18) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 5: x = 19545106/9
def tp5 : TP := ⟨PtCert.mkQ (19545106) 9 (Nat.succ_pos 8) (-2) (4343357) rfl, PtCert.mkQ (-86369531696) 27 (Nat.succ_pos 26) (-10) (31988715443) rfl, ⟨false, [true, false, false, true, true]⟩, ⟨false, [false, false, false, false, false]⟩⟩
theorem ok5 : TPok n65310 P65310 inV65310 tp5 :=
  ⟨onE_of_intZ 65310 _ _ rfl, nd_ofZ 65310 _ rfl rfl rfl,
   hc_of_intZ 65310 P65310 _ (PtCert.mkQ (67) 3 (Nat.succ_pos 2) (1) (-22) rfl) (PtCert.mkQ (4354) 3 (Nat.succ_pos 2) (1) (-1451) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

end TP65310

#print axioms TP65310.beqB_eq
#print axioms TP65310.vtor65310
#print axioms TP65310.inv_of_chk
#print axioms TP65310.ne_ofNat
#print axioms TP65310.ok1
#print axioms TP65310.ok2
#print axioms TP65310.ok3
#print axioms TP65310.ok4
#print axioms TP65310.ok5
