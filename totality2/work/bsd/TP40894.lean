/-
  bsd/TP40894.lean — T39 (goal G289f-4h-5e2/5e3): the image V of E_40894 (32 classes: three Rank3Cert points and E[2])
  and five translation points away from E[2] whose first coordinates span all 32 sign/prime classes, with their
  certificates (points and square roots from tools/g289f4h_tp.py, a computation tool; everything is rechecked here by rfl).
    beqB, beqL, beqCL, inV40894    V-membership by Boolean comparison (no decidability instances)
    vtor40894                       the classes of E[2] lie in V
    tp1 … tp5, ok1 … ok5           the translation points and AssembleN.TPok for each
  Lean 4 core plus bsd/AssembleN, bsd/Tor40894, bsd/PtCertZ.
-/
import bsd.AssembleN
import bsd.Tor40894
import bsd.PtCertZ

set_option maxRecDepth 100000

namespace TP40894
open DetChain LibRing LibRat LibInt QModel QCls SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN
  QModelZ TorGen Tor40894 AssembleN PtCertZ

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

def inV40894 (β β' : CL) : Bool := Vlist.any (fun p => beqCL p.1 β && beqCL p.2 β')

theorem vtor40894 : ∀ s t : Bool, inV40894 (tcA P40894 td40894 s t) (tcB P40894 td40894 s t) = true
  | false, false => rfl
  | true, false => rfl
  | false, true => rfl
  | true, true => rfl

def invChk (c c' : CL) : Bool :=
  allCL 4 (fun β => allCL 4 (fun β' => beqB (inV40894 (cxor β c) (cxor β' c')) (inV40894 β β')))

theorem inv_of_chk (c c' : CL) (h : invChk c c' = true) :
    ∀ β β' : CL, WF P40894 β → WF P40894 β' → inV40894 (cxor β c) (cxor β' c') = inV40894 β β' := fun β β' w w' =>
  beqB_eq _ _ (allCL_app P40894 _ (allCL_app P40894 _ h β w) β' w')

theorem ne_ofNat (k : Nat) : Int.ofNat (k + 1) ≠ 0 := fun h => Nat.noConfusion (Int.ofNat.inj h)

-- point 1: x = -1694
def tp1 : TP := ⟨PtCert.mkQ (-1694) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (1681680) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨true, [true, true, false, false]⟩, ⟨true, [false, true, false, false]⟩⟩
theorem ok1 : TPok n40894 P40894 inV40894 tp1 :=
  ⟨onE_of_intZ 40894 _ _ rfl, nd_ofZ 40894 _ rfl rfl rfl,
   hc_of_intZ 40894 P40894 _ (PtCert.mkQ (11) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (78) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 2: x = 374978
def tp2 : TP := ⟨PtCert.mkQ (374978) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (228249888) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨false, [true, false, false, false]⟩, ⟨false, [false, false, false, false]⟩⟩
theorem ok2 : TPok n40894 P40894 inV40894 tp2 :=
  ⟨onE_of_intZ 40894 _ _ rfl, nd_ofZ 40894 _ rfl rfl rfl,
   hc_of_intZ 40894 P40894 _ (PtCert.mkQ (433) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (578) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 3: x = -136367/4
def tp3 : TP := ⟨PtCert.mkQ (-136367) 4 (Nat.succ_pos 3) (-1) (34092) rfl, PtCert.mkQ (33360327) 8 (Nat.succ_pos 7) (-1) (4170041) rfl, ⟨true, [false, false, true, false]⟩, ⟨true, [false, true, false, false]⟩⟩
theorem ok3 : TPok n40894 P40894 inV40894 tp3 :=
  ⟨onE_of_intZ 40894 _ _ rfl, nd_ofZ 40894 _ rfl rfl rfl,
   hc_of_intZ 40894 P40894 _ (PtCert.mkQ (77) 2 (Nat.succ_pos 1) (1) (-38) rfl) (PtCert.mkQ (207) 2 (Nat.succ_pos 1) (1) (-103) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 4: x = -300482/81
def tp4 : TP := ⟨PtCert.mkQ (-300482) 81 (Nat.succ_pos 80) (26) (-96451) rfl, PtCert.mkQ (-1808254448) 729 (Nat.succ_pos 728) (161) (-399353863) rfl, ⟨true, [true, true, false, true]⟩, ⟨true, [true, true, false, false]⟩⟩
theorem ok4 : TPok n40894 P40894 inV40894 tp4 :=
  ⟨onE_of_intZ 40894 _ _ rfl, nd_ofZ 40894 _ rfl rfl rfl,
   hc_of_intZ 40894 P40894 _ (PtCert.mkQ (13) 9 (Nat.succ_pos 8) (-2) (3) rfl) (PtCert.mkQ (508) 9 (Nat.succ_pos 8) (-2) (113) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 5: x = 5935472/121
def tp5 : TP := ⟨PtCert.mkQ (5935472) 121 (Nat.succ_pos 120) (-41) (2011193) rfl, PtCert.mkQ (7986177576) 1331 (Nat.succ_pos 1330) (-491) (2946065507) rfl, ⟨false, [false, false, true, false]⟩, ⟨false, [true, false, true, true]⟩⟩
theorem ok5 : TPok n40894 P40894 inV40894 tp5 :=
  ⟨onE_of_intZ 40894 _ _ rfl, nd_ofZ 40894 _ rfl rfl rfl,
   hc_of_intZ 40894 P40894 _ (PtCert.mkQ (508) 11 (Nat.succ_pos 10) (-5) (231) rfl) (PtCert.mkQ (13) 11 (Nat.succ_pos 10) (-5) (6) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

end TP40894

#print axioms TP40894.beqB_eq
#print axioms TP40894.vtor40894
#print axioms TP40894.inv_of_chk
#print axioms TP40894.ne_ofNat
#print axioms TP40894.ok1
#print axioms TP40894.ok2
#print axioms TP40894.ok3
#print axioms TP40894.ok4
#print axioms TP40894.ok5
