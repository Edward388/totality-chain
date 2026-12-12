/-
  bsd/TP86790.lean — T39 (goal G289f-4h-5e2/5e3): the image V of E_86790 (32 classes: three Rank3Cert points and E[2])
  and five translation points away from E[2] whose first coordinates span all 32 sign/prime classes, with their
  certificates (points and square roots from tools/g289f4h_tp.py, a computation tool; everything is rechecked here by rfl).
    beqB, beqL, beqCL, inV86790    V-membership by Boolean comparison (no decidability instances)
    vtor86790                       the classes of E[2] lie in V
    tp1 … tp5, ok1 … ok5           the translation points and AssembleN.TPok for each
  Lean 4 core plus bsd/AssembleN, bsd/Tor86790, bsd/PtCertZ.
-/
import bsd.AssembleN
import bsd.Tor86790
import bsd.PtCertZ

set_option maxRecDepth 100000

namespace TP86790
open DetChain LibRing LibRat LibInt QModel QCls SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN
  QModelZ TorGen Tor86790 AssembleN PtCertZ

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
  (⟨false, [false, false, false, true, false]⟩, ⟨false, [true, true, false, false, false]⟩),
  (⟨false, [false, false, true, false, true]⟩, ⟨false, [true, false, false, true, false]⟩),
  (⟨false, [false, false, true, true, true]⟩, ⟨false, [false, true, false, true, false]⟩),
  (⟨false, [false, true, false, false, true]⟩, ⟨false, [false, true, false, true, true]⟩),
  (⟨false, [false, true, false, true, true]⟩, ⟨false, [true, false, false, true, true]⟩),
  (⟨false, [false, true, true, false, false]⟩, ⟨false, [true, true, false, false, true]⟩),
  (⟨false, [false, true, true, true, false]⟩, ⟨false, [false, false, false, false, true]⟩),
  (⟨false, [true, false, false, false, true]⟩, ⟨false, [true, false, false, false, true]⟩),
  (⟨false, [true, false, false, true, true]⟩, ⟨false, [false, true, false, false, true]⟩),
  (⟨false, [true, false, true, false, false]⟩, ⟨false, [false, false, false, true, true]⟩),
  (⟨false, [true, false, true, true, false]⟩, ⟨false, [true, true, false, true, true]⟩),
  (⟨false, [true, true, false, false, false]⟩, ⟨false, [true, true, false, true, false]⟩),
  (⟨false, [true, true, false, true, false]⟩, ⟨false, [false, false, false, true, false]⟩),
  (⟨false, [true, true, true, false, true]⟩, ⟨false, [false, true, false, false, false]⟩),
  (⟨false, [true, true, true, true, true]⟩, ⟨false, [true, false, false, false, false]⟩),
  (⟨true, [false, false, false, false, false]⟩, ⟨true, [true, true, true, true, true]⟩),
  (⟨true, [false, false, false, true, false]⟩, ⟨true, [false, false, true, true, true]⟩),
  (⟨true, [false, false, true, false, true]⟩, ⟨true, [false, true, true, false, true]⟩),
  (⟨true, [false, false, true, true, true]⟩, ⟨true, [true, false, true, false, true]⟩),
  (⟨true, [false, true, false, false, true]⟩, ⟨true, [true, false, true, false, false]⟩),
  (⟨true, [false, true, false, true, true]⟩, ⟨true, [false, true, true, false, false]⟩),
  (⟨true, [false, true, true, false, false]⟩, ⟨true, [false, false, true, true, false]⟩),
  (⟨true, [false, true, true, true, false]⟩, ⟨true, [true, true, true, true, false]⟩),
  (⟨true, [true, false, false, false, true]⟩, ⟨true, [false, true, true, true, false]⟩),
  (⟨true, [true, false, false, true, true]⟩, ⟨true, [true, false, true, true, false]⟩),
  (⟨true, [true, false, true, false, false]⟩, ⟨true, [true, true, true, false, false]⟩),
  (⟨true, [true, false, true, true, false]⟩, ⟨true, [false, false, true, false, false]⟩),
  (⟨true, [true, true, false, false, false]⟩, ⟨true, [false, false, true, false, true]⟩),
  (⟨true, [true, true, false, true, false]⟩, ⟨true, [true, true, true, false, true]⟩),
  (⟨true, [true, true, true, false, true]⟩, ⟨true, [true, false, true, true, true]⟩),
  (⟨true, [true, true, true, true, true]⟩, ⟨true, [false, true, true, true, true]⟩)]

def inV86790 (β β' : CL) : Bool := Vlist.any (fun p => beqCL p.1 β && beqCL p.2 β')

theorem vtor86790 : ∀ s t : Bool, inV86790 (tcA P86790 td86790 s t) (tcB P86790 td86790 s t) = true
  | false, false => rfl
  | true, false => rfl
  | false, true => rfl
  | true, true => rfl

def invChk (c c' : CL) : Bool :=
  allCL 5 (fun β => allCL 5 (fun β' => beqB (inV86790 (cxor β c) (cxor β' c')) (inV86790 β β')))

theorem inv_of_chk (c c' : CL) (h : invChk c c' = true) :
    ∀ β β' : CL, WF P86790 β → WF P86790 β' → inV86790 (cxor β c) (cxor β' c') = inV86790 β β' := fun β β' w w' =>
  beqB_eq _ _ (allCL_app P86790 _ (allCL_app P86790 _ h β w) β' w')

theorem ne_ofNat (k : Nat) : Int.ofNat (k + 1) ≠ 0 := fun h => Nat.noConfusion (Int.ofNat.inj h)

-- point 1: x = 87846
def tp1 : TP := ⟨PtCert.mkQ (87846) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (4024944) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨false, [true, true, false, false, false]⟩, ⟨false, [true, true, false, true, false]⟩⟩
theorem ok1 : TPok n86790 P86790 inV86790 tp1 :=
  ⟨onE_of_intZ 86790 _ _ rfl, nd_ofZ 86790 _ rfl rfl rfl,
   hc_of_intZ 86790 P86790 _ (PtCert.mkQ (121) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (4) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 2: x = -86490
def tp2 : TP := ⟨PtCert.mkQ (-86490) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (2120400) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨true, [true, false, true, false, false]⟩, ⟨true, [true, true, true, false, false]⟩⟩
theorem ok2 : TPok n86790 P86790 inV86790 tp2 :=
  ⟨onE_of_intZ 86790 _ _ rfl, nd_ofZ 86790 _ rfl rfl rfl,
   hc_of_intZ 86790 P86790 _ (PtCert.mkQ (93) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (76) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 3: x = 209484
def tp3 : TP := ⟨PtCert.mkQ (209484) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (87263748) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨false, [false, false, false, true, false]⟩, ⟨false, [true, true, false, false, false]⟩⟩
theorem ok3 : TPok n86790 P86790 inV86790 tp3 :=
  ⟨onE_of_intZ 86790 _ _ rfl, nd_ofZ 86790 _ rfl rfl rfl,
   hc_of_intZ 86790 P86790 _ (PtCert.mkQ (138) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (143) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 4: x = 50129904
def tp4 : TP := ⟨PtCert.mkQ (50129904) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (-354931593192) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨false, [false, true, false, true, true]⟩, ⟨false, [true, false, false, true, true]⟩⟩
theorem ok4 : TPok n86790 P86790 inV86790 tp4 :=
  ⟨onE_of_intZ 86790 _ _ rfl, nd_ofZ 86790 _ rfl rfl rfl,
   hc_of_intZ 86790 P86790 _ (PtCert.mkQ (76) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (93) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 5: x = 57411585/4
def tp5 : TP := ⟨PtCert.mkQ (57411585) 4 (Nat.succ_pos 3) (1) (-14352896) rfl, PtCert.mkQ (-435002111775) 8 (Nat.succ_pos 7) (-1) (54375263972) rfl, ⟨false, [false, false, true, true, true]⟩, ⟨false, [false, true, false, true, false]⟩⟩
theorem ok5 : TPok n86790 P86790 inV86790 tp5 :=
  ⟨onE_of_intZ 86790 _ _ rfl, nd_ofZ 86790 _ rfl rfl rfl,
   hc_of_intZ 86790 P86790 _ (PtCert.mkQ (63) 2 (Nat.succ_pos 1) (1) (-31) rfl) (PtCert.mkQ (1315) 2 (Nat.succ_pos 1) (1) (-657) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

end TP86790

#print axioms TP86790.beqB_eq
#print axioms TP86790.vtor86790
#print axioms TP86790.inv_of_chk
#print axioms TP86790.ne_ofNat
#print axioms TP86790.ok1
#print axioms TP86790.ok2
#print axioms TP86790.ok3
#print axioms TP86790.ok4
#print axioms TP86790.ok5
