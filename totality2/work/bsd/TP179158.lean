/-
  bsd/TP179158.lean — T39 (goal G289f-4h-5e2/5e3): the image V of E_179158 (32 classes: three Rank3Cert points and E[2])
  and five translation points away from E[2] whose first coordinates span all 32 sign/prime classes, with their
  certificates (points and square roots from tools/g289f4h_tp.py, a computation tool; everything is rechecked here by rfl).
    beqB, beqL, beqCL, inV179158    V-membership by Boolean comparison (no decidability instances)
    vtor179158                       the classes of E[2] lie in V
    tp1 … tp5, ok1 … ok5           the translation points and AssembleN.TPok for each
  Lean 4 core plus bsd/AssembleN, bsd/Tor179158, bsd/PtCertZ.
-/
import bsd.AssembleN
import bsd.Tor179158
import bsd.PtCertZ

set_option maxRecDepth 100000

namespace TP179158
open DetChain LibRing LibRat LibInt QModel QCls SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN
  QModelZ TorGen Tor179158 AssembleN PtCertZ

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
  (⟨false, [false, false, false, true]⟩, ⟨false, [true, false, true, true]⟩),
  (⟨false, [false, false, true, false]⟩, ⟨false, [true, false, true, false]⟩),
  (⟨false, [false, false, true, true]⟩, ⟨false, [false, false, false, true]⟩),
  (⟨false, [false, true, false, false]⟩, ⟨false, [true, false, true, true]⟩),
  (⟨false, [false, true, false, true]⟩, ⟨false, [false, false, false, false]⟩),
  (⟨false, [false, true, true, false]⟩, ⟨false, [false, false, false, true]⟩),
  (⟨false, [false, true, true, true]⟩, ⟨false, [true, false, true, false]⟩),
  (⟨false, [true, false, false, false]⟩, ⟨false, [false, false, true, false]⟩),
  (⟨false, [true, false, false, true]⟩, ⟨false, [true, false, false, true]⟩),
  (⟨false, [true, false, true, false]⟩, ⟨false, [true, false, false, false]⟩),
  (⟨false, [true, false, true, true]⟩, ⟨false, [false, false, true, true]⟩),
  (⟨false, [true, true, false, false]⟩, ⟨false, [true, false, false, true]⟩),
  (⟨false, [true, true, false, true]⟩, ⟨false, [false, false, true, false]⟩),
  (⟨false, [true, true, true, false]⟩, ⟨false, [false, false, true, true]⟩),
  (⟨false, [true, true, true, true]⟩, ⟨false, [true, false, false, false]⟩),
  (⟨true, [false, false, false, false]⟩, ⟨true, [true, true, true, true]⟩),
  (⟨true, [false, false, false, true]⟩, ⟨true, [false, true, false, false]⟩),
  (⟨true, [false, false, true, false]⟩, ⟨true, [false, true, false, true]⟩),
  (⟨true, [false, false, true, true]⟩, ⟨true, [true, true, true, false]⟩),
  (⟨true, [false, true, false, false]⟩, ⟨true, [false, true, false, false]⟩),
  (⟨true, [false, true, false, true]⟩, ⟨true, [true, true, true, true]⟩),
  (⟨true, [false, true, true, false]⟩, ⟨true, [true, true, true, false]⟩),
  (⟨true, [false, true, true, true]⟩, ⟨true, [false, true, false, true]⟩),
  (⟨true, [true, false, false, false]⟩, ⟨true, [true, true, false, true]⟩),
  (⟨true, [true, false, false, true]⟩, ⟨true, [false, true, true, false]⟩),
  (⟨true, [true, false, true, false]⟩, ⟨true, [false, true, true, true]⟩),
  (⟨true, [true, false, true, true]⟩, ⟨true, [true, true, false, false]⟩),
  (⟨true, [true, true, false, false]⟩, ⟨true, [false, true, true, false]⟩),
  (⟨true, [true, true, false, true]⟩, ⟨true, [true, true, false, true]⟩),
  (⟨true, [true, true, true, false]⟩, ⟨true, [true, true, false, false]⟩),
  (⟨true, [true, true, true, true]⟩, ⟨true, [false, true, true, true]⟩)]

def inV179158 (β β' : CL) : Bool := Vlist.any (fun p => beqCL p.1 β && beqCL p.2 β')

theorem vtor179158 : ∀ s t : Bool, inV179158 (tcA P179158 td179158 s t) (tcB P179158 td179158 s t) = true
  | false, false => rfl
  | true, false => rfl
  | false, true => rfl
  | true, true => rfl

def invChk (c c' : CL) : Bool :=
  allCL 4 (fun β => allCL 4 (fun β' => beqB (inV179158 (cxor β c) (cxor β' c')) (inV179158 β β')))

theorem inv_of_chk (c c' : CL) (h : invChk c c' = true) :
    ∀ β β' : CL, WF P179158 β → WF P179158 β' → inV179158 (cxor β c) (cxor β' c') = inV179158 β β' := fun β β' w w' =>
  beqB_eq _ _ (allCL_app P179158 _ (allCL_app P179158 _ h β w) β' w')

theorem ne_ofNat (k : Nat) : Int.ofNat (k + 1) ≠ 0 := fun h => Nat.noConfusion (Int.ofNat.inj h)

-- point 1: x = 753750
def tp1 : TP := ⟨PtCert.mkQ (753750) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (635642400) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨false, [true, false, true, false]⟩, ⟨false, [true, false, false, false]⟩⟩
theorem ok1 : TPok n179158 P179158 inV179158 tp1 :=
  ⟨onE_of_intZ 179158 _ _ rfl, nd_ofZ 179158 _ rfl rfl rfl,
   hc_of_intZ 179158 P179158 _ (PtCert.mkQ (75) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (536) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 2: x = -22743/4
def tp2 : TP := ⟨PtCert.mkQ (-22743) 4 (Nat.succ_pos 3) (-1) (5686) rfl, PtCert.mkQ (108019275) 8 (Nat.succ_pos 7) (3) (-40507228) rfl, ⟨true, [false, true, false, false]⟩, ⟨true, [false, true, false, false]⟩⟩
theorem ok2 : TPok n179158 P179158 inV179158 tp2 :=
  ⟨onE_of_intZ 179158 _ _ rfl, nd_ofZ 179158 _ rfl rfl rfl,
   hc_of_intZ 179158 P179158 _ (PtCert.mkQ (57) 2 (Nat.succ_pos 1) (1) (-28) rfl) (PtCert.mkQ (325) 2 (Nat.succ_pos 1) (1) (-162) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 3: x = 4654097/16
def tp3 : TP := ⟨PtCert.mkQ (4654097) 16 (Nat.succ_pos 15) (1) (-290881) rfl, PtCert.mkQ (-7909992825) 64 (Nat.succ_pos 63) (9) (-1112342741) rfl, ⟨false, [false, true, false, true]⟩, ⟨false, [false, false, false, false]⟩⟩
theorem ok3 : TPok n179158 P179158 inV179158 tp3 :=
  ⟨onE_of_intZ 179158 _ _ rfl, nd_ofZ 179158 _ rfl rfl rfl,
   hc_of_intZ 179158 P179158 _ (PtCert.mkQ (59) 4 (Nat.succ_pos 3) (-1) (15) rfl) (PtCert.mkQ (1337) 4 (Nat.succ_pos 3) (1) (-334) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 4: x = 61849442/49
def tp4 : TP := ⟨PtCert.mkQ (61849442) 49 (Nat.succ_pos 48) (2) (-2524467) rfl, PtCert.mkQ (-481486728360) 343 (Nat.succ_pos 342) (-118) (165642664567) rfl, ⟨false, [true, false, false, false]⟩, ⟨false, [false, false, true, false]⟩⟩
theorem ok4 : TPok n179158 P179158 inV179158 tp4 :=
  ⟨onE_of_intZ 179158 _ _ rfl, nd_ofZ 179158 _ rfl rfl rfl,
   hc_of_intZ 179158 P179158 _ (PtCert.mkQ (5561) 7 (Nat.succ_pos 6) (-2) (1589) rfl) (PtCert.mkQ (890) 7 (Nat.succ_pos 6) (1) (-127) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 5: x = -239534246/5625
def tp5 : TP := ⟨PtCert.mkQ (-239534246) 5625 (Nat.succ_pos 5624) (2156) (-91810815) rfl, PtCert.mkQ (15150061991008) 421875 (Nat.succ_pos 421874) (66547) (-2389786489637) rfl, ⟨true, [true, false, true, false]⟩, ⟨true, [false, true, true, true]⟩⟩
theorem ok5 : TPok n179158 P179158 inV179158 tp5 :=
  ⟨onE_of_intZ 179158 _ _ rfl, nd_ofZ 179158 _ rfl rfl rfl,
   hc_of_intZ 179158 P179158 _ (PtCert.mkQ (1337) 75 (Nat.succ_pos 74) (23) (-410) rfl) (PtCert.mkQ (118) 75 (Nat.succ_pos 74) (7) (-11) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

end TP179158

#print axioms TP179158.beqB_eq
#print axioms TP179158.vtor179158
#print axioms TP179158.inv_of_chk
#print axioms TP179158.ne_ofNat
#print axioms TP179158.ok1
#print axioms TP179158.ok2
#print axioms TP179158.ok3
#print axioms TP179158.ok4
#print axioms TP179158.ok5
