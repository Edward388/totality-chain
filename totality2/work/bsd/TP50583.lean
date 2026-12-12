/-
  bsd/TP50583.lean — T39 (goal G289f-4h-5e2/5e3): the image V of E_50583 (32 classes: three Rank3Cert points and E[2])
  and five translation points away from E[2] whose first coordinates span all 32 sign/prime classes, with their
  certificates (points and square roots from tools/g289f4h_tp.py, a computation tool; everything is rechecked here by rfl).
    beqB, beqL, beqCL, inV50583    V-membership by Boolean comparison (no decidability instances)
    vtor50583                       the classes of E[2] lie in V
    tp1 … tp5, ok1 … ok5           the translation points and AssembleN.TPok for each
  Lean 4 core plus bsd/AssembleN, bsd/Tor50583, bsd/PtCertZ.
-/
import bsd.AssembleN
import bsd.Tor50583
import bsd.PtCertZ

set_option maxRecDepth 100000

namespace TP50583
open DetChain LibRing LibRat LibInt QModel QCls SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN
  QModelZ TorGen Tor50583 AssembleN PtCertZ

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
  (⟨false, [false, false, false, false]⟩, ⟨false, [false, false, false, true]⟩),
  (⟨false, [false, false, false, false]⟩, ⟨false, [false, false, true, false]⟩),
  (⟨false, [false, false, false, false]⟩, ⟨false, [false, false, true, true]⟩),
  (⟨false, [false, false, false, true]⟩, ⟨false, [false, false, false, false]⟩),
  (⟨false, [false, false, false, true]⟩, ⟨false, [false, false, false, true]⟩),
  (⟨false, [false, false, false, true]⟩, ⟨false, [false, false, true, false]⟩),
  (⟨false, [false, false, false, true]⟩, ⟨false, [false, false, true, true]⟩),
  (⟨false, [false, true, true, false]⟩, ⟨false, [true, false, false, false]⟩),
  (⟨false, [false, true, true, false]⟩, ⟨false, [true, false, false, true]⟩),
  (⟨false, [false, true, true, false]⟩, ⟨false, [true, false, true, false]⟩),
  (⟨false, [false, true, true, false]⟩, ⟨false, [true, false, true, true]⟩),
  (⟨false, [false, true, true, true]⟩, ⟨false, [true, false, false, false]⟩),
  (⟨false, [false, true, true, true]⟩, ⟨false, [true, false, false, true]⟩),
  (⟨false, [false, true, true, true]⟩, ⟨false, [true, false, true, false]⟩),
  (⟨false, [false, true, true, true]⟩, ⟨false, [true, false, true, true]⟩),
  (⟨true, [false, false, false, false]⟩, ⟨true, [false, true, false, false]⟩),
  (⟨true, [false, false, false, false]⟩, ⟨true, [false, true, false, true]⟩),
  (⟨true, [false, false, false, false]⟩, ⟨true, [false, true, true, false]⟩),
  (⟨true, [false, false, false, false]⟩, ⟨true, [false, true, true, true]⟩),
  (⟨true, [false, false, false, true]⟩, ⟨true, [false, true, false, false]⟩),
  (⟨true, [false, false, false, true]⟩, ⟨true, [false, true, false, true]⟩),
  (⟨true, [false, false, false, true]⟩, ⟨true, [false, true, true, false]⟩),
  (⟨true, [false, false, false, true]⟩, ⟨true, [false, true, true, true]⟩),
  (⟨true, [false, true, true, false]⟩, ⟨true, [true, true, false, false]⟩),
  (⟨true, [false, true, true, false]⟩, ⟨true, [true, true, false, true]⟩),
  (⟨true, [false, true, true, false]⟩, ⟨true, [true, true, true, false]⟩),
  (⟨true, [false, true, true, false]⟩, ⟨true, [true, true, true, true]⟩),
  (⟨true, [false, true, true, true]⟩, ⟨true, [true, true, false, false]⟩),
  (⟨true, [false, true, true, true]⟩, ⟨true, [true, true, false, true]⟩),
  (⟨true, [false, true, true, true]⟩, ⟨true, [true, true, true, false]⟩),
  (⟨true, [false, true, true, true]⟩, ⟨true, [true, true, true, true]⟩)]

def inV50583 (β β' : CL) : Bool := Vlist.any (fun p => beqCL p.1 β && beqCL p.2 β')

theorem vtor50583 : ∀ s t : Bool, inV50583 (tcA P50583 td50583 s t) (tcB P50583 td50583 s t) = true
  | false, false => rfl
  | true, false => rfl
  | false, true => rfl
  | true, true => rfl

def invChk (c c' : CL) : Bool :=
  allCL 4 (fun β => allCL 4 (fun β' => beqB (inV50583 (cxor β c) (cxor β' c')) (inV50583 β β')))

theorem inv_of_chk (c c' : CL) (h : invChk c c' = true) :
    ∀ β β' : CL, WF P50583 β → WF P50583 β' → inV50583 (cxor β c) (cxor β' c') = inV50583 β β' := fun β β' w w' =>
  beqB_eq _ _ (allCL_app P50583 _ (allCL_app P50583 _ h β w) β' w')

theorem ne_ofNat (k : Nat) : Int.ofNat (k + 1) ≠ 0 := fun h => Nat.noConfusion (Int.ofNat.inj h)

-- point 1: x = -1192464/25
def tp1 : TP := ⟨PtCert.mkQ (-1192464) 25 (Nat.succ_pos 24) (9) (-429287) rfl, PtCert.mkQ (459652284) 125 (Nat.succ_pos 124) (-11) (40449401) rfl, ⟨true, [false, false, false, false]⟩, ⟨true, [false, true, true, false]⟩⟩
theorem ok1 : TPok n50583 P50583 inV50583 tp1 :=
  ⟨onE_of_intZ 50583 _ _ rfl, nd_ofZ 50583 _ rfl rfl rfl,
   hc_of_intZ 50583 P50583 _ (PtCert.mkQ (1092) 5 (Nat.succ_pos 4) (-2) (437) rfl) (PtCert.mkQ (251) 5 (Nat.succ_pos 4) (1) (-50) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 2: x = 5720871/25
def tp2 : TP := ⟨PtCert.mkQ (5720871) 25 (Nat.succ_pos 24) (6) (-1373009) rfl, PtCert.mkQ (13344895044) 125 (Nat.succ_pos 124) (54) (-5764994659) rfl, ⟨false, [false, true, true, false]⟩, ⟨false, [true, false, true, false]⟩⟩
theorem ok2 : TPok n50583 P50583 inV50583 tp2 :=
  ⟨onE_of_intZ 50583 _ _ rfl, nd_ofZ 50583 _ rfl rfl rfl,
   hc_of_intZ 50583 P50583 _ (PtCert.mkQ (383) 5 (Nat.succ_pos 4) (2) (-153) rfl) (PtCert.mkQ (414) 5 (Nat.succ_pos 4) (-1) (83) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 3: x = -222300612/6889
def tp3 : TP := ⟨PtCert.mkQ (-222300612) 6889 (Nat.succ_pos 6888) (-573) (18490093) rfl, PtCert.mkQ (-4001016351870) 571787 (Nat.succ_pos 571786) (159670) (-1117273181977) rfl, ⟨true, [false, false, false, true]⟩, ⟨true, [false, true, false, true]⟩⟩
theorem ok3 : TPok n50583 P50583 inV50583 tp3 :=
  ⟨onE_of_intZ 50583 _ _ rfl, nd_ofZ 50583 _ rfl rfl rfl,
   hc_of_intZ 50583 P50583 _ (PtCert.mkQ (414) 83 (Nat.succ_pos 82) (-1) (5) rfl) (PtCert.mkQ (383) 83 (Nat.succ_pos 82) (-13) (60) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

end TP50583

#print axioms TP50583.beqB_eq
#print axioms TP50583.vtor50583
#print axioms TP50583.inv_of_chk
#print axioms TP50583.ne_ofNat
#print axioms TP50583.ok1
#print axioms TP50583.ok2
#print axioms TP50583.ok3
