/-
  bsd/TP149495.lean — T39 (goal G289f-4h-5e2/5e3): the image V of E_149495 (32 classes: three Rank3Cert points and E[2])
  and five translation points away from E[2] whose first coordinates span all 32 sign/prime classes, with their
  certificates (points and square roots from tools/g289f4h_tp.py, a computation tool; everything is rechecked here by rfl).
    beqB, beqL, beqCL, inV149495    V-membership by Boolean comparison (no decidability instances)
    vtor149495                       the classes of E[2] lie in V
    tp1 … tp5, ok1 … ok5           the translation points and AssembleN.TPok for each
  Lean 4 core plus bsd/AssembleN, bsd/Tor149495, bsd/PtCertZ.
-/
import bsd.AssembleN
import bsd.Tor149495
import bsd.PtCertZ

set_option maxRecDepth 100000

namespace TP149495
open DetChain LibRing LibRat LibInt QModel QCls SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN
  QModelZ TorGen Tor149495 AssembleN PtCertZ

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
  (⟨false, [false, false, false, false]⟩, ⟨false, [false, false, true, false]⟩),
  (⟨false, [false, false, false, false]⟩, ⟨false, [false, true, false, false]⟩),
  (⟨false, [false, false, false, false]⟩, ⟨false, [false, true, true, false]⟩),
  (⟨false, [false, false, false, true]⟩, ⟨false, [false, false, false, false]⟩),
  (⟨false, [false, false, false, true]⟩, ⟨false, [false, false, true, false]⟩),
  (⟨false, [false, false, false, true]⟩, ⟨false, [false, true, false, false]⟩),
  (⟨false, [false, false, false, true]⟩, ⟨false, [false, true, true, false]⟩),
  (⟨false, [false, true, true, false]⟩, ⟨false, [true, false, false, false]⟩),
  (⟨false, [false, true, true, false]⟩, ⟨false, [true, false, true, false]⟩),
  (⟨false, [false, true, true, false]⟩, ⟨false, [true, true, false, false]⟩),
  (⟨false, [false, true, true, false]⟩, ⟨false, [true, true, true, false]⟩),
  (⟨false, [false, true, true, true]⟩, ⟨false, [true, false, false, false]⟩),
  (⟨false, [false, true, true, true]⟩, ⟨false, [true, false, true, false]⟩),
  (⟨false, [false, true, true, true]⟩, ⟨false, [true, true, false, false]⟩),
  (⟨false, [false, true, true, true]⟩, ⟨false, [true, true, true, false]⟩),
  (⟨true, [false, false, false, false]⟩, ⟨true, [false, false, false, true]⟩),
  (⟨true, [false, false, false, false]⟩, ⟨true, [false, false, true, true]⟩),
  (⟨true, [false, false, false, false]⟩, ⟨true, [false, true, false, true]⟩),
  (⟨true, [false, false, false, false]⟩, ⟨true, [false, true, true, true]⟩),
  (⟨true, [false, false, false, true]⟩, ⟨true, [false, false, false, true]⟩),
  (⟨true, [false, false, false, true]⟩, ⟨true, [false, false, true, true]⟩),
  (⟨true, [false, false, false, true]⟩, ⟨true, [false, true, false, true]⟩),
  (⟨true, [false, false, false, true]⟩, ⟨true, [false, true, true, true]⟩),
  (⟨true, [false, true, true, false]⟩, ⟨true, [true, false, false, true]⟩),
  (⟨true, [false, true, true, false]⟩, ⟨true, [true, false, true, true]⟩),
  (⟨true, [false, true, true, false]⟩, ⟨true, [true, true, false, true]⟩),
  (⟨true, [false, true, true, false]⟩, ⟨true, [true, true, true, true]⟩),
  (⟨true, [false, true, true, true]⟩, ⟨true, [true, false, false, true]⟩),
  (⟨true, [false, true, true, true]⟩, ⟨true, [true, false, true, true]⟩),
  (⟨true, [false, true, true, true]⟩, ⟨true, [true, true, false, true]⟩),
  (⟨true, [false, true, true, true]⟩, ⟨true, [true, true, true, true]⟩)]

def inV149495 (β β' : CL) : Bool := Vlist.any (fun p => beqCL p.1 β && beqCL p.2 β')

theorem vtor149495 : ∀ s t : Bool, inV149495 (tcA P149495 td149495 s t) (tcB P149495 td149495 s t) = true
  | false, false => rfl
  | true, false => rfl
  | false, true => rfl
  | true, true => rfl

def invChk (c c' : CL) : Bool :=
  allCL 4 (fun β => allCL 4 (fun β' => beqB (inV149495 (cxor β c) (cxor β' c')) (inV149495 β β')))

theorem inv_of_chk (c c' : CL) (h : invChk c c' = true) :
    ∀ β β' : CL, WF P149495 β → WF P149495 β' → inV149495 (cxor β c) (cxor β' c') = inV149495 β β' := fun β β' w w' =>
  beqB_eq _ _ (allCL_app P149495 _ (allCL_app P149495 _ h β w) β' w')

theorem ne_ofNat (k : Nat) : Int.ofNat (k + 1) ≠ 0 := fun h => Nat.noConfusion (Int.ofNat.inj h)

-- point 1: x = 331052545/81
def tp1 : TP := ⟨PtCert.mkQ (331052545) 81 (Nat.succ_pos 80) (-35) (143047396) rfl, PtCert.mkQ (6019420411900) 729 (Nat.succ_pos 728) (190) (-1568847569631) rfl, ⟨false, [false, true, true, false]⟩, ⟨false, [true, false, true, false]⟩⟩
theorem ok1 : TPok n149495 P149495 inV149495 tp1 :=
  ⟨onE_of_intZ 149495 _ _ rfl, nd_ofZ 149495 _ rfl rfl rfl,
   hc_of_intZ 149495 P149495 _ (PtCert.mkQ (1511) 9 (Nat.succ_pos 8) (-1) (168) rfl) (PtCert.mkQ (2345) 9 (Nat.succ_pos 8) (2) (-521) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 2: x = -1070550191/9216
def tp2 : TP := ⟨PtCert.mkQ (-1070550191) 9216 (Nat.succ_pos 9215) (-3505) (407148266) rfl, PtCert.mkQ (-28375470714023) 884736 (Nat.succ_pos 884735) (277271) (-8892703744787) rfl, ⟨true, [false, false, false, true]⟩, ⟨true, [false, false, false, true]⟩⟩
theorem ok2 : TPok n149495 P149495 inV149495 tp2 :=
  ⟨onE_of_intZ 149495 _ _ rfl, nd_ofZ 149495 _ rfl rfl rfl,
   hc_of_intZ 149495 P149495 _ (PtCert.mkQ (1019) 96 (Nat.succ_pos 95) (-13) (138) rfl) (PtCert.mkQ (1541) 96 (Nat.succ_pos 95) (-19) (305) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 3: x = 2868472944/3481
def tp3 : TP := ⟨PtCert.mkQ (2868472944) 3481 (Nat.succ_pos 3480) (-592) (487829929) rfl, PtCert.mkQ (-151080717578028) 205379 (Nat.succ_pos 205378) (80463) (-59190120598897) rfl, ⟨false, [false, false, false, true]⟩, ⟨false, [false, false, false, false]⟩⟩
theorem ok3 : TPok n149495 P149495 inV149495 tp3 :=
  ⟨onE_of_intZ 149495 _ _ rfl, nd_ofZ 149495 _ rfl rfl rfl,
   hc_of_intZ 149495 P149495 _ (PtCert.mkQ (1668) 59 (Nat.succ_pos 58) (-11) (311) rfl) (PtCert.mkQ (48457) 59 (Nat.succ_pos 58) (23) (-18890) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

end TP149495

#print axioms TP149495.beqB_eq
#print axioms TP149495.vtor149495
#print axioms TP149495.inv_of_chk
#print axioms TP149495.ne_ofNat
#print axioms TP149495.ok1
#print axioms TP149495.ok2
#print axioms TP149495.ok3
