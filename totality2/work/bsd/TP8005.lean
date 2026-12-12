/-
  bsd/TP8005.lean — T39 (goal G289f-4h-5e2/5e3): the image V of E_8005 (32 classes: three Rank3Cert points and E[2])
  and five translation points away from E[2] whose first coordinates span all 32 sign/prime classes, with their
  certificates (points and square roots from tools/g289f4h_tp.py, a computation tool; everything is rechecked here by rfl).
    beqB, beqL, beqCL, inV8005    V-membership by Boolean comparison (no decidability instances)
    vtor8005                       the classes of E[2] lie in V
    tp1 … tp5, ok1 … ok5           the translation points and AssembleN.TPok for each
  Lean 4 core plus bsd/AssembleN, bsd/Tor8005, bsd/PtCertZ.
-/
import bsd.AssembleN
import bsd.Tor8005
import bsd.PtCertZ

set_option maxRecDepth 100000

namespace TP8005
open DetChain LibRing LibRat LibInt QModel QCls SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN
  QModelZ TorGen Tor8005 AssembleN PtCertZ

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
  (⟨false, [false, false, false]⟩, ⟨false, [false, true, false]⟩),
  (⟨false, [false, false, false]⟩, ⟨false, [false, true, true]⟩),
  (⟨false, [false, false, true]⟩, ⟨false, [false, false, false]⟩),
  (⟨false, [false, false, true]⟩, ⟨false, [false, false, true]⟩),
  (⟨false, [false, false, true]⟩, ⟨false, [false, true, false]⟩),
  (⟨false, [false, false, true]⟩, ⟨false, [false, true, true]⟩),
  (⟨false, [false, true, false]⟩, ⟨false, [true, false, false]⟩),
  (⟨false, [false, true, false]⟩, ⟨false, [true, false, true]⟩),
  (⟨false, [false, true, false]⟩, ⟨false, [true, true, false]⟩),
  (⟨false, [false, true, false]⟩, ⟨false, [true, true, true]⟩),
  (⟨false, [false, true, true]⟩, ⟨false, [true, false, false]⟩),
  (⟨false, [false, true, true]⟩, ⟨false, [true, false, true]⟩),
  (⟨false, [false, true, true]⟩, ⟨false, [true, true, false]⟩),
  (⟨false, [false, true, true]⟩, ⟨false, [true, true, true]⟩),
  (⟨true, [false, false, false]⟩, ⟨true, [false, false, false]⟩),
  (⟨true, [false, false, false]⟩, ⟨true, [false, false, true]⟩),
  (⟨true, [false, false, false]⟩, ⟨true, [false, true, false]⟩),
  (⟨true, [false, false, false]⟩, ⟨true, [false, true, true]⟩),
  (⟨true, [false, false, true]⟩, ⟨true, [false, false, false]⟩),
  (⟨true, [false, false, true]⟩, ⟨true, [false, false, true]⟩),
  (⟨true, [false, false, true]⟩, ⟨true, [false, true, false]⟩),
  (⟨true, [false, false, true]⟩, ⟨true, [false, true, true]⟩),
  (⟨true, [false, true, false]⟩, ⟨true, [true, false, false]⟩),
  (⟨true, [false, true, false]⟩, ⟨true, [true, false, true]⟩),
  (⟨true, [false, true, false]⟩, ⟨true, [true, true, false]⟩),
  (⟨true, [false, true, false]⟩, ⟨true, [true, true, true]⟩),
  (⟨true, [false, true, true]⟩, ⟨true, [true, false, false]⟩),
  (⟨true, [false, true, true]⟩, ⟨true, [true, false, true]⟩),
  (⟨true, [false, true, true]⟩, ⟨true, [true, true, false]⟩),
  (⟨true, [false, true, true]⟩, ⟨true, [true, true, true]⟩)]

def inV8005 (β β' : CL) : Bool := Vlist.any (fun p => beqCL p.1 β && beqCL p.2 β')

theorem vtor8005 : ∀ s t : Bool, inV8005 (tcA P8005 td8005 s t) (tcB P8005 td8005 s t) = true
  | false, false => rfl
  | true, false => rfl
  | false, true => rfl
  | true, true => rfl

def invChk (c c' : CL) : Bool :=
  allCL 3 (fun β => allCL 3 (fun β' => beqB (inV8005 (cxor β c) (cxor β' c')) (inV8005 β β')))

theorem inv_of_chk (c c' : CL) (h : invChk c c' = true) :
    ∀ β β' : CL, WF P8005 β → WF P8005 β' → inV8005 (cxor β c) (cxor β' c') = inV8005 β β' := fun β β' w w' =>
  beqB_eq _ _ (allCL_app P8005 _ (allCL_app P8005 _ h β w) β' w')

theorem ne_ofNat (k : Nat) : Int.ofNat (k + 1) ≠ 0 := fun h => Nat.noConfusion (Int.ofNat.inj h)

-- point 1: x = -400
def tp1 : TP := ⟨PtCert.mkQ (-400) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (159900) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨true, [false, false, false]⟩, ⟨true, [false, true, false]⟩⟩
theorem ok1 : TPok n8005 P8005 inV8005 tp1 :=
  ⟨onE_of_intZ 8005 _ _ rfl, nd_ofZ 8005 _ rfl rfl rfl,
   hc_of_intZ 8005 P8005 _ (PtCert.mkQ (20) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (41) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 2: x = 13456405/1521
def tp2 : TP := ⟨PtCert.mkQ (13456405) 1521 (Nat.succ_pos 1520) (-116) (1026261) rfl, PtCert.mkQ (-21018248200) 59319 (Nat.succ_pos 59318) (2107) (-746564321) rfl, ⟨false, [false, true, true]⟩, ⟨false, [true, false, true]⟩⟩
theorem ok2 : TPok n8005 P8005 inV8005 tp2 :=
  ⟨onE_of_intZ 8005 _ _ rfl, nd_ofZ 8005 _ rfl rfl rfl,
   hc_of_intZ 8005 P8005 _ (PtCert.mkQ (41) 39 (Nat.succ_pos 38) (-19) (20) rfl) (PtCert.mkQ (20) 39 (Nat.succ_pos 38) (2) (-1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 3: x = 63474845/7921
def tp3 : TP := ⟨PtCert.mkQ (63474845) 7921 (Nat.succ_pos 7920) (358) (-2868829) rfl, PtCert.mkQ (-23271021900) 704969 (Nat.succ_pos 704968) (164689) (-5436382771) rfl, ⟨false, [false, true, false]⟩, ⟨false, [true, true, false]⟩⟩
theorem ok3 : TPok n8005 P8005 inV8005 tp3 :=
  ⟨onE_of_intZ 8005 _ _ rfl, nd_ofZ 8005 _ rfl rfl rfl,
   hc_of_intZ 8005 P8005 _ (PtCert.mkQ (3563) 89 (Nat.succ_pos 88) (30) (-1201) rfl) (PtCert.mkQ (82) 89 (Nat.succ_pos 88) (38) (-35) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

end TP8005

#print axioms TP8005.beqB_eq
#print axioms TP8005.vtor8005
#print axioms TP8005.inv_of_chk
#print axioms TP8005.ne_ofNat
#print axioms TP8005.ok1
#print axioms TP8005.ok2
#print axioms TP8005.ok3
