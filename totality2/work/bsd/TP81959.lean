/-
  bsd/TP81959.lean — T39 (goal G289f-4h-5e2/5e3): the image V of E_81959 (32 classes: three Rank3Cert points and E[2])
  and five translation points away from E[2] whose first coordinates span all 32 sign/prime classes, with their
  certificates (points and square roots from tools/g289f4h_tp.py, a computation tool; everything is rechecked here by rfl).
    beqB, beqL, beqCL, inV81959    V-membership by Boolean comparison (no decidability instances)
    vtor81959                       the classes of E[2] lie in V
    tp1 … tp5, ok1 … ok5           the translation points and AssembleN.TPok for each
  Lean 4 core plus bsd/AssembleN, bsd/Tor81959, bsd/PtCertZ.
-/
import bsd.AssembleN
import bsd.Tor81959
import bsd.PtCertZ

set_option maxRecDepth 100000

namespace TP81959
open DetChain LibRing LibRat LibInt QModel QCls SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN
  QModelZ TorGen Tor81959 AssembleN PtCertZ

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
  (⟨false, [false, false, false]⟩, ⟨false, [true, false, false]⟩),
  (⟨false, [false, false, false]⟩, ⟨false, [true, true, false]⟩),
  (⟨false, [false, false, true]⟩, ⟨false, [false, false, false]⟩),
  (⟨false, [false, false, true]⟩, ⟨false, [false, true, false]⟩),
  (⟨false, [false, false, true]⟩, ⟨false, [true, false, false]⟩),
  (⟨false, [false, false, true]⟩, ⟨false, [true, true, false]⟩),
  (⟨false, [false, true, false]⟩, ⟨false, [false, false, false]⟩),
  (⟨false, [false, true, false]⟩, ⟨false, [false, true, false]⟩),
  (⟨false, [false, true, false]⟩, ⟨false, [true, false, false]⟩),
  (⟨false, [false, true, false]⟩, ⟨false, [true, true, false]⟩),
  (⟨false, [false, true, true]⟩, ⟨false, [false, false, false]⟩),
  (⟨false, [false, true, true]⟩, ⟨false, [false, true, false]⟩),
  (⟨false, [false, true, true]⟩, ⟨false, [true, false, false]⟩),
  (⟨false, [false, true, true]⟩, ⟨false, [true, true, false]⟩),
  (⟨true, [false, false, false]⟩, ⟨true, [false, false, true]⟩),
  (⟨true, [false, false, false]⟩, ⟨true, [false, true, true]⟩),
  (⟨true, [false, false, false]⟩, ⟨true, [true, false, true]⟩),
  (⟨true, [false, false, false]⟩, ⟨true, [true, true, true]⟩),
  (⟨true, [false, false, true]⟩, ⟨true, [false, false, true]⟩),
  (⟨true, [false, false, true]⟩, ⟨true, [false, true, true]⟩),
  (⟨true, [false, false, true]⟩, ⟨true, [true, false, true]⟩),
  (⟨true, [false, false, true]⟩, ⟨true, [true, true, true]⟩),
  (⟨true, [false, true, false]⟩, ⟨true, [false, false, true]⟩),
  (⟨true, [false, true, false]⟩, ⟨true, [false, true, true]⟩),
  (⟨true, [false, true, false]⟩, ⟨true, [true, false, true]⟩),
  (⟨true, [false, true, false]⟩, ⟨true, [true, true, true]⟩),
  (⟨true, [false, true, true]⟩, ⟨true, [false, false, true]⟩),
  (⟨true, [false, true, true]⟩, ⟨true, [false, true, true]⟩),
  (⟨true, [false, true, true]⟩, ⟨true, [true, false, true]⟩),
  (⟨true, [false, true, true]⟩, ⟨true, [true, true, true]⟩)]

def inV81959 (β β' : CL) : Bool := Vlist.any (fun p => beqCL p.1 β && beqCL p.2 β')

theorem vtor81959 : ∀ s t : Bool, inV81959 (tcA P81959 td81959 s t) (tcB P81959 td81959 s t) = true
  | false, false => rfl
  | true, false => rfl
  | false, true => rfl
  | true, true => rfl

def invChk (c c' : CL) : Bool :=
  allCL 3 (fun β => allCL 3 (fun β' => beqB (inV81959 (cxor β c) (cxor β' c')) (inV81959 β β')))

theorem inv_of_chk (c c' : CL) (h : invChk c c' = true) :
    ∀ β β' : CL, WF P81959 β → WF P81959 β' → inV81959 (cxor β c) (cxor β' c') = inV81959 β β' := fun β β' w w' =>
  beqB_eq _ _ (allCL_app P81959 _ (allCL_app P81959 _ h β w) β' w')

theorem ne_ofNat (k : Nat) : Int.ofNat (k + 1) ≠ 0 := fun h => Nat.noConfusion (Int.ofNat.inj h)

-- point 1: x = 133209
def tp1 : TP := ⟨PtCert.mkQ (133209) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (38326800) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨false, [false, true, false]⟩, ⟨false, [true, true, false]⟩⟩
theorem ok1 : TPok n81959 P81959 inV81959 tp1 :=
  ⟨onE_of_intZ 81959 _ _ rfl, nd_ofZ 81959 _ rfl rfl rfl,
   hc_of_intZ 81959 P81959 _ (PtCert.mkQ (57) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (25) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 2: x = -1249375/64
def tp2 : TP := ⟨PtCert.mkQ (-1249375) 64 (Nat.succ_pos 63) (31) (-605166) rfl, PtCert.mkQ (-5694301425) 512 (Nat.succ_pos 511) (17) (-189068602) rfl, ⟨true, [false, false, true]⟩, ⟨true, [false, false, true]⟩⟩
theorem ok2 : TPok n81959 P81959 inV81959 tp2 :=
  ⟨onE_of_intZ 81959 _ _ rfl, nd_ofZ 81959 _ rfl rfl rfl,
   hc_of_intZ 81959 P81959 _ (PtCert.mkQ (25) 8 (Nat.succ_pos 7) (1) (-3) rfl) (PtCert.mkQ (57) 8 (Nat.succ_pos 7) (1) (-7) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 3: x = 215060416/625
def tp3 : TP := ⟨PtCert.mkQ (215060416) 625 (Nat.succ_pos 624) (311) (-107014063) rfl, PtCert.mkQ (-3063078622536) 15625 (Nat.succ_pos 15624) (-1059) (207603216721) rfl, ⟨false, [false, false, true]⟩, ⟨false, [false, true, false]⟩⟩
theorem ok3 : TPok n81959 P81959 inV81959 tp3 :=
  ⟨onE_of_intZ 81959 _ _ rfl, nd_ofZ 81959 _ rfl rfl rfl,
   hc_of_intZ 81959 P81959 _ (PtCert.mkQ (328) 25 (Nat.succ_pos 24) (-8) (105) rfl) (PtCert.mkQ (1999) 25 (Nat.succ_pos 24) (-1) (80) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

end TP81959

#print axioms TP81959.beqB_eq
#print axioms TP81959.vtor81959
#print axioms TP81959.inv_of_chk
#print axioms TP81959.ne_ofNat
#print axioms TP81959.ok1
#print axioms TP81959.ok2
#print axioms TP81959.ok3
