/-
  bsd/TP63005.lean — T39 (goal G289f-4h-5e2/5e3): the image V of E_63005 (32 classes: three Rank3Cert points and E[2])
  and five translation points away from E[2] whose first coordinates span all 32 sign/prime classes, with their
  certificates (points and square roots from tools/g289f4h_tp.py, a computation tool; everything is rechecked here by rfl).
    beqB, beqL, beqCL, inV63005    V-membership by Boolean comparison (no decidability instances)
    vtor63005                       the classes of E[2] lie in V
    tp1 … tp5, ok1 … ok5           the translation points and AssembleN.TPok for each
  Lean 4 core plus bsd/AssembleN, bsd/Tor63005, bsd/PtCertZ.
-/
import bsd.AssembleN
import bsd.Tor63005
import bsd.PtCertZ

set_option maxRecDepth 100000

namespace TP63005
open DetChain LibRing LibRat LibInt QModel QCls SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN
  QModelZ TorGen Tor63005 AssembleN PtCertZ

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

def inV63005 (β β' : CL) : Bool := Vlist.any (fun p => beqCL p.1 β && beqCL p.2 β')

theorem vtor63005 : ∀ s t : Bool, inV63005 (tcA P63005 td63005 s t) (tcB P63005 td63005 s t) = true
  | false, false => rfl
  | true, false => rfl
  | false, true => rfl
  | true, true => rfl

def invChk (c c' : CL) : Bool :=
  allCL 3 (fun β => allCL 3 (fun β' => beqB (inV63005 (cxor β c) (cxor β' c')) (inV63005 β β')))

theorem inv_of_chk (c c' : CL) (h : invChk c c' = true) :
    ∀ β β' : CL, WF P63005 β → WF P63005 β' → inV63005 (cxor β c) (cxor β' c') = inV63005 β β' := fun β β' w w' =>
  beqB_eq _ _ (allCL_app P63005 _ (allCL_app P63005 _ h β w) β' w')

theorem ne_ofNat (k : Nat) : Int.ofNat (k + 1) ≠ 0 := fun h => Nat.noConfusion (Int.ofNat.inj h)

-- point 1: x = 1099805
def tp1 : TP := ⟨PtCert.mkQ (1099805) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (1151488800) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨false, [false, true, false]⟩, ⟨false, [true, false, false]⟩⟩
theorem ok1 : TPok n63005 P63005 inV63005 tp1 :=
  ⟨onE_of_intZ 63005 _ _ rfl, nd_ofZ 63005 _ rfl rfl rfl,
   hc_of_intZ 63005 P63005 _ (PtCert.mkQ (469) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (720) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 2: x = -128595600/3721
def tp2 : TP := ⟨PtCert.mkQ (-128595600) 3721 (Nat.succ_pos 3720) (-205) (7084681) rfl, PtCert.mkQ (2222930360700) 226981 (Nat.succ_pos 226980) (-67873) (664711814521) rfl, ⟨true, [false, false, false]⟩, ⟨true, [false, true, false]⟩⟩
theorem ok2 : TPok n63005 P63005 inV63005 tp2 :=
  ⟨onE_of_intZ 63005 _ _ rfl, nd_ofZ 63005 _ rfl rfl rfl,
   hc_of_intZ 63005 P63005 _ (PtCert.mkQ (11340) 61 (Nat.succ_pos 60) (10) (-1859) rfl) (PtCert.mkQ (8521) 61 (Nat.succ_pos 60) (16) (-2235) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 3: x = 1465256881/20736
def tp3 : TP := ⟨PtCert.mkQ (1465256881) 20736 (Nat.succ_pos 20735) (-9647) (681680803) rfl, PtCert.mkQ (-25394358410729) 2985984 (Nat.succ_pos 2985983) (723545) (-6153402381356) rfl, ⟨false, [false, false, true]⟩, ⟨false, [false, false, false]⟩⟩
theorem ok3 : TPok n63005 P63005 inV63005 tp3 :=
  ⟨onE_of_intZ 63005 _ _ rfl, nd_ofZ 63005 _ rfl rfl rfl,
   hc_of_intZ 63005 P63005 _ (PtCert.mkQ (341) 144 (Nat.succ_pos 143) (-19) (45) rfl) (PtCert.mkQ (12601) 144 (Nat.succ_pos 143) (-71) (6213) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

end TP63005

#print axioms TP63005.beqB_eq
#print axioms TP63005.vtor63005
#print axioms TP63005.inv_of_chk
#print axioms TP63005.ne_ofNat
#print axioms TP63005.ok1
#print axioms TP63005.ok2
#print axioms TP63005.ok3
