/-
  bsd/TP70189.lean — T39 (goal G289f-4h-5e2/5e3): the image V of E_70189 (32 classes: three Rank3Cert points and E[2])
  and five translation points away from E[2] whose first coordinates span all 32 sign/prime classes, with their
  certificates (points and square roots from tools/g289f4h_tp.py, a computation tool; everything is rechecked here by rfl).
    beqB, beqL, beqCL, inV70189    V-membership by Boolean comparison (no decidability instances)
    vtor70189                       the classes of E[2] lie in V
    tp1 … tp5, ok1 … ok5           the translation points and AssembleN.TPok for each
  Lean 4 core plus bsd/AssembleN, bsd/Tor70189, bsd/PtCertZ.
-/
import bsd.AssembleN
import bsd.Tor70189
import bsd.PtCertZ

set_option maxRecDepth 100000

namespace TP70189
open DetChain LibRing LibRat LibInt QModel QCls SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN
  QModelZ TorGen Tor70189 AssembleN PtCertZ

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
  (⟨false, [false, false, false, true]⟩, ⟨false, [false, true, false, false]⟩),
  (⟨false, [false, false, false, true]⟩, ⟨false, [false, true, true, false]⟩),
  (⟨false, [false, false, true, false]⟩, ⟨false, [true, false, false, false]⟩),
  (⟨false, [false, false, true, false]⟩, ⟨false, [true, false, true, false]⟩),
  (⟨false, [false, false, true, true]⟩, ⟨false, [true, true, false, false]⟩),
  (⟨false, [false, false, true, true]⟩, ⟨false, [true, true, true, false]⟩),
  (⟨false, [false, true, false, false]⟩, ⟨false, [false, true, false, false]⟩),
  (⟨false, [false, true, false, false]⟩, ⟨false, [false, true, true, false]⟩),
  (⟨false, [false, true, false, true]⟩, ⟨false, [false, false, false, false]⟩),
  (⟨false, [false, true, false, true]⟩, ⟨false, [false, false, true, false]⟩),
  (⟨false, [false, true, true, false]⟩, ⟨false, [true, true, false, false]⟩),
  (⟨false, [false, true, true, false]⟩, ⟨false, [true, true, true, false]⟩),
  (⟨false, [false, true, true, true]⟩, ⟨false, [true, false, false, false]⟩),
  (⟨false, [false, true, true, true]⟩, ⟨false, [true, false, true, false]⟩),
  (⟨true, [false, false, false, false]⟩, ⟨true, [false, true, false, true]⟩),
  (⟨true, [false, false, false, false]⟩, ⟨true, [false, true, true, true]⟩),
  (⟨true, [false, false, false, true]⟩, ⟨true, [false, false, false, true]⟩),
  (⟨true, [false, false, false, true]⟩, ⟨true, [false, false, true, true]⟩),
  (⟨true, [false, false, true, false]⟩, ⟨true, [true, true, false, true]⟩),
  (⟨true, [false, false, true, false]⟩, ⟨true, [true, true, true, true]⟩),
  (⟨true, [false, false, true, true]⟩, ⟨true, [true, false, false, true]⟩),
  (⟨true, [false, false, true, true]⟩, ⟨true, [true, false, true, true]⟩),
  (⟨true, [false, true, false, false]⟩, ⟨true, [false, false, false, true]⟩),
  (⟨true, [false, true, false, false]⟩, ⟨true, [false, false, true, true]⟩),
  (⟨true, [false, true, false, true]⟩, ⟨true, [false, true, false, true]⟩),
  (⟨true, [false, true, false, true]⟩, ⟨true, [false, true, true, true]⟩),
  (⟨true, [false, true, true, false]⟩, ⟨true, [true, false, false, true]⟩),
  (⟨true, [false, true, true, false]⟩, ⟨true, [true, false, true, true]⟩),
  (⟨true, [false, true, true, true]⟩, ⟨true, [true, true, false, true]⟩),
  (⟨true, [false, true, true, true]⟩, ⟨true, [true, true, true, true]⟩)]

def inV70189 (β β' : CL) : Bool := Vlist.any (fun p => beqCL p.1 β && beqCL p.2 β')

theorem vtor70189 : ∀ s t : Bool, inV70189 (tcA P70189 td70189 s t) (tcB P70189 td70189 s t) = true
  | false, false => rfl
  | true, false => rfl
  | false, true => rfl
  | true, true => rfl

def invChk (c c' : CL) : Bool :=
  allCL 4 (fun β => allCL 4 (fun β' => beqB (inV70189 (cxor β c) (cxor β' c')) (inV70189 β β')))

theorem inv_of_chk (c c' : CL) (h : invChk c c' = true) :
    ∀ β β' : CL, WF P70189 β → WF P70189 β' → inV70189 (cxor β c) (cxor β' c') = inV70189 β β' := fun β β' w w' =>
  beqB_eq _ _ (allCL_app P70189 _ (allCL_app P70189 _ h β w) β' w')

theorem ne_ofNat (k : Nat) : Int.ofNat (k + 1) ≠ 0 := fun h => Nat.noConfusion (Int.ofNat.inj h)

-- point 1: x = 392533
def tp1 : TP := ⟨PtCert.mkQ (392533) 1 (Nat.succ_pos 0) (0) (1) rfl, PtCert.mkQ (241968012) 1 (Nat.succ_pos 0) (0) (1) rfl, ⟨false, [false, false, true, false]⟩, ⟨false, [true, false, true, false]⟩⟩
theorem ok1 : TPok n70189 P70189 inV70189 tp1 :=
  ⟨onE_of_intZ 70189 _ _ rfl, nd_ofZ 70189 _ rfl rfl rfl,
   hc_of_intZ 70189 P70189 _ (PtCert.mkQ (103) 1 (Nat.succ_pos 0) (0) (1) rfl) (PtCert.mkQ (66) 1 (Nat.succ_pos 0) (0) (1) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 2: x = 638428/9
def tp2 : TP := ⟨PtCert.mkQ (638428) 9 (Nat.succ_pos 8) (-2) (141873) rfl, PtCert.mkQ (73856818) 27 (Nat.succ_pos 26) (10) (-27354377) rfl, ⟨false, [false, true, false, false]⟩, ⟨false, [false, true, false, false]⟩⟩
theorem ok2 : TPok n70189 P70189 inV70189 tp2 :=
  ⟨onE_of_intZ 70189 _ _ rfl, nd_ofZ 70189 _ rfl rfl rfl,
   hc_of_intZ 70189 P70189 _ (PtCert.mkQ (302) 3 (Nat.succ_pos 2) (-1) (101) rfl) (PtCert.mkQ (31) 3 (Nat.succ_pos 2) (1) (-10) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 3: x = -8263332/169
def tp3 : TP := ⟨PtCert.mkQ (-8263332) 169 (Nat.succ_pos 168) (-79) (3862741) rfl, PtCert.mkQ (-24463343982) 2197 (Nat.succ_pos 2196) (51) (-567879173) rfl, ⟨true, [false, true, false, true]⟩, ⟨true, [false, true, false, true]⟩⟩
theorem ok3 : TPok n70189 P70189 inV70189 tp3 :=
  ⟨onE_of_intZ 70189 _ _ rfl, nd_ofZ 70189 _ rfl rfl rfl,
   hc_of_intZ 70189 P70189 _ (PtCert.mkQ (66) 13 (Nat.succ_pos 12) (1) (-5) rfl) (PtCert.mkQ (103) 13 (Nat.succ_pos 12) (-1) (8) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

-- point 4: x = 314924764/3249
def tp4 : TP := ⟨PtCert.mkQ (314924764) 3249 (Nat.succ_pos 3248) (520) (-50403471) rfl, PtCert.mkQ (-3854362141630) 185193 (Nat.succ_pos 185192) (84682) (-1762459136563) rfl, ⟨false, [false, false, false, true]⟩, ⟨false, [false, true, false, false]⟩⟩
theorem ok4 : TPok n70189 P70189 inV70189 tp4 :=
  ⟨onE_of_intZ 70189 _ _ rfl, nd_ofZ 70189 _ rfl rfl rfl,
   hc_of_intZ 70189 P70189 _ (PtCert.mkQ (1078) 57 (Nat.succ_pos 56) (-23) (435) rfl) (PtCert.mkQ (3523) 57 (Nat.succ_pos 56) (-26) (1607) rfl) _ _ _ _
     (fun h => Nat.noConfusion (Int.ofNat.inj h)) (fun h => Nat.noConfusion (Int.ofNat.inj h)) rfl rfl,
   rfl, rfl, inv_of_chk _ _ rfl⟩

end TP70189

#print axioms TP70189.beqB_eq
#print axioms TP70189.vtor70189
#print axioms TP70189.inv_of_chk
#print axioms TP70189.ne_ofNat
#print axioms TP70189.ok1
#print axioms TP70189.ok2
#print axioms TP70189.ok3
#print axioms TP70189.ok4
