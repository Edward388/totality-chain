/-
  lang/PushK2 — the ring operations of AlgClos on O_(Q̄_l)/l^k are well defined (LGL P2d-0, K7c). addK and mulK are
  commutative up to AlgClos.EqK: the two representatives live at the levels x.lev + z.lev = z.lev + x.lev and are
  the sum (product) of the same two classes in the other order (addK_comm, mulK_comm, through
  lang/PushRing.eqw_of_class). With lang/PushK (first argument) and the symmetry and transitivity of EqK
  (lang/PushEq, lang/PushTrans) they respect EqK in the second argument (addK_eqK_r, mulK_eqK_r) and in both
  (addK_eqK, mulK_eqK).
    addK_comm, addK_eqK_r, addK_eqK, mulK_comm, mulK_eqK_r, mulK_eqK
  Lean 4 core plus lang/PushK; proofs by hand (lib_ring), no axioms.
-/
import lang.PushK
import lib.RingTac

namespace PushK2

open DetChain LibRing
open LibInt (intR)
open Found.Mot60 (mk)
open PolQuotZ (QT qRing qred)
open LocDich (intZT)
open NumField (ZP addZ mulZ)
open AlgClos (Tower pushTo EltK EqK addK mulK)
open AvoidPick (add_comm')

/-- **the sum is commutative up to EqK.** -/
theorem addK_comm (l : Nat) (T : Tower l) (hmon : ∀ m, Exists fun g : ZP => T.h m = g ++ [intR.one]) (k : Nat) (x z : EltK T k) : EqK T k (addK T k x z) (addK T k z x) := by
  obtain ⟨g, hg⟩ := hmon (x.lev + z.lev)
  refine Exists.intro 0 (Exists.intro 0 ⟨add_comm' x.lev z.lev, ?_⟩)
  show GalRepW.EqW (T.h (x.lev + z.lev)) (Int.ofNat (l ^ k))
    (addZ (pushTo T k x.lev z.lev x.a) (pushTo T k z.lev x.lev z.a))
    (addZ (pushTo T k z.lev x.lev z.a) (pushTo T k x.lev z.lev x.a))
  rw [hg]
  apply PushRing.eqw_of_class
  rw [PushRing.qred_addZ, PushRing.qred_addZ]
  lib_ring

/-- **the sum respects EqK in the second argument.** -/
theorem addK_eqK_r (l : Nat) (hl : 0 < l) (T : Tower l) (hmon : ∀ m, Exists fun g : ZP => T.h m = g ++ [intR.one]) (k : Nat) (x y z : EltK T k) (h : EqK T k x y) : EqK T k (addK T k z x) (addK T k z y) :=
  PushTrans.eqK_trans l hl T hmon k _ _ _ (PushEq.eqK_symm l hl T hmon k _ _ (addK_comm l T hmon k x z))
    (PushTrans.eqK_trans l hl T hmon k _ _ _ (PushK.addK_eqK_l l hl T hmon k x y z h) (addK_comm l T hmon k y z))

/-- **the sum is well defined on O/l^k.** -/
theorem addK_eqK (l : Nat) (hl : 0 < l) (T : Tower l) (hmon : ∀ m, Exists fun g : ZP => T.h m = g ++ [intR.one]) (k : Nat) (x x' y y' : EltK T k) (hx : EqK T k x x') (hy : EqK T k y y') :
    EqK T k (addK T k x y) (addK T k x' y') :=
  PushTrans.eqK_trans l hl T hmon k _ _ _ (PushK.addK_eqK_l l hl T hmon k x x' y hx) (addK_eqK_r l hl T hmon k y y' x' hy)

/-- **the product is commutative up to EqK.** -/
theorem mulK_comm (l : Nat) (T : Tower l) (hmon : ∀ m, Exists fun g : ZP => T.h m = g ++ [intR.one]) (k : Nat) (x z : EltK T k) : EqK T k (mulK T k x z) (mulK T k z x) := by
  obtain ⟨g, hg⟩ := hmon (x.lev + z.lev)
  refine Exists.intro 0 (Exists.intro 0 ⟨add_comm' x.lev z.lev, ?_⟩)
  show GalRepW.EqW (T.h (x.lev + z.lev)) (Int.ofNat (l ^ k))
    (mulZ (pushTo T k x.lev z.lev x.a) (pushTo T k z.lev x.lev z.a))
    (mulZ (pushTo T k z.lev x.lev z.a) (pushTo T k x.lev z.lev x.a))
  rw [hg]
  apply PushRing.eqw_of_class
  rw [PushRing.qred_mulZ, PushRing.qred_mulZ]
  lib_ring

/-- **the product respects EqK in the second argument.** -/
theorem mulK_eqK_r (l : Nat) (hl : 0 < l) (T : Tower l) (hmon : ∀ m, Exists fun g : ZP => T.h m = g ++ [intR.one]) (k : Nat) (x y z : EltK T k) (h : EqK T k x y) : EqK T k (mulK T k z x) (mulK T k z y) :=
  PushTrans.eqK_trans l hl T hmon k _ _ _ (PushEq.eqK_symm l hl T hmon k _ _ (mulK_comm l T hmon k x z))
    (PushTrans.eqK_trans l hl T hmon k _ _ _ (PushK.mulK_eqK_l l hl T hmon k x y z h) (mulK_comm l T hmon k y z))

/-- **the product is well defined on O/l^k.** -/
theorem mulK_eqK (l : Nat) (hl : 0 < l) (T : Tower l) (hmon : ∀ m, Exists fun g : ZP => T.h m = g ++ [intR.one]) (k : Nat) (x x' y y' : EltK T k) (hx : EqK T k x x') (hy : EqK T k y y') :
    EqK T k (mulK T k x y) (mulK T k x' y') :=
  PushTrans.eqK_trans l hl T hmon k _ _ _ (PushK.mulK_eqK_l l hl T hmon k x x' y hx) (mulK_eqK_r l hl T hmon k y y' x' hy)

end PushK2

#print axioms PushK2.addK_comm
#print axioms PushK2.addK_eqK_r
#print axioms PushK2.addK_eqK
#print axioms PushK2.mulK_comm
#print axioms PushK2.mulK_eqK_r
#print axioms PushK2.mulK_eqK
