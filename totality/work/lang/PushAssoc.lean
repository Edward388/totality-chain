/-
  lang/PushAssoc — the sum and the product of O_(Q̄_l)/l^k (AlgClos.addK, AlgClos.mulK) are associative up to
  AlgClos.EqK (LGL P2d-0, K7c). Both bracketings live at the level x.lev + y.lev + z.lev = x.lev + (y.lev + z.lev);
  carrying the inner sum (product) there respects it up to congruence (lang/PushRing.push_add, push_mul), the
  carried pieces are the same three elements on both sides (lang/PushTrans.push_at), and in the layer the classes
  satisfy (a + b) + c = a + (b + c), (a b) c = a (b c) (lang/PushRing.eqw_of_class); the congruences are chained by
  lang/PushK.eqw_add_l, eqw_mul_l and lang/PushTrans.eqw_trans_l.
    lev_rot, addK_assoc, mulK_assoc
  Lean 4 core plus lang/PushK; proofs by hand (lib_ring), no axioms.
-/
import lang.PushK
import lib.RingTac

namespace PushAssoc

open DetChain LibRing
open LibInt (intR)
open Found.Mot60 (mk)
open PolQuotZ (QT qRing qred)
open LocDich (intZT)
open NumField (ZP addZ mulZ)
open AlgClos (Tower pushTo EltK EqK addK mulK)
open AvoidPick (add_comm' add_assoc')

theorem lev_rot (x y z : Nat) : y + z + x = x + y + z :=
  (add_comm' (y + z) x).trans (add_assoc' x y z).symm

/-- **the sum is associative up to EqK.** -/
theorem addK_assoc (l : Nat) (hl : 0 < l) (T : Tower l) (hmon : ∀ m, Exists fun g : ZP => T.h m = g ++ [intR.one]) (k : Nat) (x y z : EltK T k) :
    EqK T k (addK T k (addK T k x y) z) (addK T k x (addK T k y z)) := by
  obtain ⟨g, hg⟩ := hmon (x.lev + y.lev + z.lev)
  have hpos := SeqComp.pow_pos' l hl k
  have E1 := PushRing.push_add l hl T hmon k (x.lev + y.lev)
    (pushTo T k x.lev y.lev x.a) (pushTo T k y.lev x.lev y.a) z.lev
  rw [PushTrans.push_at T k x.lev y.lev (x.lev + y.lev) rfl x.a z.lev,
    PushTrans.push_at T k y.lev x.lev (x.lev + y.lev) (add_comm' y.lev x.lev) y.a z.lev, hg] at E1
  have E2 := PushRing.push_add l hl T hmon k (y.lev + z.lev)
    (pushTo T k y.lev z.lev y.a) (pushTo T k z.lev y.lev z.a) x.lev
  rw [PushTrans.push_at T k y.lev z.lev (y.lev + z.lev) rfl y.a x.lev,
    PushTrans.push_at T k z.lev y.lev (y.lev + z.lev) (add_comm' z.lev y.lev) z.a x.lev,
    lev_rot x.lev y.lev z.lev, hg, add_comm' z.lev x.lev, add_comm' y.lev x.lev] at E2
  refine Exists.intro 0 (Exists.intro 0 ⟨add_assoc' x.lev y.lev z.lev, ?_⟩)
  show GalRepW.EqW (T.h (x.lev + y.lev + z.lev)) (Int.ofNat (l ^ k))
    (addZ (pushTo T k (x.lev + y.lev) z.lev (addZ (pushTo T k x.lev y.lev x.a) (pushTo T k y.lev x.lev y.a)))
      (pushTo T k z.lev (x.lev + y.lev) z.a))
    (addZ (pushTo T k x.lev (y.lev + z.lev) x.a)
      (pushTo T k (y.lev + z.lev) x.lev (addZ (pushTo T k y.lev z.lev y.a) (pushTo T k z.lev y.lev z.a))))
  rw [hg]
  have S3 : GalRepW.EqW (g ++ [intR.one]) (Int.ofNat (l ^ k))
      (addZ (addZ (pushTo T k x.lev (y.lev + z.lev) x.a) (pushTo T k y.lev (x.lev + z.lev) y.a))
        (pushTo T k z.lev (x.lev + y.lev) z.a))
      (addZ (pushTo T k x.lev (y.lev + z.lev) x.a)
        (addZ (pushTo T k y.lev (x.lev + z.lev) y.a) (pushTo T k z.lev (x.lev + y.lev) z.a))) := by
    apply PushRing.eqw_of_class
    rw [PushRing.qred_addZ, PushRing.qred_addZ, PushRing.qred_addZ, PushRing.qred_addZ]
    lib_ring
  exact PushTrans.eqw_trans_l g _ _ _ (l ^ k) hpos
    (PushK.eqw_add_l g _ _ _ _ (l ^ k) hpos E1 (PushEq.eqw_refl_l g _ _))
    (PushTrans.eqw_trans_l g _ _ _ (l ^ k) hpos S3
      (PushEq.eqw_symm_l g _ _ (l ^ k) hpos (PushK.eqw_add_l g _ _ _ _ (l ^ k) hpos (PushEq.eqw_refl_l g _ _) E2)))

/-- **the product is associative up to EqK.** -/
theorem mulK_assoc (l : Nat) (hl : 0 < l) (T : Tower l) (hmon : ∀ m, Exists fun g : ZP => T.h m = g ++ [intR.one]) (k : Nat) (x y z : EltK T k) :
    EqK T k (mulK T k (mulK T k x y) z) (mulK T k x (mulK T k y z)) := by
  obtain ⟨g, hg⟩ := hmon (x.lev + y.lev + z.lev)
  have hpos := SeqComp.pow_pos' l hl k
  have E1 := PushRing.push_mul l hl T hmon k (x.lev + y.lev)
    (pushTo T k x.lev y.lev x.a) (pushTo T k y.lev x.lev y.a) z.lev
  rw [PushTrans.push_at T k x.lev y.lev (x.lev + y.lev) rfl x.a z.lev,
    PushTrans.push_at T k y.lev x.lev (x.lev + y.lev) (add_comm' y.lev x.lev) y.a z.lev, hg] at E1
  have E2 := PushRing.push_mul l hl T hmon k (y.lev + z.lev)
    (pushTo T k y.lev z.lev y.a) (pushTo T k z.lev y.lev z.a) x.lev
  rw [PushTrans.push_at T k y.lev z.lev (y.lev + z.lev) rfl y.a x.lev,
    PushTrans.push_at T k z.lev y.lev (y.lev + z.lev) (add_comm' z.lev y.lev) z.a x.lev,
    lev_rot x.lev y.lev z.lev, hg, add_comm' z.lev x.lev, add_comm' y.lev x.lev] at E2
  refine Exists.intro 0 (Exists.intro 0 ⟨add_assoc' x.lev y.lev z.lev, ?_⟩)
  show GalRepW.EqW (T.h (x.lev + y.lev + z.lev)) (Int.ofNat (l ^ k))
    (mulZ (pushTo T k (x.lev + y.lev) z.lev (mulZ (pushTo T k x.lev y.lev x.a) (pushTo T k y.lev x.lev y.a)))
      (pushTo T k z.lev (x.lev + y.lev) z.a))
    (mulZ (pushTo T k x.lev (y.lev + z.lev) x.a)
      (pushTo T k (y.lev + z.lev) x.lev (mulZ (pushTo T k y.lev z.lev y.a) (pushTo T k z.lev y.lev z.a))))
  rw [hg]
  have S3 : GalRepW.EqW (g ++ [intR.one]) (Int.ofNat (l ^ k))
      (mulZ (mulZ (pushTo T k x.lev (y.lev + z.lev) x.a) (pushTo T k y.lev (x.lev + z.lev) y.a))
        (pushTo T k z.lev (x.lev + y.lev) z.a))
      (mulZ (pushTo T k x.lev (y.lev + z.lev) x.a)
        (mulZ (pushTo T k y.lev (x.lev + z.lev) y.a) (pushTo T k z.lev (x.lev + y.lev) z.a))) := by
    apply PushRing.eqw_of_class
    rw [PushRing.qred_mulZ, PushRing.qred_mulZ, PushRing.qred_mulZ, PushRing.qred_mulZ]
    lib_ring
  exact PushTrans.eqw_trans_l g _ _ _ (l ^ k) hpos
    (PushK.eqw_mul_l g _ _ _ _ (l ^ k) hpos E1 (PushEq.eqw_refl_l g _ _))
    (PushTrans.eqw_trans_l g _ _ _ (l ^ k) hpos S3
      (PushEq.eqw_symm_l g _ _ (l ^ k) hpos (PushK.eqw_mul_l g _ _ _ _ (l ^ k) hpos (PushEq.eqw_refl_l g _ _) E2)))

end PushAssoc

#print axioms PushAssoc.lev_rot
#print axioms PushAssoc.addK_assoc
#print axioms PushAssoc.mulK_assoc
