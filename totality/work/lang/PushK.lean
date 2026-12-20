/-
  lang/PushK — the ring operations of AlgClos on O_(Q̄_l)/l^k respect equality (LGL P2d-0, K7c: AlgClos.addK and
  AlgClos.mulK are well defined up to AlgClos.EqK). In a layer, congruence modulo (G, M) respects sums and
  products (eqw_add_l, eqw_mul_l: from lang/EqwClass.eqw_sub, a = b + i(M) y, the identities
  (a + b) - (a' + b') = M (y1 + y2) and a b - a' b' = M (b' y1 + a' y2 + M y1 y2) in the layer ring), and carrying
  an element along the tower respects sums and products up to congruence (lang/PushRing). Both facts together give
      EqK x y  ->  EqK (addK x z) (addK y z)   and   EqK x y  ->  EqK (mulK x z) (mulK y z)
  (addK_eqK_l, mulK_eqK_l): the first arguments are carried to the common level x.lev + z.lev + d of the two
  representatives, where the z-parts become literally the same element and the x-parts are congruent by
  lang/PushEq.push_eqw.
    eqw_add_l, eqw_mul_l, lev_swap, lev3, parts, addK_eqK_l, mulK_eqK_l
  Lean 4 core plus lang/PushRing; proofs by hand (lib_ring), no axioms.
-/
import lang.PushRing
import lib.RingTac

namespace PushK

open DetChain LibRing
open LibInt (intR)
open Found.Mot60 (mk)
open PolQuotZ (QT qRing qred)
open AdjRootZ (iota)
open LocDich (intZT)
open NumField (ZP addZ negZ mulZ)
open AlgClos (Tower pushTo EltK EqK addK mulK)
open AvoidPick (add_comm' add_assoc')

/-- **congruence in a layer respects sums.** -/
theorem eqw_add_l (g a a' b b' : ZP) (M : Nat) (hM : 0 < M)
    (h1 : GalRepW.EqW (g ++ [intR.one]) (Int.ofNat M) a a')
    (h2 : GalRepW.EqW (g ++ [intR.one]) (Int.ofNat M) b b') :
    GalRepW.EqW (g ++ [intR.one]) (Int.ofNat M) (addZ a b) (addZ a' b') := by
  obtain ⟨y1, hy1⟩ := EqwClass.eqw_sub g a a' M hM h1
  obtain ⟨y2, hy2⟩ := EqwClass.eqw_sub g b b' M hM h2
  apply RootSeqLayer.eqw_of
  apply SeqComp.class_eqw' g _ (Int.ofNat M)
    ((qRing intR intZT g).add (qred intR intZT g y1) (qred intR intZT g y2))
  rw [RootSeqLayer.qred_sub, PushRing.qred_addZ, PushRing.qred_addZ, hy1, hy2]
  show (qRing intR intZT g).add _ ((qRing intR intZT g).neg _) = _
  lib_ring

/-- **congruence in a layer respects products.** -/
theorem eqw_mul_l (g a a' b b' : ZP) (M : Nat) (hM : 0 < M)
    (h1 : GalRepW.EqW (g ++ [intR.one]) (Int.ofNat M) a a')
    (h2 : GalRepW.EqW (g ++ [intR.one]) (Int.ofNat M) b b') :
    GalRepW.EqW (g ++ [intR.one]) (Int.ofNat M) (mulZ a b) (mulZ a' b') := by
  obtain ⟨y1, hy1⟩ := EqwClass.eqw_sub g a a' M hM h1
  obtain ⟨y2, hy2⟩ := EqwClass.eqw_sub g b b' M hM h2
  apply RootSeqLayer.eqw_of
  apply SeqComp.class_eqw' g _ (Int.ofNat M)
    ((qRing intR intZT g).add
      ((qRing intR intZT g).add
        ((qRing intR intZT g).mul (qred intR intZT g (mk intR intZT b')) (qred intR intZT g y1))
        ((qRing intR intZT g).mul (qred intR intZT g (mk intR intZT a')) (qred intR intZT g y2)))
      ((qRing intR intZT g).mul ((iota intR intZT g).f (Int.ofNat M))
        ((qRing intR intZT g).mul (qred intR intZT g y1) (qred intR intZT g y2))))
  rw [RootSeqLayer.qred_sub, PushRing.qred_mulZ, PushRing.qred_mulZ, hy1, hy2]
  show (qRing intR intZT g).add _ ((qRing intR intZT g).neg _) = _
  lib_ring

/-- the common level of the two sums. -/
theorem lev_swap (x y z d e : Nat) (hle : x + d = y + e) : y + z + e = x + z + d := by
  calc y + z + e = y + (z + e) := add_assoc' y z e
    _ = y + (e + z) := congrArg (fun t => y + t) (add_comm' z e)
    _ = y + e + z := (add_assoc' y e z).symm
    _ = x + d + z := congrArg (fun t => t + z) hle.symm
    _ = x + (d + z) := add_assoc' x d z
    _ = x + (z + d) := congrArg (fun t => x + t) (add_comm' d z)
    _ = x + z + d := (add_assoc' x z d).symm

theorem lev3 (a b c : Nat) : a + b + c = a + c + b := by
  rw [add_assoc' a b c, add_comm' b c, ← add_assoc' a c b]

/-- the carried first arguments are congruent, the carried second arguments are equal. -/
theorem parts (l : Nat) (hl : 0 < l) (T : Tower l) (hmon : ∀ m, Exists fun g : ZP => T.h m = g ++ [intR.one]) (k : Nat) (x y z : EltK T k) (d e : Nat) (hle : x.lev + d = y.lev + e)
    (hw : GalRepW.EqW (T.h (x.lev + d)) (Int.ofNat (l ^ k)) (pushTo T k x.lev d x.a) (pushTo T k y.lev e y.a)) :
    GalRepW.EqW (T.h (x.lev + z.lev + d)) (Int.ofNat (l ^ k))
        (pushTo T k (x.lev + z.lev) d (pushTo T k x.lev z.lev x.a))
        (pushTo T k (y.lev + z.lev) e (pushTo T k y.lev z.lev y.a))
      ∧ pushTo T k (x.lev + z.lev) d (pushTo T k z.lev x.lev z.a)
        = pushTo T k (y.lev + z.lev) e (pushTo T k z.lev y.lev z.a) := by
  have hA := PushEq.push_eqw l hl T hmon k (x.lev + d) _ _ hw z.lev
  rw [PushTrans.push_comp T k x.lev d x.a z.lev,
    PushTrans.push_at T k y.lev e (x.lev + d) hle.symm y.a z.lev,
    lev3 x.lev d z.lev, add_comm' d z.lev, add_comm' e z.lev] at hA
  refine ⟨?_, ?_⟩
  · rw [PushTrans.push_at T k x.lev z.lev (x.lev + z.lev) rfl x.a d,
      PushTrans.push_at T k y.lev z.lev (y.lev + z.lev) rfl y.a e]
    exact hA
  · rw [PushTrans.push_at T k z.lev x.lev (x.lev + z.lev) (add_comm' z.lev x.lev) z.a d,
      PushTrans.push_at T k z.lev y.lev (y.lev + z.lev) (add_comm' z.lev y.lev) z.a e, hle]

/-- **addK respects equality in its first argument.** -/
theorem addK_eqK_l (l : Nat) (hl : 0 < l) (T : Tower l) (hmon : ∀ m, Exists fun g : ZP => T.h m = g ++ [intR.one]) (k : Nat) (x y z : EltK T k) (h : EqK T k x y) : EqK T k (addK T k x z) (addK T k y z) := by
  obtain ⟨d, e, hle, hw⟩ := h
  obtain ⟨hcong, heq⟩ := parts l hl T hmon k x y z d e hle hw
  obtain ⟨g, hg⟩ := hmon (x.lev + z.lev + d)
  have hpos := SeqComp.pow_pos' l hl k
  have E1 := PushRing.push_add l hl T hmon k (x.lev + z.lev)
    (pushTo T k x.lev z.lev x.a) (pushTo T k z.lev x.lev z.a) d
  have E2 := PushRing.push_add l hl T hmon k (y.lev + z.lev)
    (pushTo T k y.lev z.lev y.a) (pushTo T k z.lev y.lev z.a) e
  rw [lev_swap x.lev y.lev z.lev d e hle] at E2
  rw [hg] at E1 E2 hcong
  refine Exists.intro d (Exists.intro e ⟨(lev_swap x.lev y.lev z.lev d e hle).symm, ?_⟩)
  show GalRepW.EqW (T.h (x.lev + z.lev + d)) _ (pushTo T k (x.lev + z.lev) d (addZ _ _)) _
  rw [hg]
  refine PushTrans.eqw_trans_l g _ _ _ (l ^ k) hpos E1 ?_
  refine PushTrans.eqw_trans_l g _ _ _ (l ^ k) hpos ?_ (PushEq.eqw_symm_l g _ _ (l ^ k) hpos E2)
  rw [heq]
  exact eqw_add_l g _ _ _ _ (l ^ k) hpos hcong (PushEq.eqw_refl_l g _ _)

/-- **mulK respects equality in its first argument.** -/
theorem mulK_eqK_l (l : Nat) (hl : 0 < l) (T : Tower l) (hmon : ∀ m, Exists fun g : ZP => T.h m = g ++ [intR.one]) (k : Nat) (x y z : EltK T k) (h : EqK T k x y) : EqK T k (mulK T k x z) (mulK T k y z) := by
  obtain ⟨d, e, hle, hw⟩ := h
  obtain ⟨hcong, heq⟩ := parts l hl T hmon k x y z d e hle hw
  obtain ⟨g, hg⟩ := hmon (x.lev + z.lev + d)
  have hpos := SeqComp.pow_pos' l hl k
  have E1 := PushRing.push_mul l hl T hmon k (x.lev + z.lev)
    (pushTo T k x.lev z.lev x.a) (pushTo T k z.lev x.lev z.a) d
  have E2 := PushRing.push_mul l hl T hmon k (y.lev + z.lev)
    (pushTo T k y.lev z.lev y.a) (pushTo T k z.lev y.lev z.a) e
  rw [lev_swap x.lev y.lev z.lev d e hle] at E2
  rw [hg] at E1 E2 hcong
  refine Exists.intro d (Exists.intro e ⟨(lev_swap x.lev y.lev z.lev d e hle).symm, ?_⟩)
  show GalRepW.EqW (T.h (x.lev + z.lev + d)) _ (pushTo T k (x.lev + z.lev) d (mulZ _ _)) _
  rw [hg]
  refine PushTrans.eqw_trans_l g _ _ _ (l ^ k) hpos E1 ?_
  refine PushTrans.eqw_trans_l g _ _ _ (l ^ k) hpos ?_ (PushEq.eqw_symm_l g _ _ (l ^ k) hpos E2)
  rw [heq]
  exact eqw_mul_l g _ _ _ _ (l ^ k) hpos hcong (PushEq.eqw_refl_l g _ _)

end PushK

#print axioms PushK.eqw_add_l
#print axioms PushK.eqw_mul_l
#print axioms PushK.lev_swap
#print axioms PushK.lev3
#print axioms PushK.parts
#print axioms PushK.addK_eqK_l
#print axioms PushK.mulK_eqK_l
