/-
  lang/PushDist — the product of O_(Q̄_l)/l^k distributes over the sum up to AlgClos.EqK (LGL P2d-0, K7c).
  The two sides live at different levels: x (y + z) at x.lev + (y.lev + z.lev), and x y + x z at
  (x.lev + y.lev) + (x.lev + z.lev); the left side is carried x.lev levels further, so both sit at
  L = x.lev + (y.lev + z.lev) + x.lev. Carrying respects sums and products up to congruence (lang/PushRing.push_add,
  push_mul), carried pieces are the same three elements on both sides once their distances are matched (lev_a1,
  lev_a2, lev_b, lev_c, lang/PushTrans.push_at), and in the layer the classes satisfy a (b + c) = a b + a c
  (lang/PushRing.eqw_of_class).
    lev_a1, lev_a2, lev_b, lev_L1, lev_L2, lev_L3, mulK_add
  Lean 4 core plus lang/PushK; proofs by hand (lib_ring), no axioms.
-/
import lang.PushK
import lib.RingTac

namespace PushDist

open DetChain LibRing
open LibInt (intR)
open Found.Mot60 (mk)
open PolQuotZ (QT qRing qred)
open LocDich (intZT)
open NumField (ZP addZ mulZ)
open AlgClos (Tower pushTo EltK EqK addK mulK)
open AvoidPick (add_comm' add_assoc')

theorem lev_a1 (x y z : Nat) : y + (x + z) = y + z + x :=
  (congrArg (y + ·) (add_comm' x z)).trans (add_assoc' y z x).symm

theorem lev_a2 (x y z : Nat) : z + (x + y) = y + z + x :=
  (add_comm' z (x + y)).trans ((add_assoc' x y z).trans (add_comm' x (y + z)))

theorem lev_b (x z : Nat) : x + (x + z) = z + (x + x) :=
  (add_assoc' x x z).symm.trans (add_comm' (x + x) z)

theorem lev_L1 (x y z : Nat) : y + z + (x + x) = x + (y + z) + x :=
  (add_assoc' (y + z) x x).symm.trans (congrArg (· + x) (add_comm' (y + z) x))

theorem lev_L2 (x y z : Nat) : x + y + (x + z) = x + (y + z) + x :=
  (add_assoc' x y (x + z)).trans ((congrArg (x + ·) (lev_a1 x y z)).trans (add_assoc' x (y + z) x).symm)

theorem lev_L3 (x y z : Nat) : x + z + (x + y) = x + (y + z) + x :=
  (add_comm' (x + z) (x + y)).trans (lev_L2 x y z)

/-- **the product distributes over the sum up to EqK.** -/
theorem mulK_add (l : Nat) (hl : 0 < l) (T : Tower l) (hmon : ∀ m, Exists fun g : ZP => T.h m = g ++ [intR.one])
    (k : Nat) (x y z : EltK T k) :
    EqK T k (mulK T k x (addK T k y z)) (addK T k (mulK T k x y) (mulK T k x z)) := by
  obtain ⟨g, hg⟩ := hmon (x.lev + (y.lev + z.lev) + x.lev)
  have hpos := SeqComp.pow_pos' l hl k
  have ha1 : pushTo T k x.lev (y.lev + (x.lev + z.lev)) x.a = pushTo T k x.lev (y.lev + z.lev + x.lev) x.a :=
    congrArg (fun t => pushTo T k x.lev t x.a) (lev_a1 x.lev y.lev z.lev)
  have ha2 : pushTo T k x.lev (z.lev + (x.lev + y.lev)) x.a = pushTo T k x.lev (y.lev + z.lev + x.lev) x.a :=
    congrArg (fun t => pushTo T k x.lev t x.a) (lev_a2 x.lev y.lev z.lev)
  have hb : pushTo T k y.lev (x.lev + (x.lev + z.lev)) y.a = pushTo T k y.lev (z.lev + (x.lev + x.lev)) y.a :=
    congrArg (fun t => pushTo T k y.lev t y.a) (lev_b x.lev z.lev)
  have hc : pushTo T k z.lev (x.lev + (x.lev + y.lev)) z.a = pushTo T k z.lev (y.lev + (x.lev + x.lev)) z.a :=
    congrArg (fun t => pushTo T k z.lev t z.a) (lev_b x.lev y.lev)
  -- the left side, carried x.lev levels up
  have L1 := PushRing.push_mul l hl T hmon k (x.lev + (y.lev + z.lev))
    (pushTo T k x.lev (y.lev + z.lev) x.a)
    (pushTo T k (y.lev + z.lev) x.lev (addZ (pushTo T k y.lev z.lev y.a) (pushTo T k z.lev y.lev z.a))) x.lev
  rw [PushTrans.push_at T k x.lev (y.lev + z.lev) (x.lev + (y.lev + z.lev)) rfl x.a x.lev,
    PushTrans.push_at T k (y.lev + z.lev) x.lev (x.lev + (y.lev + z.lev)) (add_comm' (y.lev + z.lev) x.lev)
      (addZ (pushTo T k y.lev z.lev y.a) (pushTo T k z.lev y.lev z.a)) x.lev, hg] at L1
  have L2 := PushRing.push_add l hl T hmon k (y.lev + z.lev)
    (pushTo T k y.lev z.lev y.a) (pushTo T k z.lev y.lev z.a) (x.lev + x.lev)
  rw [PushTrans.push_at T k y.lev z.lev (y.lev + z.lev) rfl y.a (x.lev + x.lev),
    PushTrans.push_at T k z.lev y.lev (y.lev + z.lev) (add_comm' z.lev y.lev) z.a (x.lev + x.lev),
    lev_L1 x.lev y.lev z.lev, hg] at L2
  -- the right side
  have R1 := PushRing.push_mul l hl T hmon k (x.lev + y.lev)
    (pushTo T k x.lev y.lev x.a) (pushTo T k y.lev x.lev y.a) (x.lev + z.lev)
  rw [PushTrans.push_at T k x.lev y.lev (x.lev + y.lev) rfl x.a (x.lev + z.lev),
    PushTrans.push_at T k y.lev x.lev (x.lev + y.lev) (add_comm' y.lev x.lev) y.a (x.lev + z.lev),
    lev_L2 x.lev y.lev z.lev, hg, ha1, hb] at R1
  have R2 := PushRing.push_mul l hl T hmon k (x.lev + z.lev)
    (pushTo T k x.lev z.lev x.a) (pushTo T k z.lev x.lev z.a) (x.lev + y.lev)
  rw [PushTrans.push_at T k x.lev z.lev (x.lev + z.lev) rfl x.a (x.lev + y.lev),
    PushTrans.push_at T k z.lev x.lev (x.lev + z.lev) (add_comm' z.lev x.lev) z.a (x.lev + y.lev),
    lev_L3 x.lev y.lev z.lev, hg, ha2, hc] at R2
  refine Exists.intro x.lev (Exists.intro 0 ⟨(lev_L2 x.lev y.lev z.lev).symm, ?_⟩)
  show GalRepW.EqW (T.h (x.lev + (y.lev + z.lev) + x.lev)) (Int.ofNat (l ^ k))
    (pushTo T k (x.lev + (y.lev + z.lev)) x.lev
      (mulZ (pushTo T k x.lev (y.lev + z.lev) x.a)
        (pushTo T k (y.lev + z.lev) x.lev (addZ (pushTo T k y.lev z.lev y.a) (pushTo T k z.lev y.lev z.a)))))
    (addZ (pushTo T k (x.lev + y.lev) (x.lev + z.lev)
        (mulZ (pushTo T k x.lev y.lev x.a) (pushTo T k y.lev x.lev y.a)))
      (pushTo T k (x.lev + z.lev) (x.lev + y.lev)
        (mulZ (pushTo T k x.lev z.lev x.a) (pushTo T k z.lev x.lev z.a))))
  rw [hg]
  have S3 : GalRepW.EqW (g ++ [intR.one]) (Int.ofNat (l ^ k))
      (mulZ (pushTo T k x.lev (y.lev + z.lev + x.lev) x.a)
        (addZ (pushTo T k y.lev (z.lev + (x.lev + x.lev)) y.a) (pushTo T k z.lev (y.lev + (x.lev + x.lev)) z.a)))
      (addZ (mulZ (pushTo T k x.lev (y.lev + z.lev + x.lev) x.a) (pushTo T k y.lev (z.lev + (x.lev + x.lev)) y.a))
        (mulZ (pushTo T k x.lev (y.lev + z.lev + x.lev) x.a) (pushTo T k z.lev (y.lev + (x.lev + x.lev)) z.a))) := by
    apply PushRing.eqw_of_class
    rw [PushRing.qred_mulZ, PushRing.qred_addZ, PushRing.qred_addZ, PushRing.qred_mulZ, PushRing.qred_mulZ]
    lib_ring
  exact PushTrans.eqw_trans_l g _ _ _ (l ^ k) hpos L1
    (PushTrans.eqw_trans_l g _ _ _ (l ^ k) hpos
      (PushK.eqw_mul_l g _ _ _ _ (l ^ k) hpos (PushEq.eqw_refl_l g _ _) L2)
      (PushTrans.eqw_trans_l g _ _ _ (l ^ k) hpos S3
        (PushEq.eqw_symm_l g _ _ (l ^ k) hpos (PushK.eqw_add_l g _ _ _ _ (l ^ k) hpos R1 R2))))

end PushDist

#print axioms PushDist.lev_a1
#print axioms PushDist.lev_a2
#print axioms PushDist.lev_b
#print axioms PushDist.lev_L1
#print axioms PushDist.lev_L2
#print axioms PushDist.lev_L3
#print axioms PushDist.mulK_add
