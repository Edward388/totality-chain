/-
  ym/TwOrb — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47m-9b2, route d, part 34): the balance of ym/TwAng for modes which are
  shifted by the phases of the holonomy.
  The mode is k + y with y the shift, s = |k|², s' = |y|², E = |e|², nt = α (|x|² E − (x·e)²) − β (x·e)² the gain minus the cost of ym/TwAng.
  Orb2 is the sum over the 24 images of k: the twelve of ym/TwAng and their negatives.
    cs       (x·e)² ≤ |x|² E
    pair     the terms of first order in y cancel between k and −k
    wt       a weight w with |w − w_0| ≤ η w_0: w nt ≥ w_0 (nt − η (α + β) |x|² E)
    orb      **Orb2 (w nt)(k + y) ≥ 4 w_0 (2 (2 α − β) s E − 6 (β s' E + η (α + β)(s + s') E))**, for weights near w_0 on the sphere |k|² = s
  So over an orbit the gain outweighs the cost up to errors of the relative size |y|²/|k|² and η.  For the weight 1/|x|⁵ one expects η of the size
  |y|/|k|; then the errors, summed over the shells, stay bounded while the main term gives the logarithm.  Neither that value of η nor the sum over the
  shells is proved here.  Over every ordered commutative ring.  Lean 4 core only, no axioms.
-/
import ym.TwNet

namespace TwOrb

open YMChain QBinom UVRec GaussLoss
open TwAng (ip sq3 sg Orb nt avg)

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem sq_a (x y z : R) : sq3 K x (K.neg y) z = sq3 K x y z := by
  unfold sq3
  lib_ring
theorem sq_b (x y z : R) : sq3 K x y (K.neg z) = sq3 K x y z := by
  unfold sq3
  lib_ring
theorem sq_c (x y z : R) : sq3 K y z x = sq3 K x y z := by
  unfold sq3
  lib_ring

/-! ## sums over the twelve images -/

theorem sg_mono (F G : R → R → R → R) (s : R) (h : ∀ a b c, sq3 K a b c = s → O.le (F a b c) (G a b c)) (x y z : R) (hs : sq3 K x y z = s) :
    O.le (sg K F x y z) (sg K G x y z) :=
  O.add_le_add _ _ _ _ (O.add_le_add _ _ _ _ (h _ _ _ hs) (h _ _ _ ((sq_a K x y z).trans hs)))
    (O.add_le_add _ _ _ _ (h _ _ _ ((sq_b K x y z).trans hs)) (h _ _ _ ((sq_b K x (K.neg y) z).trans ((sq_a K x y z).trans hs))))

theorem mono (F G : R → R → R → R) (s : R) (h : ∀ a b c, sq3 K a b c = s → O.le (F a b c) (G a b c)) (x y z : R) (hs : sq3 K x y z = s) :
    O.le (Orb K F x y z) (Orb K G x y z) :=
  O.add_le_add _ _ _ _ (sg_mono K O F G s h x y z hs) (O.add_le_add _ _ _ _ (sg_mono K O F G s h y z x ((sq_c K x y z).trans hs))
    (sg_mono K O F G s h z x y ((sq_c K y z x).trans ((sq_c K x y z).trans hs))))

theorem sg_cg (F G : R → R → R → R) (h : ∀ a b c, F a b c = G a b c) (x y z : R) : sg K F x y z = sg K G x y z := by
  unfold sg
  rw [h, h, h, h]

theorem cg (F G : R → R → R → R) (h : ∀ a b c, F a b c = G a b c) (x y z : R) : Orb K F x y z = Orb K G x y z := by
  unfold Orb
  rw [sg_cg K F G h, sg_cg K F G h, sg_cg K F G h]

/-- a combination of |x|², (x·e)² and a constant -/
theorem lin (e1 e2 e3 a b c x y z : R) : Orb K (fun x y z => K.add (K.add (K.mul a (sq3 K x y z)) (K.mul b (ip K e1 e2 e3 x y z))) c) x y z =
    K.add (K.add (K.mul (K.mul (fo K) (K.add K.one (tw K))) (K.mul a (sq3 K x y z))) (K.mul b (K.mul (fo K) (K.mul (sq3 K x y z) (sq3 K e1 e2 e3)))))
      (K.mul (K.mul (fo K) (K.add K.one (tw K))) c) := by
  rw [← avg K e1 e2 e3 x y z]
  have h : ∀ x y z, sg K (fun x y z => K.add (K.add (K.mul a (sq3 K x y z)) (K.mul b (ip K e1 e2 e3 x y z))) c) x y z =
      K.add (K.add (K.mul (fo K) (K.mul a (sq3 K x y z))) (K.mul b (sg K (ip K e1 e2 e3) x y z))) (K.mul (fo K) c) := fun x y z => by
    unfold sg
    show K.add (K.add (K.add (K.add (K.mul a (sq3 K x y z)) (K.mul b (ip K e1 e2 e3 x y z))) c) (K.add (K.add (K.mul a (sq3 K x (K.neg y) z)) (K.mul b (ip K e1 e2 e3 x (K.neg y) z))) c))
      (K.add (K.add (K.add (K.mul a (sq3 K x y (K.neg z))) (K.mul b (ip K e1 e2 e3 x y (K.neg z)))) c) (K.add (K.add (K.mul a (sq3 K x (K.neg y) (K.neg z))) (K.mul b (ip K e1 e2 e3 x (K.neg y) (K.neg z)))) c)) = _
    rw [sq_b K x (K.neg y) z, sq_a, sq_b]
    generalize sq3 K x y z = m
    generalize ip K e1 e2 e3 x y z = p1
    generalize ip K e1 e2 e3 x (K.neg y) z = p2
    generalize ip K e1 e2 e3 x y (K.neg z) = p3
    generalize ip K e1 e2 e3 x (K.neg y) (K.neg z) = p4
    unfold fo tw
    lib_ring
  unfold Orb
  rw [h, h, h, sq_c K y z x, sq_c K x y z]
  generalize sq3 K x y z = m
  generalize sg K (ip K e1 e2 e3) x y z = q1
  generalize sg K (ip K e1 e2 e3) y z x = q2
  generalize sg K (ip K e1 e2 e3) z x y = q3
  generalize fo K = f
  unfold tw
  lib_ring

/-! ## a shifted pair -/

variable (e1 e2 e3 : R)

theorem cs (x y z : R) : O.le K.zero (K.add (K.mul (sq3 K x y z) (sq3 K e1 e2 e3)) (K.neg (ip K e1 e2 e3 x y z))) := by
  have p := nn_add K O _ _ (TwistGap.sq0 K O (K.add (K.mul x e2) (K.neg (K.mul y e1)))) (nn_add K O _ _ (TwistGap.sq0 K O (K.add (K.mul y e3) (K.neg (K.mul z e2))))
    (TwistGap.sq0 K O (K.add (K.mul z e1) (K.neg (K.mul x e3)))))
  refine O.le_trans _ _ _ p (R2aAbs.leq K O _ _ ?_)
  unfold sq3 ip
  lib_ring

theorem pr_sq (x y z y1 y2 y3 : R) : K.add (sq3 K (K.add x y1) (K.add y y2) (K.add z y3)) (sq3 K (K.add (K.neg x) y1) (K.add (K.neg y) y2) (K.add (K.neg z) y3)) =
    K.mul (tw K) (K.add (sq3 K x y z) (sq3 K y1 y2 y3)) := by
  unfold sq3 tw
  lib_ring

/-- **the terms of first order cancel** -/
theorem pair (x y z y1 y2 y3 : R) : K.add (ip K e1 e2 e3 (K.add x y1) (K.add y y2) (K.add z y3)) (ip K e1 e2 e3 (K.add (K.neg x) y1) (K.add (K.neg y) y2) (K.add (K.neg z) y3)) =
    K.mul (tw K) (K.add (ip K e1 e2 e3 x y z) (ip K e1 e2 e3 y1 y2 y3)) := by
  have a : ∀ x y z : R, K.add (K.mul (K.add x y1) e1) (K.add (K.mul (K.add y y2) e2) (K.mul (K.add z y3) e3)) =
      K.add (K.add (K.mul x e1) (K.add (K.mul y e2) (K.mul z e3))) (K.add (K.mul y1 e1) (K.add (K.mul y2 e2) (K.mul y3 e3))) := fun x y z => by lib_ring
  have n : K.add (K.mul (K.neg x) e1) (K.add (K.mul (K.neg y) e2) (K.mul (K.neg z) e3)) = K.neg (K.add (K.mul x e1) (K.add (K.mul y e2) (K.mul z e3))) := by lib_ring
  unfold ip
  rw [a, a, n]
  generalize K.add (K.mul x e1) (K.add (K.mul y e2) (K.mul z e3)) = u
  generalize K.add (K.mul y1 e1) (K.add (K.mul y2 e2) (K.mul y3 e3)) = v
  unfold tw
  lib_ring

variable (α β η w0 : R)

/-- **a weight which varies** -/
theorem wt (a0 : O.le K.zero α) (b0 : O.le K.zero β) (t0 : O.le K.zero (K.mul η w0)) (w x y z : R)
    (lo : O.le (K.add w0 (K.neg (K.mul η w0))) w) (hi : O.le w (K.add w0 (K.mul η w0))) :
    O.le (K.mul w0 (K.add (nt K e1 e2 e3 α β x y z) (K.neg (K.mul (K.mul η (K.add α β)) (K.mul (sq3 K x y z) (sq3 K e1 e2 e3)))))) (K.mul w (nt K e1 e2 e3 α β x y z)) := by
  have A := cs K O e1 e2 e3 x y z
  have B : O.le K.zero (ip K e1 e2 e3 x y z) := TwistGap.sq0 K O _
  have p1 := O.mul_nonneg _ _ (O.mul_nonneg _ _ a0 A) (to_sub K O _ _ lo)
  have p2 := O.mul_nonneg _ _ (O.mul_nonneg _ _ b0 B) (to_sub K O _ _ hi)
  have p3 := O.mul_nonneg _ _ t0 (nn_add K O _ _ (O.mul_nonneg _ _ b0 A) (O.mul_nonneg _ _ a0 B))
  refine of_cert K O _ _ _ (nn_add K O _ _ (nn_add K O _ _ p1 p2) p3) ?_
  unfold nt
  generalize K.mul (sq3 K x y z) (sq3 K e1 e2 e3) = M
  generalize ip K e1 e2 e3 x y z = q
  lib_ring

/-- the sum over the 24 images -/
def Orb2 (F : R → R → R → R) (x y z : R) : R := Orb K (fun x y z => K.add (F x y z) (F (K.neg x) (K.neg y) (K.neg z))) x y z

/-- **the balance over an orbit of shifted modes** -/
theorem orb (a0 : O.le K.zero α) (b0 : O.le K.zero β) (h1 : O.le K.zero K.one) (w00 : O.le K.zero w0) (t0 : O.le K.zero (K.mul η w0)) (W : R → R → R → R) (y1 y2 y3 x y z : R)
    (lo : ∀ a b c, sq3 K a b c = sq3 K x y z → O.le (K.add w0 (K.neg (K.mul η w0))) (W a b c))
    (hi : ∀ a b c, sq3 K a b c = sq3 K x y z → O.le (W a b c) (K.add w0 (K.mul η w0))) :
    O.le (K.mul (K.mul (fo K) w0) (K.add (K.mul (tw K) (K.mul (K.add (K.add α α) (K.neg β)) (K.mul (sq3 K x y z) (sq3 K e1 e2 e3))))
        (K.neg (K.mul (K.mul (tw K) (K.add K.one (tw K))) (K.add (K.mul β (K.mul (sq3 K y1 y2 y3) (sq3 K e1 e2 e3)))
          (K.mul (K.mul η (K.add α β)) (K.mul (K.add (sq3 K x y z) (sq3 K y1 y2 y3)) (sq3 K e1 e2 e3))))))))
      (Orb2 K (fun a b c => K.mul (W a b c) (nt K e1 e2 e3 α β (K.add a y1) (K.add b y2) (K.add c y3))) x y z) := by
  have sn : ∀ a b c, sq3 K (K.neg a) (K.neg b) (K.neg c) = sq3 K a b c := fun a b c => by
    unfold sq3
    lib_ring
  have m := mono K O
    (fun a b c => K.add (K.add (K.mul (K.mul (tw K) (K.mul w0 (K.mul (K.add α (K.neg (K.mul η (K.add α β)))) (sq3 K e1 e2 e3)))) (sq3 K a b c))
        (K.mul (K.neg (K.mul (tw K) (K.mul w0 (K.add α β)))) (ip K e1 e2 e3 a b c)))
      (K.mul (K.mul (tw K) w0) (K.add (K.mul (K.mul (K.add α (K.neg (K.mul η (K.add α β)))) (sq3 K e1 e2 e3)) (sq3 K y1 y2 y3)) (K.neg (K.mul (K.add α β) (ip K e1 e2 e3 y1 y2 y3))))))
    (fun a b c => K.add (K.mul (W a b c) (nt K e1 e2 e3 α β (K.add a y1) (K.add b y2) (K.add c y3)))
      (K.mul (W (K.neg a) (K.neg b) (K.neg c)) (nt K e1 e2 e3 α β (K.add (K.neg a) y1) (K.add (K.neg b) y2) (K.add (K.neg c) y3))))
    (sq3 K x y z) (fun a b c hs => by
      have q1 := wt K O e1 e2 e3 α β η w0 a0 b0 t0 (W a b c) (K.add a y1) (K.add b y2) (K.add c y3) (lo a b c hs) (hi a b c hs)
      have hs' := (sn a b c).trans hs
      have q2 := wt K O e1 e2 e3 α β η w0 a0 b0 t0 (W (K.neg a) (K.neg b) (K.neg c)) (K.add (K.neg a) y1) (K.add (K.neg b) y2) (K.add (K.neg c) y3) (lo _ _ _ hs') (hi _ _ _ hs')
      refine O.le_trans _ _ _ (R2aAbs.leq K O _ _ ?_) (O.add_le_add _ _ _ _ q1 q2)
      have u := pr_sq K a b c y1 y2 y3
      have v := pair K e1 e2 e3 a b c y1 y2 y3
      revert u v
      unfold nt
      generalize sq3 K (K.add a y1) (K.add b y2) (K.add c y3) = m1
      generalize sq3 K (K.add (K.neg a) y1) (K.add (K.neg b) y2) (K.add (K.neg c) y3) = m2
      generalize ip K e1 e2 e3 (K.add a y1) (K.add b y2) (K.add c y3) = p1
      generalize ip K e1 e2 e3 (K.add (K.neg a) y1) (K.add (K.neg b) y2) (K.add (K.neg c) y3) = p2
      generalize sq3 K a b c = m
      generalize ip K e1 e2 e3 a b c = p
      generalize sq3 K y1 y2 y3 = m'
      generalize ip K e1 e2 e3 y1 y2 y3 = p'
      generalize sq3 K e1 e2 e3 = E
      generalize tw K = t
      intro u v
      have f1 : K.add (K.add (K.mul (K.mul t (K.mul w0 (K.mul (K.add α (K.neg (K.mul η (K.add α β)))) E))) m) (K.mul (K.neg (K.mul t (K.mul w0 (K.add α β)))) p))
            (K.mul (K.mul t w0) (K.add (K.mul (K.mul (K.add α (K.neg (K.mul η (K.add α β)))) E) m') (K.neg (K.mul (K.add α β) p')))) =
          K.mul w0 (K.add (K.mul (K.mul (K.add α (K.neg (K.mul η (K.add α β)))) E) (K.mul t (K.add m m'))) (K.neg (K.mul (K.add α β) (K.mul t (K.add p p'))))) := by lib_ring
      show K.add (K.add (K.mul (K.mul t (K.mul w0 (K.mul (K.add α (K.neg (K.mul η (K.add α β)))) E))) m) (K.mul (K.neg (K.mul t (K.mul w0 (K.add α β)))) p))
            (K.mul (K.mul t w0) (K.add (K.mul (K.mul (K.add α (K.neg (K.mul η (K.add α β)))) E) m') (K.neg (K.mul (K.add α β) p')))) = _
      rw [f1, ← u, ← v]
      lib_ring) x y z rfl
  refine O.le_trans _ _ _ ?_ m
  rw [lin]
  have c0 := cs K O e1 e2 e3 y1 y2 y3
  have t2 := nn_add K O _ _ h1 h1
  have f0 : O.le K.zero (fo K) := nn_add K O _ _ t2 t2
  have t3 := nn_add K O _ _ h1 t2
  refine of_cert K O _ _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ f0 w00) (O.mul_nonneg _ _ t2 t3)) (O.mul_nonneg _ _ (nn_add K O _ _ a0 b0) c0)) ?_
  generalize sq3 K x y z = s
  generalize sq3 K y1 y2 y3 = s'
  generalize sq3 K e1 e2 e3 = E
  generalize ip K e1 e2 e3 y1 y2 y3 = p'
  generalize fo K = f
  unfold tw
  lib_ring

end TwOrb
#print axioms TwOrb.sq_a
#print axioms TwOrb.sq_b
#print axioms TwOrb.sq_c
#print axioms TwOrb.sg_mono
#print axioms TwOrb.mono
#print axioms TwOrb.sg_cg
#print axioms TwOrb.cg
#print axioms TwOrb.lin
#print axioms TwOrb.cs
#print axioms TwOrb.pr_sq
#print axioms TwOrb.pair
#print axioms TwOrb.wt
#print axioms TwOrb.orb
