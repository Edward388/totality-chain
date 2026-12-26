/-
  ym/PairCube — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 26): the change of variables of the opposite move of a
  pair (y,z), and cells replaced by the mean over all translates of one cell.
  Put y = ω z.  The opposite move of ym/GroupMv sends (y,z) to (y z⁻¹ y, z y⁻¹ z); with z = ω u this is (ω³ u, u).
    chg        Σ_y Σ_z H(y,z) = Σ_ω Σ_u H(ω ω u, ω u) for an invariant weighted sum
    pair_cube  **Σ_{y,z} β(y z⁻¹) d(m) d(m') = Σ_ω β(ω) a(ω³)**, a(ω) = Σ_u d(ω u) d(u): the only change of volume is that of ω → ω³
    pair_same  Σ_{y,z} β(y z⁻¹) d(y) d(z) = Σ_ω β(ω) a(ω)
    avg        **(|χ| Σ d)² ≤ Σ_{y,z} β(y z⁻¹) d(y) d(z)** with β the autocorrelation of any function χ, |χ| its sum: this takes the place of
               the count of cells, N = 1/|χ|
    au_le      β ≤ |χ| for 0 ≤ χ ≤ 1
  So the number J' of ym/CellPair, for pairs weighted by β(y z⁻¹), compares Σ β(ω) a(ω³) with Σ β(ω) a(ω) on one copy of the group.
  That comparison is not proved here.
  Finite sums over an ordered commutative ring with Rt.  Lean 4 core only, no axioms.
-/
import ym.OneEnd

namespace PairCube

open YMChain QBinom UVRec GaussSum CellLoss PathShift GroupMv

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

/-- the remaining laws of a group -/
structure As {A : Type} (G : Gp A) : Prop where
  as : ∀ x y z, G.mu (G.mu x y) z = G.mu x (G.mu y z)
  il : ∀ x, G.mu (G.iv x) x = G.on
  ir : ∀ x, G.mu x (G.iv x) = G.on
  lo : ∀ x, G.mu G.on x = x

section
variable {A : Type} (G : Gp A) (S : As G)
include S

theorem rat (x z : A) : G.mu (G.mu x z) (G.iv z) = x := by rw [S.as, S.ir, G.mu1]

theorem lcan (x a b : A) (h : G.mu x a = G.mu x b) : a = b := by
  have e : ∀ c, G.mu (G.iv x) (G.mu x c) = c := fun c => by rw [← S.as, S.il, S.lo]
  rw [← e a, ← e b, h]

theorem ivl (y z : A) : G.iv (G.mu (G.iv y) z) = G.mu (G.iv z) y := by
  refine lcan G S z _ _ ?_
  rw [G.rev, G.can]

/-- the first end -/
theorem end1 (g z : A) : G.mu (G.mu g z) (G.iv (G.mu (G.iv (G.mu g z)) z)) = G.mu g (G.mu g z) := by
  rw [ivl G S, S.as, G.can]

/-- the second end -/
theorem end2 (g u : A) : G.mu (G.mu g u) (G.mu (G.iv (G.mu g (G.mu g u))) (G.mu g u)) = u := by
  refine lcan G S g _ _ ?_
  rw [← S.as, G.can]

variable (w : A → R) (l : List A)
  (hi : ∀ g (f : A → R), sm K (fun z => K.mul (w z) (f (G.mu z g))) l = sm K (fun z => K.mul (w z) (f z)) l)
  (hl : ∀ g (f : A → R), sm K (fun z => K.mul (w z) (f (G.mu g z))) l = sm K (fun z => K.mul (w z) (f z)) l)

omit S in
theorem swp (H : A → A → R) : sm K (fun y => K.mul (w y) (sm K (fun z => K.mul (w z) (H y z)) l)) l = sm K (fun z => K.mul (w z) (sm K (fun y => K.mul (w y) (H y z)) l)) l := by
  have a : ∀ y, K.mul (w y) (sm K (fun z => K.mul (w z) (H y z)) l) = sm K (fun z => K.mul (w y) (K.mul (w z) (H y z))) l := fun y => (sm_sc K _ _ l).symm
  have b : ∀ z, K.mul (w z) (sm K (fun y => K.mul (w y) (H y z)) l) = sm K (fun y => K.mul (w y) (K.mul (w z) (H y z))) l := fun z => by
    rw [← sm_sc]
    exact sm_cg K _ _ (fun y => by lib_ring) l
  rw [sm_cg K _ _ a l, sm_cg K _ _ b l]
  exact LoopMean.sw K _ l l

omit S in
include hi in
theorem chg1 (H : A → A → R) : sm K (fun y => K.mul (w y) (sm K (fun z => K.mul (w z) (H y z)) l)) l = sm K (fun g => K.mul (w g) (sm K (fun z => K.mul (w z) (H (G.mu g z) z)) l)) l := by
  rw [swp K w l H, sm_cg K _ _ (fun z => by rw [← hi z (fun y => H y z)]) l]
  exact (swp K w l (fun g z => H (G.mu g z) z)).symm

omit S in
include hi hl in
/-- **the change of variables** -/
theorem chg (H : A → A → R) : sm K (fun y => K.mul (w y) (sm K (fun z => K.mul (w z) (H y z)) l)) l =
    sm K (fun g => K.mul (w g) (sm K (fun u => K.mul (w u) (H (G.mu g (G.mu g u)) (G.mu g u))) l)) l := by
  rw [chg1 K G w l hi H]
  exact sm_cg K _ _ (fun g => by rw [hl g (fun z => H (G.mu g z) z)]) l

omit S in
/-- the autocorrelation -/
def au (d : A → R) (g : A) : R := sm K (fun u => K.mul (w u) (K.mul (d (G.mu g u)) (d u))) l

omit S in
theorem out (c : R) (f : A → R) : sm K (fun u => K.mul (w u) (K.mul c (f u))) l = K.mul c (sm K (fun u => K.mul (w u) (f u)) l) := by
  rw [← sm_sc]
  exact sm_cg K _ _ (fun u => by lib_ring) l

include hi hl in
/-- **the ends of the opposite move** -/
theorem pair_cube (β d : A → R) :
    sm K (fun y => K.mul (w y) (sm K (fun z => K.mul (w z) (K.mul (β (G.mu y (G.iv z))) (K.mul (d (G.mu y (G.iv (G.mu (G.iv y) z)))) (d (G.mu z (G.mu (G.iv y) z)))))) l)) l =
      sm K (fun g => K.mul (w g) (K.mul (β g) (au K G w l d (G.mu g (G.mu g g))))) l := by
  rw [chg K G w l hi hl]
  refine sm_cg K _ _ (fun g => ?_) l
  refine congrArg (K.mul (w g)) ?_
  unfold au
  rw [← out K w l]
  refine sm_cg K _ _ (fun u => ?_) l
  rw [rat G S g (G.mu g u), end1 G S g (G.mu g u), end2 G S g u, S.as g (G.mu g g) u, S.as g g u]

include hi in
theorem pair_same (β d : A → R) :
    sm K (fun y => K.mul (w y) (sm K (fun z => K.mul (w z) (K.mul (β (G.mu y (G.iv z))) (K.mul (d y) (d z)))) l)) l = sm K (fun g => K.mul (w g) (K.mul (β g) (au K G w l d g))) l := by
  rw [chg1 K G w l hi]
  refine sm_cg K _ _ (fun g => ?_) l
  refine congrArg (K.mul (w g)) ?_
  unfold au
  rw [← out K w l]
  exact sm_cg K _ _ (fun u => by rw [rat G S g u]) l

include hl in
/-- the overlap of two translates depends on the ratio only -/
theorem ov (χ : A → R) (y z : A) : sm K (fun x => K.mul (w x) (K.mul (χ (G.mu y x)) (χ (G.mu z x)))) l = au K G w l χ (G.mu y (G.iv z)) := by
  rw [← hl (G.iv z) (fun x => K.mul (χ (G.mu y x)) (χ (G.mu z x)))]
  unfold au
  exact sm_cg K _ _ (fun x => by rw [G.can, S.as]) l

include hi hl in
/-- **the mean over the translates of one cell** -/
theorem avg (rt : Rt K O) (h1 : O.le K.zero K.one) (w0 : ∀ z, O.le K.zero (w z)) (W : O.le (sm K w l) K.one) (χ d : A → R) (χ0 : ∀ x, O.le K.zero (χ x)) (d0 : ∀ x, O.le K.zero (d x)) :
    O.le (K.mul (K.mul (sm K (fun x => K.mul (w x) (χ x)) l) (sm K (fun y => K.mul (w y) (d y)) l)) (K.mul (sm K (fun x => K.mul (w x) (χ x)) l) (sm K (fun y => K.mul (w y) (d y)) l)))
      (sm K (fun g => K.mul (w g) (K.mul (au K G w l χ g) (au K G w l d g))) l) := by
  have s0 : ∀ x, O.le K.zero (sm K (fun y => K.mul (w y) (K.mul (d y) (χ (G.mu y x)))) l) := fun x => sm_nn K O _ l (fun y _ => O.mul_nonneg _ _ (w0 y) (O.mul_nonneg _ _ (d0 y) (χ0 _)))
  have CS := cs_ab K O rt K.one h1 (fun x => K.mul (w x) (sm K (fun y => K.mul (w y) (K.mul (d y) (χ (G.mu y x)))) l)) w
    (fun x => K.mul (w x) (K.mul (sm K (fun y => K.mul (w y) (K.mul (d y) (χ (G.mu y x)))) l) (sm K (fun y => K.mul (w y) (K.mul (d y) (χ (G.mu y x)))) l)))
    (fun x => O.mul_nonneg _ _ (w0 x) (s0 x)) w0 (fun x => O.mul_nonneg _ _ (w0 x) (TwistGap.sq0 K O _))
    (fun x => of_cert K O _ _ _ (O.le_refl K.zero) (by lib_ring)) l
  rw [K.one_mul] at CS
  -- the first sum
  have e1 : sm K (fun x => K.mul (w x) (sm K (fun y => K.mul (w y) (K.mul (d y) (χ (G.mu y x)))) l)) l = K.mul (sm K (fun x => K.mul (w x) (χ x)) l) (sm K (fun y => K.mul (w y) (d y)) l) := by
    rw [swp K w l (fun x y => K.mul (d y) (χ (G.mu y x)))]
    have a : ∀ y, K.mul (w y) (sm K (fun x => K.mul (w x) (K.mul (d y) (χ (G.mu y x)))) l) = K.mul (sm K (fun x => K.mul (w x) (χ x)) l) (K.mul (w y) (d y)) := fun y => by
      rw [out K w l (d y) (fun x => χ (G.mu y x)), hl y χ]
      lib_ring
    rw [sm_cg K _ _ a l, sm_sc]
  -- the second sum
  have e2 : sm K (fun x => K.mul (w x) (K.mul (sm K (fun y => K.mul (w y) (K.mul (d y) (χ (G.mu y x)))) l) (sm K (fun y => K.mul (w y) (K.mul (d y) (χ (G.mu y x)))) l))) l =
      sm K (fun g => K.mul (w g) (K.mul (au K G w l χ g) (au K G w l d g))) l := by
    rw [← pair_same K G S w l hi (au K G w l χ) d]
    have a : ∀ x, K.mul (w x) (K.mul (sm K (fun y => K.mul (w y) (K.mul (d y) (χ (G.mu y x)))) l) (sm K (fun y => K.mul (w y) (K.mul (d y) (χ (G.mu y x)))) l)) =
        K.mul (w x) (sm K (fun y => K.mul (w y) (sm K (fun z => K.mul (w z) (K.mul (K.mul (d y) (χ (G.mu y x))) (K.mul (d z) (χ (G.mu z x))))) l)) l) := fun x => by
      refine congrArg (K.mul (w x)) ?_
      rw [← sm_sc]
      refine sm_cg K _ _ (fun y => ?_) l
      rw [out K w l (K.mul (d y) (χ (G.mu y x))) (fun z => K.mul (d z) (χ (G.mu z x)))]
      lib_ring
    rw [sm_cg K _ _ a l, swp K w l (fun x y => sm K (fun z => K.mul (w z) (K.mul (K.mul (d y) (χ (G.mu y x))) (K.mul (d z) (χ (G.mu z x))))) l)]
    refine sm_cg K _ _ (fun y => congrArg (K.mul (w y)) ?_) l
    rw [swp K w l (fun x z => K.mul (K.mul (d y) (χ (G.mu y x))) (K.mul (d z) (χ (G.mu z x))))]
    refine sm_cg K _ _ (fun z => congrArg (K.mul (w z)) ?_) l
    rw [← ov K G S w l hl χ y z, K.mul_comm (sm K _ l), ← out K w l]
    exact sm_cg K _ _ (fun x => by lib_ring) l
  rw [e1, e2] at CS
  have n0 : O.le K.zero (sm K (fun g => K.mul (w g) (K.mul (au K G w l χ g) (au K G w l d g))) l) := sm_nn K O _ l (fun g _ => O.mul_nonneg _ _ (w0 g)
    (O.mul_nonneg _ _ (sm_nn K O _ l (fun u _ => O.mul_nonneg _ _ (w0 u) (O.mul_nonneg _ _ (χ0 _) (χ0 _)))) (sm_nn K O _ l (fun u _ => O.mul_nonneg _ _ (w0 u) (O.mul_nonneg _ _ (d0 _) (d0 _))))))
  refine O.le_trans _ _ _ CS ?_
  exact of_cert K O _ _ _ (O.mul_nonneg _ _ n0 (to_sub K O _ _ W)) (by lib_ring)

omit S in
theorem au_le (w0 : ∀ z, O.le K.zero (w z)) (χ : A → R) (χ0 : ∀ x, O.le K.zero (χ x)) (χ1 : ∀ x, O.le (χ x) K.one) (g : A) : O.le (au K G w l χ g) (sm K (fun x => K.mul (w x) (χ x)) l) :=
  sm_mo K O _ _ l (fun u _ => of_cert K O _ _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ (w0 u) (χ0 u)) (to_sub K O _ _ (χ1 (G.mu g u)))) (by lib_ring))

end

end PairCube

#print axioms PairCube.rat
#print axioms PairCube.lcan
#print axioms PairCube.ivl
#print axioms PairCube.end1
#print axioms PairCube.end2
#print axioms PairCube.swp
#print axioms PairCube.chg1
#print axioms PairCube.chg
#print axioms PairCube.out
#print axioms PairCube.pair_cube
#print axioms PairCube.pair_same
#print axioms PairCube.ov
#print axioms PairCube.avg
#print axioms PairCube.au_le
