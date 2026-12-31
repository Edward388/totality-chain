/-
  ym/GaugeMid — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 35c): the loss of ym/CellMean for the kernel with the time
  links summed.
  The power of W is an average over one gauge transformation h of the powers of V from x to τ_h y (ym/GaugeProj).  A path from p to τ_h p is
  moved by right multiplications which end at the displacement p⁻¹ q turned by h; then it ends at τ_h q.  The turned displacement is as long
  as p⁻¹ q, so the one step inequality is asked for the kernel V only, and no cost is added by the gauge transformations.
    ix        the sums over the pairs and the two transformations
    mid       **e Z ≤ Σ_p Σ_q β(p q⁻¹) W^T(p,q)², Z = Σ_ω β(ω) Σ_u d(ω u) d(u), d(x) = W^T(x,x)**
    cell      with ym/OrbitCell: e Z ≤ B Σ_p Σ_q W^T(p,q)², B a bound of the average of β(p (τ_h q)⁻¹) over h
  The one step inequality and the bound of the mean cost are hypotheses, for V.
  Finite sums over an ordered commutative ring.  Lean 4 core only, no axioms.
-/
import ym.CellMean
import ym.GaugeProj

namespace GaugeMid

open YMChain QBinom UVRec GaussSum CellLoss PathShift PathMean TwoLoop CellPair GroupMv PairCube CubeMono PolyInv
open InvLoss hiding Hh
open CellMean (nu as_two Hh)
open GaugeProj (W)
variable {R : Type} (K : DetChain.CRing R) (O : ORing K) {A H : Type} (G : Gp A) (S : As G) (w : A → R) (l : List A) (V : A → A → R) (β : A → R) (ex : R → R) (n : Nat)
  (u : H → R) (m : List H) (τ : H → A → A)

/-- the pairs of points with two transformations -/
def lx (L : List (A × A)) : List ((A × A) × (H × H)) := BoxModes.li (fun p => BoxModes.li (fun q => [(p, q)]) (prs m m)) L
def nx (ν : A × A → R) (i : (A × A) × (H × H)) : R := K.mul (ν i.1) (w2 K u i.2)

theorem ix (ν : A × A → R) (L : List (A × A)) (f g : A × A → H → R) :
    sm K (fun i => K.mul (nx K u ν i) (K.mul (f i.1 i.2.1) (g i.1 i.2.2))) (lx m L) = sm K (fun p => K.mul (ν p) (K.mul (I K u m (f p)) (I K u m (g p)))) L := by
  unfold lx
  rw [sm_li]
  refine sm_cg K _ _ (fun p => ?_) L
  rw [sm_li, ← pr_fg K u m (f p) (g p), ← sm_sc]
  refine sm_cg K _ _ (fun q => ?_) (prs m m)
  show K.add (K.mul (K.mul (ν p) (w2 K u q)) (K.mul (f p q.1) (g p q.2))) K.zero = K.mul (ν p) (K.mul (w2 K u q) (K.mul (f p q.1) (g p q.2)))
  generalize f p q.1 = a
  generalize g p q.2 = b
  generalize w2 K u q = c
  lib_ring

include S in
theorem iv_rv (y z : A) : G.iv (G.mu (G.iv y) z) = G.mu (G.iv z) y := by
  have a := congrArg (G.mu (G.iv z)) (G.rev y z)
  rw [← S.as, S.il, S.lo] at a
  exact a

variable (cj : H → A → A) (tc : ∀ h x g, G.mu (τ h x) (cj h g) = τ h (G.mu x g)) (ci : ∀ h g, G.iv (cj h g) = cj h (G.iv g))

include S tc ci in
/-- **the loss for the kernel with the time links summed, before the bound of the peak** -/
theorem mid (rt : Rt K O) (h1 : O.le K.zero K.one) (w0 : ∀ z, O.le K.zero (w z)) (u0 : ∀ h, O.le K.zero (u h)) (V0 : ∀ x y, O.le K.zero (V x y))
    (e0 : ∀ u, O.le K.zero (ex u)) (tan : ∀ u, O.le (K.add K.one u) (ex u))
    -- the powers of W
    (pr : ∀ x y, pow K w (W K u m V τ) l n x y = I K u m (fun h => pow K w V l n x (τ h y)))
    (sn : ∀ x y, pow K w (W K u m V τ) l n x y = pow K w (W K u m V τ) l n y x)
    (pd : ∀ x y, O.le (K.mul (pow K w (W K u m V τ) l n x y) (pow K w (W K u m V τ) l n x y)) (K.mul (pow K w (W K u m V τ) l n x x) (pow K w (W K u m V τ) l n y y)))
    (b' : ∀ g, O.le K.zero (β g))
    -- the functions for which the invariance is used
    (hR : ∀ n x y, Ri K G w l (fun z => K.mul (V x z) (pow K w V l n z y)))
    (U : ∀ z, Ri K G w l (fun y => K.mul (β (G.mu y (G.iv z))) (K.mul (di K w l (W K u m V τ) n y) (di K w l (W K u m V τ) n z))))
    (c1 : ∀ z, Ri K G w l (fun y => Hh K G w l (W K u m V τ) β n y z)) (c2 : ∀ g, Li K G w l (fun z => Hh K G w l (W K u m V τ) β n (G.mu g z) z))
    -- the moves of the two paths and their costs
    (γ η : (A × A) × (H × H) → Nat → A) (γ0 : ∀ i, γ i 0 = G.on) (η0 : ∀ i, η i 0 = G.on)
    (γT : ∀ i : (A × A) × (H × H), γ i (0 + n + 1) = cj i.2.1 (G.mu (G.iv i.1.1) i.1.2))
    (ηT : ∀ i : (A × A) × (H × H), η i (0 + n + 1) = cj i.2.2 (G.mu (G.iv i.1.2) i.1.1))
    (δ : (A × A) × (H × H) → Nat → A × A → A × A → R) (δ0 : ∀ i t x y, O.le K.zero (δ i t x y))
    (hs2 : ∀ i t x y, O.le (K.mul (g K (V2 K V) ex (δ i) t x y) (g K (V2 K V) ex (δ i) t x y))
      (K.mul (V2 K V (G.mu x.1 (γ i t), G.mu x.2 (η i t)) (G.mu y.1 (γ i (t + 1)), G.mu y.2 (η i (t + 1))))
        (V2 K V (G.mu x.1 (G.iv (γ i t)), G.mu x.2 (G.iv (η i t))) (G.mu y.1 (G.iv (γ i (t + 1))), G.mu y.2 (G.iv (η i (t + 1)))))))
    (D J J' c e : R) (hJ : K.add J J = K.add K.one J') (c0 : O.le K.zero c)
    (he : O.le (K.add e (K.mul (K.mul c c) J)) (K.mul (K.add c c) (K.add K.one (K.neg D))))
    (hc : O.le (I K w l (fun g => K.mul (β g) (au K G w l (di K w l (W K u m V τ) n) (G.mu g (G.mu g g))))) (K.mul J' (I K w l (fun g => K.mul (β g) (au K G w l (di K w l (W K u m V τ) n) g)))))
    (hD : O.le (sm K (fun i => K.mul (nx K u (nu K G w β) i) (kp K (w2 K w) (V2 K V) (prs l l) (δ i) 0 n i.1 (τ i.2.1 i.1.1, τ i.2.2 i.1.2))) (lx m (prs l l)))
      (K.mul D (I K w l (fun g => K.mul (β g) (au K G w l (di K w l (W K u m V τ) n) g))))) :
    O.le (K.mul e (I K w l (fun g => K.mul (β g) (au K G w l (di K w l (W K u m V τ) n) g))))
      (sm K (fun p : A × A => K.mul (nu K G w β p) (K.mul (pow K w (W K u m V τ) l n p.1 p.2) (pow K w (W K u m V τ) l n p.1 p.2))) (prs l l)) := by
  have PV := pow_nn K O w V l w0 V0 n
  have PN : ∀ x y, O.le K.zero (pow K w (W K u m V τ) l n x y) := fun x y => by
    rw [pr]
    exact I_nn K O u m u0 _ (fun h => PV _ _)
  have ν0 : ∀ p, O.le K.zero (nu K G w β p) := fun p => O.mul_nonneg _ _ (O.mul_nonneg _ _ (w0 p.1) (w0 p.2)) (b' _)
  have z : sm K (fun p : A × A => K.mul (nu K G w β p) (K.mul (pow K w (W K u m V τ) l n p.1 p.1) (pow K w (W K u m V τ) l n p.2 p.2))) (prs l l) =
      I K w l (fun g => K.mul (β g) (au K G w l (di K w l (W K u m V τ) n) g)) := by
    rw [as_two K G w l β (fun y z => K.mul (pow K w (W K u m V τ) l n y y) (pow K w (W K u m V τ) l n z z))]
    exact same K G S w l (β) (di K w l (W K u m V τ) n) U
  -- the sums over the transformations
  have two' : ∀ (a b a' b' : A × A → A), sm K (fun i : (A × A) × (H × H) => K.mul (nx K u (nu K G w β) i)
      (pow K (w2 K w) (V2 K V) (prs l l) n (a i.1, b i.1) (τ i.2.1 (a' i.1), τ i.2.2 (b' i.1)))) (lx m (prs l l)) =
      sm K (fun p => K.mul (nu K G w β p) (K.mul (pow K w (W K u m V τ) l n (a p) (a' p)) (pow K w (W K u m V τ) l n (b p) (b' p)))) (prs l l) := fun a b a' b' => by
    refine (sm_cg K _ (fun i : (A × A) × (H × H) => K.mul (nx K u (nu K G w β) i) (K.mul (pow K w V l n (a i.1) (τ i.2.1 (a' i.1))) (pow K w V l n (b i.1) (τ i.2.2 (b' i.1)))))
      (fun i => by rw [pow_two]) _).trans ?_
    refine (ix K u m (nu K G w β) (prs l l) (fun p h => pow K w V l n (a p) (τ h (a' p))) (fun p h => pow K w V l n (b p) (τ h (b' p)))).trans ?_
    exact sm_cg K _ _ (fun p => by rw [pr, pr]) (prs l l)
  have z2 := (two' (fun p => p.1) (fun p => p.2) (fun p => p.1) (fun p => p.2)).trans z
  -- the ends of the opposite move
  have cu : sm K (fun p : A × A => K.mul (nu K G w β p) (K.mul (di K w l (W K u m V τ) n (G.mu p.1 (G.iv (G.mu (G.iv p.1) p.2)))) (di K w l (W K u m V τ) n (G.mu p.2 (G.mu (G.iv p.1) p.2))))) (prs l l) =
      I K w l (fun g => K.mul (β g) (au K G w l (di K w l (W K u m V τ) n) (G.mu g (G.mu g g)))) := by
    refine Eq.trans (as_two K G w l β (fun y z => K.mul (di K w l (W K u m V τ) n (G.mu y (G.iv (G.mu (G.iv y) z)))) (di K w l (W K u m V τ) n (G.mu z (G.mu (G.iv y) z))))) ?_
    refine Eq.trans (cubed K G w l (Hh K G w l (W K u m V τ) β n) c1 c2) ?_
    refine I_cg K w l _ _ (fun g => ?_)
    refine Eq.trans ?_ (I_c K w l (β g) (fun u' => K.mul (di K w l (W K u m V τ) n (G.mu (G.mu g (G.mu g g)) u')) (di K w l (W K u m V τ) n u')))
    refine I_cg K w l _ _ (fun u' => ?_)
    unfold Hh
    rw [rat G S g (G.mu g u'), end1 G S g (G.mu g u'), end2 G S g u', S.as g (G.mu g g) u', S.as g g u']
  have j := EndMove.diag K O (pow K w (W K u m V τ) l n) (nu K G w β) (fun p => G.mu p.1 (G.iv (G.mu (G.iv p.1) p.2))) (fun p => G.mu p.2 (G.mu (G.iv p.1) p.2)) (prs l l) rt ν0 PN pd J J' hJ (by
    refine O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ cu) ?_
    rw [z]
    exact hc)
  rw [z] at j
  have T := two K O (w2 K w) (V2 K V) (prs l l) ex (fun p => O.mul_nonneg _ _ (w0 p.1) (w0 p.2)) (fun p q => O.mul_nonneg _ _ (V0 _ _) (V0 _ _)) e0 tan
    (nx K u (nu K G w β)) (lx m (prs l l)) (fun i => i.1) (fun i => (τ i.2.1 i.1.1, τ i.2.2 i.1.2)) δ
    (fun i t p => (G.mu p.1 (γ i t), G.mu p.2 (η i t))) (fun i t p => (G.mu p.1 (G.iv (γ i t)), G.mu p.2 (G.iv (η i t)))) rt h1
    (fun i => O.mul_nonneg _ _ (ν0 i.1) (O.mul_nonneg _ _ (u0 _) (u0 _))) δ0
    (fun i => mo_pair K G w l V hR (γ i) (η i)) (fun i => mo_pair K G w l V hR (fun t => G.iv (γ i t)) (fun t => G.iv (η i t))) hs2 n c c0
  have z2' : sm K (fun i : (A × A) × (H × H) => K.mul (nx K u (nu K G w β) i) (pow K (w2 K w) (V2 K V) (prs l l) n i.1 (τ i.2.1 i.1.1, τ i.2.2 i.1.2))) (lx m (prs l l)) =
      I K w l (fun g => K.mul (β g) (au K G w l (di K w l (W K u m V τ) n) g)) := z2
  rw [z2'] at T
  have q : sm K (fun i : (A × A) × (H × H) => K.mul (nx K u (nu K G w β) i) (pow K (w2 K w) (V2 K V) (prs l l) n (G.mu i.1.1 (G.iv (γ i 0)), G.mu i.1.2 (G.iv (η i 0)))
        (G.mu (τ i.2.1 i.1.1) (G.iv (γ i (0 + n + 1))), G.mu (τ i.2.2 i.1.2) (G.iv (η i (0 + n + 1)))))) (lx m (prs l l)) =
      sm K (fun p => K.mul (nu K G w β p) (K.mul (pow K w (W K u m V τ) l n p.1 (G.mu p.1 (G.iv (G.mu (G.iv p.1) p.2)))) (pow K w (W K u m V τ) l n p.2 (G.mu p.2 (G.mu (G.iv p.1) p.2))))) (prs l l) := by
    refine Eq.trans (sm_cg K _ _ (fun i => ?_) _) (two' (fun p => p.1) (fun p => p.2) (fun p => G.mu p.1 (G.iv (G.mu (G.iv p.1) p.2))) (fun p => G.mu p.2 (G.mu (G.iv p.1) p.2)))
    rw [γ0 i, η0 i, γT i, ηT i, G.iv1, G.mu1, G.mu1, ci, ci, tc, tc, iv_rv G S i.1.2 i.1.1]
  have q' : sm K (fun i : (A × A) × (H × H) => K.mul (nx K u (nu K G w β) i) (pow K (w2 K w) (V2 K V) (prs l l) n (G.mu i.1.1 (γ i 0), G.mu i.1.2 (η i 0))
        (G.mu (τ i.2.1 i.1.1) (γ i (0 + n + 1)), G.mu (τ i.2.2 i.1.2) (η i (0 + n + 1))))) (lx m (prs l l)) =
      sm K (fun p => K.mul (nu K G w β p) (K.mul (pow K w (W K u m V τ) l n p.1 p.2) (pow K w (W K u m V τ) l n p.1 p.2))) (prs l l) := by
    refine Eq.trans (sm_cg K _ _ (fun i => ?_) _) ((two' (fun p => p.1) (fun p => p.2) (fun p => p.2) (fun p => p.1)).trans (sm_cg K _ _ (fun p => ?_) (prs l l)))
    · rw [γ0 i, η0 i, γT i, ηT i, G.mu1, G.mu1, tc, tc, G.can, G.can]
    · rw [sn p.2 p.1]
  have T' := O.le_trans _ _ _ T (O.add_le_add _ _ _ _ (TripleE.le_of_eq' K O _ _ q') (O.le_refl _))
  have j' := O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ q) j
  have Q0 : O.le K.zero (I K w l (fun g => K.mul (β g) (au K G w l (di K w l (W K u m V τ) n) g))) := I_nn K O w l w0 _ (fun g => O.mul_nonneg _ _
    (b' g) (I_nn K O w l w0 _ (fun u => O.mul_nonneg _ _ (PN _ _) (PN _ _))))
  generalize I K w l (fun g => K.mul (β g) (au K G w l (di K w l (W K u m V τ) n) g)) = Z at *
  have f2 := O.mul_nonneg _ _ Q0 (to_sub K O _ _ he)
  have f3 := O.mul_nonneg _ _ (nn_add K O _ _ c0 c0) (to_sub K O _ _ hD)
  have f4 := O.mul_nonneg _ _ (TwistGap.sq0 K O c) (to_sub K O _ _ j')
  refine of_cert K O _ _ _ (nn_add K O _ _ (nn_add K O _ _ f2 (nn_add K O _ _ f3 f4)) (to_sub K O _ _ T')) ?_
  generalize sm K (fun i => K.mul (nx K u (nu K G w β) i) (kp K (w2 K w) (V2 K V) (prs l l) (δ i) 0 n i.1 (τ i.2.1 i.1.1, τ i.2.2 i.1.2))) (lx m (prs l l)) = s1
  generalize sm K (fun i : (A × A) × (H × H) => K.mul (nx K u (nu K G w β) i) (pow K (w2 K w) (V2 K V) (prs l l) n (G.mu i.1.1 (G.iv (γ i 0)), G.mu i.1.2 (G.iv (η i 0)))
        (G.mu (τ i.2.1 i.1.1) (G.iv (γ i (0 + n + 1))), G.mu (τ i.2.2 i.1.2) (G.iv (η i (0 + n + 1)))))) (lx m (prs l l)) = s2
  generalize sm K (fun p : A × A => K.mul (nu K G w β p) (K.mul (pow K w (W K u m V τ) l n p.1 p.2) (pow K w (W K u m V τ) l n p.1 p.2))) (prs l l) = s4
  lib_ring

/-- **the loss with the peak of the cell weight averaged over the orbit**: with X = e Z from mid, X ≤ B Σ_p Σ_q W^T(p,q)² -/
theorem cell (w0 : ∀ z, O.le K.zero (w z)) (U1 : sm K u m = K.one) (F : A → A → R) (Fi : ∀ h p q, F p (τ h q) = F p q)
    (inv : ∀ h p, I K w l (fun q => K.mul (β (G.mu p (G.iv (τ h q)))) (K.mul (F p (τ h q)) (F p (τ h q)))) = I K w l (fun q => K.mul (β (G.mu p (G.iv q))) (K.mul (F p q) (F p q))))
    (B : R) (hB : ∀ p q, O.le (I K u m (fun h => β (G.mu p (G.iv (τ h q))))) B) (X : R)
    (hX : O.le X (sm K (fun p : A × A => K.mul (nu K G w β p) (K.mul (F p.1 p.2) (F p.1 p.2))) (prs l l))) :
    O.le X (K.mul B (I K w l (fun p => I K w l (fun q => K.mul (F p q) (F p q))))) := by
  rw [as_two K G w l β (fun y z => K.mul (F y z) (F y z))] at hX
  exact OrbitCell.comb K O w l u m (fun p q => β (G.mu p (G.iv q))) (fun p q => K.mul (F p q) (F p q)) τ w0 (fun p q => TwistGap.sq0 K O (F p q)) U1
    (fun h p q => by rw [Fi h p q]) inv B hB X _ hX rfl

end GaugeMid

#print axioms GaugeMid.ix
#print axioms GaugeMid.mid
#print axioms GaugeMid.cell
