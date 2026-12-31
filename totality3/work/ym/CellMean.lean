/-
  ym/CellMean — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 34g): the loss of ym/ConcLoss for a cell weight β which
  need not be the autocorrelation of one function.
    mid      e Z ≤ Σ_p Σ_q β(p q⁻¹) V^T(p,q)², Z = Σ_ω β(ω) Σ_u d(ω u) d(u), d the diagonal of the power
    keep     e Z ≤ B hs, B a bound of β
    all      the functions for which the invariance is used, for a polynomial β
    links    **n links of SU(2): (1 - D)² Z ≤ B^n hs, D the mean cost of the opposite moves, D ≤ 1**, for cell weights β i ≤ B which satisfy
             CellCube.OneCub
  The one step inequality of the kernel and a bound D < 1 are hypotheses.
  Lean 4 core only, no axioms.
-/
import ym.CellCube

namespace CellMean

section
open YMChain QBinom UVRec GaussSum CellLoss PathShift PathMean TwoLoop CellPair GroupMv PairCube CubeMono PolyInv InvLoss
variable {R : Type} (K : DetChain.CRing R) (O : ORing K) {A : Type} (G : Gp A) (S : As G) (w : A → R) (l : List A) (V : A → A → R) (β : A → R) (ex : R → R) (n : Nat)

/-- the weight of a pair -/
def nu (p : A × A) : R := K.mul (w2 K w p) (β (G.mu p.1 (G.iv p.2)))

theorem as_two (F : A → A → R) : sm K (fun p : A × A => K.mul (nu K G w β p) (F p.1 p.2)) (prs l l) =
    sm K (fun y => K.mul (w y) (sm K (fun z => K.mul (w z) (K.mul (β (G.mu y (G.iv z))) (F y z))) l)) l := by
  rw [sm_prs]
  refine sm_cg K _ _ (fun y => ?_) l
  rw [← sm_sc]
  refine sm_cg K _ _ (fun z => ?_) l
  show K.mul (K.mul (K.mul (w y) (w z)) (β (G.mu y (G.iv z)))) (F y z) = _
  lib_ring

def Hh (y z : A) : R := K.mul (β (G.mu y (G.iv z))) (K.mul (di K w l V n (G.mu y (G.iv (G.mu (G.iv y) z)))) (di K w l V n (G.mu z (G.mu (G.iv y) z))))

include S in
/-- the loss with the average kept, before the bound of the peak -/
theorem mid (rt : Rt K O) (h1 : O.le K.zero K.one) (w0 : ∀ z, O.le K.zero (w z)) (V0 : ∀ x y, O.le K.zero (V x y))
    (e0 : ∀ u, O.le K.zero (ex u)) (tan : ∀ u, O.le (K.add K.one u) (ex u))
    (sn : ∀ x y, pow K w V l n x y = pow K w V l n y x)
    (pd : ∀ x y, O.le (K.mul (pow K w V l n x y) (pow K w V l n x y)) (K.mul (pow K w V l n x x) (pow K w V l n y y)))
    (b' : ∀ g, O.le K.zero (β g))
    -- the functions for which the invariance is used
    (hR : ∀ n x y, Ri K G w l (fun z => K.mul (V x z) (pow K w V l n z y))) (U : ∀ z, Ri K G w l (fun y => K.mul (β (G.mu y (G.iv z))) (K.mul (di K w l V n y) (di K w l V n z))))
    (c1 : ∀ z, Ri K G w l (fun y => Hh K G w l V β n y z)) (c2 : ∀ g, Li K G w l (fun z => Hh K G w l V β n (G.mu g z) z))
    -- the paths and their costs
    (γ : A × A → Nat → A) (γ0 : ∀ p, γ p 0 = G.on) (γT : ∀ p : A × A, γ p (0 + n + 1) = G.mu (G.iv p.1) p.2)
    (δ : A × A → Nat → A × A → A × A → R) (δ0 : ∀ i t x y, O.le K.zero (δ i t x y))
    (hs2 : ∀ i t x y, O.le (K.mul (g K (V2 K V) ex (δ i) t x y) (g K (V2 K V) ex (δ i) t x y))
      (K.mul (V2 K V (G.mu x.1 (γ i t), G.mu x.2 (G.iv (γ i t))) (G.mu y.1 (γ i (t + 1)), G.mu y.2 (G.iv (γ i (t + 1)))))
        (V2 K V (G.mu x.1 (G.iv (γ i t)), G.mu x.2 (γ i t)) (G.mu y.1 (G.iv (γ i (t + 1))), G.mu y.2 (γ i (t + 1))))))
    (D J J' c e : R) (hJ : K.add J J = K.add K.one J') (c0 : O.le K.zero c) (ee : O.le K.zero e)
    (he : O.le (K.add e (K.mul (K.mul c c) J)) (K.mul (K.add c c) (K.add K.one (K.neg D))))
    (hc : O.le (I K w l (fun g => K.mul (β g) (au K G w l (di K w l V n) (G.mu g (G.mu g g))))) (K.mul J' (I K w l (fun g => K.mul (β g) (au K G w l (di K w l V n) g)))))
    (hD : O.le (sm K (fun p => K.mul (nu K G w β p) (kp K (w2 K w) (V2 K V) (prs l l) (δ p) 0 n p p)) (prs l l)) (K.mul D (I K w l (fun g => K.mul (β g) (au K G w l (di K w l V n) g))))) :
    O.le (K.mul e (I K w l (fun g => K.mul (β g) (au K G w l (di K w l V n) g))))
      (sm K (fun p : A × A => K.mul (nu K G w β p) (K.mul (pow K w V l n p.1 p.2) (pow K w V l n p.1 p.2))) (prs l l)) := by
  have PN := pow_nn K O w V l w0 V0 n
  have ν0 : ∀ p, O.le K.zero (nu K G w β p) := fun p => O.mul_nonneg _ _ (O.mul_nonneg _ _ (w0 p.1) (w0 p.2)) (b' _)
  have z : sm K (fun p : A × A => K.mul (nu K G w β p) (K.mul (pow K w V l n p.1 p.1) (pow K w V l n p.2 p.2))) (prs l l) =
      I K w l (fun g => K.mul (β g) (au K G w l (di K w l V n) g)) := by
    rw [as_two K G w l β (fun y z => K.mul (pow K w V l n y y) (pow K w V l n z z))]
    exact same K G S w l (β) (di K w l V n) U
  have z2 : sm K (fun p : A × A => K.mul (nu K G w β p) (pow K (w2 K w) (V2 K V) (prs l l) n p p)) (prs l l) =
      I K w l (fun g => K.mul (β g) (au K G w l (di K w l V n) g)) := by
    rw [← z]
    exact sm_cg K _ _ (fun p => by rw [pow_two]) (prs l l)
  -- the ends of the opposite move
  have cu : sm K (fun p : A × A => K.mul (nu K G w β p) (K.mul (di K w l V n (G.mu p.1 (G.iv (G.mu (G.iv p.1) p.2)))) (di K w l V n (G.mu p.2 (G.mu (G.iv p.1) p.2))))) (prs l l) =
      I K w l (fun g => K.mul (β g) (au K G w l (di K w l V n) (G.mu g (G.mu g g)))) := by
    refine Eq.trans (as_two K G w l β (fun y z => K.mul (di K w l V n (G.mu y (G.iv (G.mu (G.iv y) z)))) (di K w l V n (G.mu z (G.mu (G.iv y) z))))) ?_
    refine Eq.trans (cubed K G w l (Hh K G w l V β n) c1 c2) ?_
    refine I_cg K w l _ _ (fun g => ?_)
    refine Eq.trans ?_ (I_c K w l (β g) (fun u => K.mul (di K w l V n (G.mu (G.mu g (G.mu g g)) u)) (di K w l V n u)))
    refine I_cg K w l _ _ (fun u => ?_)
    unfold Hh
    rw [rat G S g (G.mu g u), end1 G S g (G.mu g u), end2 G S g u, S.as g (G.mu g g) u, S.as g g u]
  have j := EndMove.diag K O (pow K w V l n) (nu K G w β) (fun p => G.mu p.1 (G.iv (G.mu (G.iv p.1) p.2))) (fun p => G.mu p.2 (G.mu (G.iv p.1) p.2)) (prs l l) rt ν0 PN pd J J' hJ (by
    refine O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ cu) ?_
    rw [z]
    exact hc)
  rw [z] at j
  have T := two K O (w2 K w) (V2 K V) (prs l l) ex (fun p => O.mul_nonneg _ _ (w0 p.1) (w0 p.2)) (fun p q => O.mul_nonneg _ _ (V0 _ _) (V0 _ _)) e0 tan
    (nu K G w β) (prs l l) (fun p => p) (fun p => p) δ (fun i t p => (G.mu p.1 (γ i t), G.mu p.2 (G.iv (γ i t)))) (fun i t p => (G.mu p.1 (G.iv (γ i t)), G.mu p.2 (γ i t))) rt h1 ν0 δ0
    (fun i => mo_pair K G w l V hR (γ i) (fun t => G.iv (γ i t))) (fun i => mo_pair K G w l V hR (fun t => G.iv (γ i t)) (γ i)) hs2 n c c0
  rw [z2] at T
  have q : sm K (fun p : A × A => K.mul (nu K G w β p) (pow K (w2 K w) (V2 K V) (prs l l) n (G.mu p.1 (G.iv (γ p 0)), G.mu p.2 (γ p 0)) (G.mu p.1 (G.iv (γ p (0 + n + 1))), G.mu p.2 (γ p (0 + n + 1))))) (prs l l) =
      sm K (fun p => K.mul (nu K G w β p) (K.mul (pow K w V l n p.1 (G.mu p.1 (G.iv (G.mu (G.iv p.1) p.2)))) (pow K w V l n p.2 (G.mu p.2 (G.mu (G.iv p.1) p.2))))) (prs l l) :=
    sm_cg K _ _ (fun p => by rw [γ0 p, γT p, G.iv1, G.mu1, G.mu1, pow_two]) (prs l l)
  have q' : sm K (fun p : A × A => K.mul (nu K G w β p) (pow K (w2 K w) (V2 K V) (prs l l) n (G.mu p.1 (γ p 0), G.mu p.2 (G.iv (γ p 0))) (G.mu p.1 (γ p (0 + n + 1)), G.mu p.2 (G.iv (γ p (0 + n + 1)))))) (prs l l) =
      sm K (fun p => K.mul (nu K G w β p) (K.mul (pow K w V l n p.1 p.2) (pow K w V l n p.1 p.2))) (prs l l) :=
    sm_cg K _ _ (fun p => by
      rw [γ0 p, γT p, G.iv1, G.mu1, G.mu1, G.can, G.rev, pow_two]
      show K.mul (nu K G w β p) (K.mul (pow K w V l n p.1 p.2) (pow K w V l n p.2 p.1)) = _
      rw [sn p.2 p.1]) (prs l l)
  have T' := O.le_trans _ _ _ T (O.add_le_add _ _ _ _ (TripleE.le_of_eq' K O _ _ q') (O.le_refl _))
  have j' := O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ q) j
  have Q0 : O.le K.zero (I K w l (fun g => K.mul (β g) (au K G w l (di K w l V n) g))) := I_nn K O w l w0 _ (fun g => O.mul_nonneg _ _
    (b' g) (I_nn K O w l w0 _ (fun u => O.mul_nonneg _ _ (PN _ _) (PN _ _))))
  generalize I K w l (fun g => K.mul (β g) (au K G w l (di K w l V n) g)) = Z at *
  have f2 := O.mul_nonneg _ _ Q0 (to_sub K O _ _ he)
  have f3 := O.mul_nonneg _ _ (nn_add K O _ _ c0 c0) (to_sub K O _ _ hD)
  have f4 := O.mul_nonneg _ _ (TwistGap.sq0 K O c) (to_sub K O _ _ j')
  refine of_cert K O _ _ _ (nn_add K O _ _ (nn_add K O _ _ f2 (nn_add K O _ _ f3 f4)) (to_sub K O _ _ T')) ?_
  generalize sm K (fun p => K.mul (nu K G w β p) (kp K (w2 K w) (V2 K V) (prs l l) (δ p) 0 n p p)) (prs l l) = s1
  generalize sm K (fun p : A × A => K.mul (nu K G w β p) (K.mul (pow K w V l n p.1 (G.mu p.1 (G.iv (G.mu (G.iv p.1) p.2)))) (pow K w V l n p.2 (G.mu p.2 (G.mu (G.iv p.1) p.2))))) (prs l l) = s2
  generalize sm K (fun p : A × A => K.mul (nu K G w β p) (K.mul (pow K w V l n p.1 p.2) (pow K w V l n p.1 p.2))) (prs l l) = s4
  lib_ring

include S in
/-- **the loss with the average kept** -/
theorem keep (rt : Rt K O) (h1 : O.le K.zero K.one) (w0 : ∀ z, O.le K.zero (w z)) (V0 : ∀ x y, O.le K.zero (V x y))
    (e0 : ∀ u, O.le K.zero (ex u)) (tan : ∀ u, O.le (K.add K.one u) (ex u))
    (sn : ∀ x y, pow K w V l n x y = pow K w V l n y x)
    (pd : ∀ x y, O.le (K.mul (pow K w V l n x y) (pow K w V l n x y)) (K.mul (pow K w V l n x x) (pow K w V l n y y)))
    (b' : ∀ g, O.le K.zero (β g)) (B : R) (hB : ∀ g, O.le (β g) B)
    -- the functions for which the invariance is used
    (hR : ∀ n x y, Ri K G w l (fun z => K.mul (V x z) (pow K w V l n z y))) (U : ∀ z, Ri K G w l (fun y => K.mul (β (G.mu y (G.iv z))) (K.mul (di K w l V n y) (di K w l V n z))))
    (c1 : ∀ z, Ri K G w l (fun y => Hh K G w l V β n y z)) (c2 : ∀ g, Li K G w l (fun z => Hh K G w l V β n (G.mu g z) z))
    -- the paths and their costs
    (γ : A × A → Nat → A) (γ0 : ∀ p, γ p 0 = G.on) (γT : ∀ p : A × A, γ p (0 + n + 1) = G.mu (G.iv p.1) p.2)
    (δ : A × A → Nat → A × A → A × A → R) (δ0 : ∀ i t x y, O.le K.zero (δ i t x y))
    (hs2 : ∀ i t x y, O.le (K.mul (g K (V2 K V) ex (δ i) t x y) (g K (V2 K V) ex (δ i) t x y))
      (K.mul (V2 K V (G.mu x.1 (γ i t), G.mu x.2 (G.iv (γ i t))) (G.mu y.1 (γ i (t + 1)), G.mu y.2 (G.iv (γ i (t + 1)))))
        (V2 K V (G.mu x.1 (G.iv (γ i t)), G.mu x.2 (γ i t)) (G.mu y.1 (G.iv (γ i (t + 1))), G.mu y.2 (γ i (t + 1))))))
    (D J J' c e : R) (hJ : K.add J J = K.add K.one J') (c0 : O.le K.zero c) (ee : O.le K.zero e)
    (he : O.le (K.add e (K.mul (K.mul c c) J)) (K.mul (K.add c c) (K.add K.one (K.neg D))))
    (hc : O.le (I K w l (fun g => K.mul (β g) (au K G w l (di K w l V n) (G.mu g (G.mu g g))))) (K.mul J' (I K w l (fun g => K.mul (β g) (au K G w l (di K w l V n) g)))))
    (hD : O.le (sm K (fun p => K.mul (nu K G w β p) (kp K (w2 K w) (V2 K V) (prs l l) (δ p) 0 n p p)) (prs l l)) (K.mul D (I K w l (fun g => K.mul (β g) (au K G w l (di K w l V n) g))))) :
    O.le (K.mul e (I K w l (fun g => K.mul (β g) (au K G w l (di K w l V n) g)))) (K.mul (B) (hs K w (pow K w V l n) l)) := by
  -- the squares
  have u : O.le (sm K (fun p : A × A => K.mul (nu K G w β p) (K.mul (pow K w V l n p.1 p.2) (pow K w V l n p.1 p.2))) (prs l l)) (K.mul (B) (hs K w (pow K w V l n) l)) := by
    have m := sm_mo K O (fun p : A × A => K.mul (nu K G w β p) (K.mul (pow K w V l n p.1 p.2) (pow K w V l n p.1 p.2)))
      (fun p => K.mul (B) (K.mul (w2 K w p) (K.mul (pow K w V l n p.1 p.2) (pow K w V l n p.1 p.2)))) (prs l l) (fun p _ =>
        of_cert K O _ _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ (w0 p.1) (w0 p.2)) (TwistGap.sq0 K O (pow K w V l n p.1 p.2)))
          (to_sub K O _ _ (hB (G.mu p.1 (G.iv p.2))))) (by
            show K.add (K.mul (B) _) (K.neg (K.mul (K.mul (K.mul (w p.1) (w p.2)) (β (G.mu p.1 (G.iv p.2)))) _)) = _
            unfold w2
            lib_ring))
    rw [sm_sc] at m
    have q3 : sm K (fun p : A × A => K.mul (w2 K w p) (K.mul (pow K w V l n p.1 p.2) (pow K w V l n p.1 p.2))) (prs l l) = hs K w (pow K w V l n) l := by
      rw [sm_prs]
      rfl
    rw [q3] at m
    exact m
  exact O.le_trans _ _ _ (mid K O G S w l V β ex n rt h1 w0 V0 e0 tan sn pd b' hR U c1 c2 γ γ0 γT δ δ0 hs2 D J J' c e hJ c0 ee he hc hD) u

end

section
open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec GaussSum CellLoss PathShift PathMean TwoLoop CellPair GroupMv PairCube CubeMono PolyInv SliceGp LinkInv PolyMap InvLoss PushPoly PolyLoss
open ConcLoss (chn_pn)
open CellMean (Hh nu)

/-- **the functions for which the invariance is used** -/
theorem all (n : Nat) (w : Cf ratR n → Q) (l : List (Cf ratR n)) (a b : Nat) (V : Cf ratR n → Cf ratR n → Q) (hV : TK a n V) (β : Cf ratR n → Q) (A : PN b n β)
    (E : Nat) (hE : b + b + 0 + 12 * a ≤ E) (hq : ∀ F, PN E n F → Ri ratR (cfG ratR n) w l F ∧ Li ratR (cfG ratR n) w l F) (m : Nat) :
    (∀ z, Ri ratR (cfG ratR n) w l (fun y => ratR.mul (β ((cfG ratR n).mu y ((cfG ratR n).iv z))) (ratR.mul (di ratR w l V m y) (di ratR w l V m z)))) ∧
    (∀ m x y, Ri ratR (cfG ratR n) w l (fun z => ratR.mul (V x z) (pow ratR w V l m z y))) ∧
    (∀ z, Ri ratR (cfG ratR n) w l (fun y => Hh ratR (cfG ratR n) w l V β m y z)) ∧
    ∀ g, Li ratR (cfG ratR n) w l (fun z => Hh ratR (cfG ratR n) w l V β m ((cfG ratR n).mu g z) z) := by
  have d := pn_dia n w l a V hV m
  have id := cm_id n
  have cc := cm_c 0 n
  have t1 : b * 1 + (a + a) ≤ E := Nat.le_trans (by lib_nat_le) hE
  have t5 : a + a ≤ E := Nat.le_trans (by lib_nat_le) hE
  have t6 : b * 1 + ((a + a) * 2 + (a + a) * 1) ≤ E := Nat.le_trans (by lib_nat_le) hE
  have t7 : b * 2 + ((a + a) * 3 + (a + a) * 3) ≤ E := Nat.le_trans (by lib_nat_le) hE
  have lft : ∀ g, PM 1 n (fun x => (cfG ratR n).mu g x) := fun g => cm_mu 0 1 n _ _ (cc g) id
  have rgt : ∀ g, PM 1 n (fun x => (cfG ratR n).mu x g) := fun g => cm_mu 1 0 n _ _ id (cc g)
  refine ⟨fun z => (hq _ ?_).1, fun m x y => (hq _ ?_).1, fun z => (hq _ ?_).1, fun g => (hq _ ?_).2⟩
  · exact pn_le _ E t1 n _ (pn_mu (b * 1) (a + a) n _ _ (pn_cmp b 1 n _ _ (rgt _) A) (pn_cs _ n _ _ d))
  · exact pn_le _ E t5 n _ (pn_mu a a n _ _ (tk_y a n V x hV) (tk_x a n _ y (tk_pow n w l a V hV m)))
  · have p1 : PM 1 n (fun y => (cfG ratR n).mu ((cfG ratR n).iv y) z) := cm_mu 1 0 n _ _ (cm_iv 1 n _ id) (cc z)
    have p2 : PM 2 n (fun y => (cfG ratR n).mu y ((cfG ratR n).iv ((cfG ratR n).mu ((cfG ratR n).iv y) z))) := cm_mu 1 1 n _ _ id (cm_iv 1 n _ p1)
    have p3 : PM 1 n (fun y => (cfG ratR n).mu z ((cfG ratR n).mu ((cfG ratR n).iv y) z)) := cm_mu 0 1 n _ _ (cc z) p1
    exact pn_le _ E t6 n _ (pn_mu (b * 1) ((a + a) * 2 + (a + a) * 1) n _ _ (pn_cmp b 1 n _ _ (rgt _) A) (pn_mu ((a + a) * 2) ((a + a) * 1) n _ _ (pn_cmp (a + a) 2 n _ _ p2 d) (pn_cmp (a + a) 1 n _ _ p3 d)))
  · have p0 : PM 2 n (fun z => (cfG ratR n).mu ((cfG ratR n).mu g z) ((cfG ratR n).iv z)) := cm_mu 1 1 n _ _ (lft g) (cm_iv 1 n _ id)
    have p1 : PM 2 n (fun z => (cfG ratR n).mu ((cfG ratR n).iv ((cfG ratR n).mu g z)) z) := cm_mu 1 1 n _ _ (cm_iv 1 n _ (lft g)) id
    have p2 : PM 3 n (fun z => (cfG ratR n).mu ((cfG ratR n).mu g z) ((cfG ratR n).iv ((cfG ratR n).mu ((cfG ratR n).iv ((cfG ratR n).mu g z)) z))) := cm_mu 1 2 n _ _ (lft g) (cm_iv 2 n _ p1)
    have p3 : PM 3 n (fun z => (cfG ratR n).mu z ((cfG ratR n).mu ((cfG ratR n).iv ((cfG ratR n).mu g z)) z)) := cm_mu 1 2 n _ _ id p1
    exact pn_le _ E t7 n _ (pn_mu (b * 2) ((a + a) * 3 + (a + a) * 3) n _ _ (pn_cmp b 2 n _ _ p0 A) (pn_mu ((a + a) * 3) ((a + a) * 3) n _ _ (pn_cmp (a + a) 3 n _ _ p2 d) (pn_cmp (a + a) 3 n _ _ p3 d)))


variable (β : Nat → Un ratR → Q)

/-- B^n -/
def pk (B : Q) : Nat → Q
  | 0 => ratR.one
  | n + 1 => ratR.mul B (pk B n)

theorem pk_le (β0 : ∀ i x, ratO.le ratR.zero (β i x)) (B : Q) (hB : ∀ i x, ratO.le (β i x) B) : ∀ (n i : Nat) (x : Cf ratR n), ratO.le (chn β n i x) (pk B n)
  | 0, _, _ => ratO.le_refl _
  | n + 1, i, x => by
    show ratO.le (ratR.mul (β i x.1) (chn β n (i + 1) x.2)) (ratR.mul B (pk B n))
    have p := pk_le β0 B hB n (i + 1) x.2
    have B0 := ratO.le_trans _ _ _ (β0 i x.1) (hB i x.1)
    refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (ratO.mul_nonneg _ _ B0 (to_sub ratR ratO _ _ p)) (ratO.mul_nonneg _ _ (chn_nn β β0 n (i + 1) x.2) (to_sub ratR ratO _ _ (hB i x.1)))) ?_
    generalize chn β n (i + 1) x.2 = u
    generalize β i x.1 = v
    generalize pk B n = t
    lib_ring

/-- **n links** -/
theorem links (n a b : Nat) (w1 : Un ratR → Q) (l1 : List (Un ratR)) (w0 : ∀ u, ratO.le ratR.zero (w1 u))
    (hq : ∀ f, Pd (b + b + 0 + 12 * a) f → Ri ratR (unG ratR) w1 l1 f ∧ Li ratR (unG ratR) w1 l1 f)
    (V : Cf ratR n → Cf ratR n → Q) (hV : TK a n V) (V0 : ∀ x y, ratO.le ratR.zero (V x y))
    (hβ : ∀ i, Pd b (β i)) (β0 : ∀ i x, ratO.le ratR.zero (β i x)) (B : Q) (hB : ∀ i x, ratO.le (β i x) B) (cub : ∀ i, CellCube.OneCub w1 l1 β (b + b + 0 + 12 * a) i)
    (ex : Q → Q) (m : Nat) (e0 : ∀ u, ratO.le ratR.zero (ex u)) (tan : ∀ u, ratO.le (ratR.add ratR.one u) (ex u))
    (sn : ∀ x y, pow ratR (wn w1 n) V (ln l1 n) m x y = pow ratR (wn w1 n) V (ln l1 n) m y x)
    (pd : ∀ x y, ratO.le (ratR.mul (pow ratR (wn w1 n) V (ln l1 n) m x y) (pow ratR (wn w1 n) V (ln l1 n) m x y)) (ratR.mul (pow ratR (wn w1 n) V (ln l1 n) m x x) (pow ratR (wn w1 n) V (ln l1 n) m y y)))
    (γ : Cf ratR n × Cf ratR n → Nat → Cf ratR n) (γ0 : ∀ p, γ p 0 = (cfG ratR n).on) (γT : ∀ p, γ p (0 + m + 1) = (cfG ratR n).mu ((cfG ratR n).iv p.1) p.2)
    (δ : Cf ratR n × Cf ratR n → Nat → Cf ratR n × Cf ratR n → Cf ratR n × Cf ratR n → Q) (δ0 : ∀ i t x y, ratO.le ratR.zero (δ i t x y))
    (h : ∀ i t x y, ratO.le (ratR.mul (g ratR (V2 ratR V) ex (δ i) t x y) (g ratR (V2 ratR V) ex (δ i) t x y))
      (ratR.mul (V2 ratR V ((cfG ratR n).mu x.1 (γ i t), (cfG ratR n).mu x.2 ((cfG ratR n).iv (γ i t))) ((cfG ratR n).mu y.1 (γ i (t + 1)), (cfG ratR n).mu y.2 ((cfG ratR n).iv (γ i (t + 1)))))
        (V2 ratR V ((cfG ratR n).mu x.1 ((cfG ratR n).iv (γ i t)), (cfG ratR n).mu x.2 (γ i t)) ((cfG ratR n).mu y.1 ((cfG ratR n).iv (γ i (t + 1))), (cfG ratR n).mu y.2 (γ i (t + 1))))))
    (D : Q) (D1 : ratO.le D ratR.one)
    (hD : ratO.le (sm ratR (fun p => ratR.mul (nu ratR (cfG ratR n) (wn w1 n) (chn β n 0) p) (kp ratR (w2 ratR (wn w1 n)) (V2 ratR V) (prs (ln l1 n) (ln l1 n)) (δ p) 0 m p p)) (prs (ln l1 n) (ln l1 n)))
      (ratR.mul D (I ratR (wn w1 n) (ln l1 n) (fun g => ratR.mul (chn β n 0 g) (au ratR (cfG ratR n) (wn w1 n) (ln l1 n) (di ratR (wn w1 n) (ln l1 n) V m) g))))) :
    ratO.le (ratR.mul (ratR.mul (ratR.add ratR.one (ratR.neg D)) (ratR.add ratR.one (ratR.neg D)))
        (I ratR (wn w1 n) (ln l1 n) (fun g => ratR.mul (chn β n 0 g) (au ratR (cfG ratR n) (wn w1 n) (ln l1 n) (di ratR (wn w1 n) (ln l1 n) V m) g))))
      (ratR.mul (pk B n) (hs ratR (wn w1 n) (pow ratR (wn w1 n) V (ln l1 n) m) (ln l1 n))) := by
  have H := conf w1 l1 (b + b + 0 + 12 * a) hq n
  obtain ⟨U, hR, c1, c2⟩ := all n (wn w1 n) (ln l1 n) a b V hV (chn β n 0) (chn_pn β b hβ n 0) (b + b + 0 + 12 * a) (Nat.le_refl _) H m
  have d1 := to_sub ratR ratO _ _ D1
  refine keep ratR ratO (cfG ratR n) (asC n) (wn w1 n) (ln l1 n) V (chn β n 0) ex m rtQ IntBox.one_nn' (wn_nn w1 w0 n) V0 e0 tan sn pd (chn_nn β β0 n 0) (pk B n) (pk_le β β0 B hB n 0) hR U c1 c2
    γ γ0 γT δ δ0 h D ratR.one ratR.one (ratR.add ratR.one (ratR.neg D)) _ rfl d1 (ratO.mul_nonneg _ _ d1 d1) (TripleE.le_of_eq' ratR ratO _ _ (by lib_ring)) ?_ hD
  rw [ratR.one_mul]
  exact CellCube.comp w1 l1 (a + a) (b + b + 0 + 12 * a) (by lib_nat_le) hq w0 β cub n 0 _ (pn_dia n (wn w1 n) (ln l1 n) a V hV m)

end

end CellMean

#print axioms CellMean.mid
#print axioms CellMean.keep
#print axioms CellMean.all
#print axioms CellMean.pk_le
#print axioms CellMean.links
