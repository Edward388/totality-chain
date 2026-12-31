/-
  ym/ConcLoss — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 32): the loss of ym/InvLoss with the average over the cell
  kept, and the constant 1 of ym/PosCube put in.
    In ym/InvLoss the average Z = Σ_ω β(ω) Σ_u d(ω u) d(u), d the diagonal of the power, is bounded below by (|χ| tr)², which loses the
    volume of the cell once for every link.  When d is concentrated near one point Z is much larger than that, so Z is kept here.
    au_pk     the autocorrelation β of χ is largest at 1, where it is Σ χ²
    mid       e Z ≤ Σ_p Σ_q β(p q⁻¹) V^T(p,q)²
    keep      e Z ≤ (Σ χ²) hs, hs the sum of the squares of the power
    chn_pn    the weight of n links is of the class PN
    links     **n links of SU(2): (1 - D)² Z ≤ (Σ χ²) hs, D the mean cost of the opposite moves, D ≤ 1; no constant depends on the number of
              links**, for a cell weight which satisfies PosCube.OneCub on every link
  So the loss tr²/hs is at most 1/((1 - D)² E), E the mean of β(ω)/β(1) for two independent points distributed as d.
  OneCub, the one step inequality of the kernel and a bound D < 1 are hypotheses.
  Lean 4 core only, no axioms.
-/
import ym.PosCube

namespace ConcLoss

section
open YMChain QBinom UVRec GaussSum CellLoss PathShift PathMean TwoLoop CellPair GroupMv PairCube CubeMono PolyInv InvLoss
variable {R : Type} (K : DetChain.CRing R) (O : ORing K) {A : Type} (G : Gp A) (S : As G) (w : A → R) (l : List A) (V : A → A → R) (χ : A → R) (r : A → A → R) (ex : R → R) (n : Nat)

/-- the autocorrelation is largest at 1 -/
theorem au_pk (rt : Rt K O) (h1 : O.le K.zero K.one) (w0 : ∀ z, O.le K.zero (w z)) (χ0 : ∀ x, O.le K.zero (χ x)) (b2 : Li K G w l (fun x => K.mul (χ x) (χ x))) (g : A) :
    O.le (au K G w l χ g) (I K w l (fun x => K.mul (χ x) (χ x))) := by
  have n0 : O.le K.zero (I K w l (fun x => K.mul (χ x) (χ x))) := I_nn K O w l w0 _ (fun x => TwistGap.sq0 K O _)
  have CS := cs_ab K O rt K.one h1 (fun x => K.mul (w x) (K.mul (χ (G.mu g x)) (χ x))) (fun x => K.mul (w x) (K.mul (χ (G.mu g x)) (χ (G.mu g x)))) (fun x => K.mul (w x) (K.mul (χ x) (χ x)))
    (fun x => O.mul_nonneg _ _ (w0 x) (O.mul_nonneg _ _ (χ0 _) (χ0 _))) (fun x => O.mul_nonneg _ _ (w0 x) (TwistGap.sq0 K O _)) (fun x => O.mul_nonneg _ _ (w0 x) (TwistGap.sq0 K O _))
    (fun x => of_cert K O _ _ _ (O.le_refl K.zero) (by
      generalize χ (G.mu g x) = p
      lib_ring)) l
  rw [K.one_mul] at CS
  refine rt _ _ n0 (O.le_trans _ _ _ CS (TripleE.le_of_eq' K O _ _ ?_))
  exact congrArg (fun t => K.mul t (I K w l (fun x => K.mul (χ x) (χ x)))) (b2 g)

include S in
/-- the loss with the average kept, before the bound of the peak -/
theorem mid (rt : Rt K O) (h1 : O.le K.zero K.one) (w0 : ∀ z, O.le K.zero (w z)) (V0 : ∀ x y, O.le K.zero (V x y))
    (e0 : ∀ u, O.le K.zero (ex u)) (tan : ∀ u, O.le (K.add K.one u) (ex u))
    (sn : ∀ x y, pow K w V l n x y = pow K w V l n y x)
    (pd : ∀ x y, O.le (K.mul (pow K w V l n x y) (pow K w V l n x y)) (K.mul (pow K w V l n x x) (pow K w V l n y y)))
    (χ0 : ∀ x, O.le K.zero (χ x))
    -- the functions for which the invariance is used
    (hR : ∀ n x y, Ri K G w l (fun z => K.mul (V x z) (pow K w V l n z y))) (U : Use K G w l χ (di K w l V n) r)
    (c1 : ∀ z, Ri K G w l (fun y => Hh K G w l V χ n y z)) (c2 : ∀ g, Li K G w l (fun z => Hh K G w l V χ n (G.mu g z) z))
    -- the paths and their costs
    (γ : A × A → Nat → A) (γ0 : ∀ p, γ p 0 = G.on) (γT : ∀ p : A × A, γ p (0 + n + 1) = G.mu (G.iv p.1) p.2)
    (δ : A × A → Nat → A × A → A × A → R) (δ0 : ∀ i t x y, O.le K.zero (δ i t x y))
    (hs2 : ∀ i t x y, O.le (K.mul (g K (V2 K V) ex (δ i) t x y) (g K (V2 K V) ex (δ i) t x y))
      (K.mul (V2 K V (G.mu x.1 (γ i t), G.mu x.2 (G.iv (γ i t))) (G.mu y.1 (γ i (t + 1)), G.mu y.2 (G.iv (γ i (t + 1)))))
        (V2 K V (G.mu x.1 (G.iv (γ i t)), G.mu x.2 (γ i t)) (G.mu y.1 (G.iv (γ i (t + 1))), G.mu y.2 (γ i (t + 1))))))
    (D J J' c e : R) (hJ : K.add J J = K.add K.one J') (c0 : O.le K.zero c) (ee : O.le K.zero e)
    (he : O.le (K.add e (K.mul (K.mul c c) J)) (K.mul (K.add c c) (K.add K.one (K.neg D))))
    (hc : O.le (I K w l (fun g => K.mul (au K G w l χ g) (au K G w l (di K w l V n) (G.mu g (G.mu g g))))) (K.mul J' (I K w l (fun g => K.mul (au K G w l χ g) (au K G w l (di K w l V n) g)))))
    (hD : O.le (sm K (fun p => K.mul (AvgLoss.nu K G w l χ p) (kp K (w2 K w) (V2 K V) (prs l l) (δ p) 0 n p p)) (prs l l)) (K.mul D (I K w l (fun g => K.mul (au K G w l χ g) (au K G w l (di K w l V n) g))))) :
    O.le (K.mul e (I K w l (fun g => K.mul (au K G w l χ g) (au K G w l (di K w l V n) g))))
      (sm K (fun p : A × A => K.mul (AvgLoss.nu K G w l χ p) (K.mul (pow K w V l n p.1 p.2) (pow K w V l n p.1 p.2))) (prs l l)) := by
  have PN := pow_nn K O w V l w0 V0 n
  have b' : ∀ g, O.le K.zero (au K G w l χ g) := fun g => I_nn K O w l w0 _ (fun u => O.mul_nonneg _ _ (χ0 _) (χ0 _))
  have ν0 : ∀ p, O.le K.zero (AvgLoss.nu K G w l χ p) := fun p => O.mul_nonneg _ _ (O.mul_nonneg _ _ (w0 p.1) (w0 p.2)) (b' _)
  have z : sm K (fun p : A × A => K.mul (AvgLoss.nu K G w l χ p) (K.mul (pow K w V l n p.1 p.1) (pow K w V l n p.2 p.2))) (prs l l) =
      I K w l (fun g => K.mul (au K G w l χ g) (au K G w l (di K w l V n) g)) := by
    rw [AvgLoss.as_two K G w l χ (fun y z => K.mul (pow K w V l n y y) (pow K w V l n z z))]
    exact same K G S w l (au K G w l χ) (di K w l V n) U.a2
  have z2 : sm K (fun p : A × A => K.mul (AvgLoss.nu K G w l χ p) (pow K (w2 K w) (V2 K V) (prs l l) n p p)) (prs l l) =
      I K w l (fun g => K.mul (au K G w l χ g) (au K G w l (di K w l V n) g)) := by
    rw [← z]
    exact sm_cg K _ _ (fun p => by rw [pow_two]) (prs l l)
  -- the ends of the opposite move
  have cu : sm K (fun p : A × A => K.mul (AvgLoss.nu K G w l χ p) (K.mul (di K w l V n (G.mu p.1 (G.iv (G.mu (G.iv p.1) p.2)))) (di K w l V n (G.mu p.2 (G.mu (G.iv p.1) p.2))))) (prs l l) =
      I K w l (fun g => K.mul (au K G w l χ g) (au K G w l (di K w l V n) (G.mu g (G.mu g g)))) := by
    refine Eq.trans (AvgLoss.as_two K G w l χ (fun y z => K.mul (di K w l V n (G.mu y (G.iv (G.mu (G.iv y) z)))) (di K w l V n (G.mu z (G.mu (G.iv y) z))))) ?_
    refine Eq.trans (cubed K G w l (Hh K G w l V χ n) c1 c2) ?_
    refine I_cg K w l _ _ (fun g => ?_)
    refine Eq.trans ?_ (I_c K w l (au K G w l χ g) (fun u => K.mul (di K w l V n (G.mu (G.mu g (G.mu g g)) u)) (di K w l V n u)))
    refine I_cg K w l _ _ (fun u => ?_)
    unfold Hh
    rw [rat G S g (G.mu g u), end1 G S g (G.mu g u), end2 G S g u, S.as g (G.mu g g) u, S.as g g u]
  have j := EndMove.diag K O (pow K w V l n) (AvgLoss.nu K G w l χ) (fun p => G.mu p.1 (G.iv (G.mu (G.iv p.1) p.2))) (fun p => G.mu p.2 (G.mu (G.iv p.1) p.2)) (prs l l) rt ν0 PN pd J J' hJ (by
    refine O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ cu) ?_
    rw [z]
    exact hc)
  rw [z] at j
  have T := two K O (w2 K w) (V2 K V) (prs l l) ex (fun p => O.mul_nonneg _ _ (w0 p.1) (w0 p.2)) (fun p q => O.mul_nonneg _ _ (V0 _ _) (V0 _ _)) e0 tan
    (AvgLoss.nu K G w l χ) (prs l l) (fun p => p) (fun p => p) δ (fun i t p => (G.mu p.1 (γ i t), G.mu p.2 (G.iv (γ i t)))) (fun i t p => (G.mu p.1 (G.iv (γ i t)), G.mu p.2 (γ i t))) rt h1 ν0 δ0
    (fun i => mo_pair K G w l V hR (γ i) (fun t => G.iv (γ i t))) (fun i => mo_pair K G w l V hR (fun t => G.iv (γ i t)) (γ i)) hs2 n c c0
  rw [z2] at T
  have q : sm K (fun p : A × A => K.mul (AvgLoss.nu K G w l χ p) (pow K (w2 K w) (V2 K V) (prs l l) n (G.mu p.1 (G.iv (γ p 0)), G.mu p.2 (γ p 0)) (G.mu p.1 (G.iv (γ p (0 + n + 1))), G.mu p.2 (γ p (0 + n + 1))))) (prs l l) =
      sm K (fun p => K.mul (AvgLoss.nu K G w l χ p) (K.mul (pow K w V l n p.1 (G.mu p.1 (G.iv (G.mu (G.iv p.1) p.2)))) (pow K w V l n p.2 (G.mu p.2 (G.mu (G.iv p.1) p.2))))) (prs l l) :=
    sm_cg K _ _ (fun p => by rw [γ0 p, γT p, G.iv1, G.mu1, G.mu1, pow_two]) (prs l l)
  have q' : sm K (fun p : A × A => K.mul (AvgLoss.nu K G w l χ p) (pow K (w2 K w) (V2 K V) (prs l l) n (G.mu p.1 (γ p 0), G.mu p.2 (G.iv (γ p 0))) (G.mu p.1 (γ p (0 + n + 1)), G.mu p.2 (G.iv (γ p (0 + n + 1)))))) (prs l l) =
      sm K (fun p => K.mul (AvgLoss.nu K G w l χ p) (K.mul (pow K w V l n p.1 p.2) (pow K w V l n p.1 p.2))) (prs l l) :=
    sm_cg K _ _ (fun p => by
      rw [γ0 p, γT p, G.iv1, G.mu1, G.mu1, G.can, G.rev, pow_two]
      show K.mul (AvgLoss.nu K G w l χ p) (K.mul (pow K w V l n p.1 p.2) (pow K w V l n p.2 p.1)) = _
      rw [sn p.2 p.1]) (prs l l)
  have T' := O.le_trans _ _ _ T (O.add_le_add _ _ _ _ (TripleE.le_of_eq' K O _ _ q') (O.le_refl _))
  have j' := O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ q) j
  have Q0 : O.le K.zero (I K w l (fun g => K.mul (au K G w l χ g) (au K G w l (di K w l V n) g))) := I_nn K O w l w0 _ (fun g => O.mul_nonneg _ _
    (b' g) (I_nn K O w l w0 _ (fun u => O.mul_nonneg _ _ (PN _ _) (PN _ _))))
  generalize I K w l (fun g => K.mul (au K G w l χ g) (au K G w l (di K w l V n) g)) = Z at *
  have f2 := O.mul_nonneg _ _ Q0 (to_sub K O _ _ he)
  have f3 := O.mul_nonneg _ _ (nn_add K O _ _ c0 c0) (to_sub K O _ _ hD)
  have f4 := O.mul_nonneg _ _ (TwistGap.sq0 K O c) (to_sub K O _ _ j')
  refine of_cert K O _ _ _ (nn_add K O _ _ (nn_add K O _ _ f2 (nn_add K O _ _ f3 f4)) (to_sub K O _ _ T')) ?_
  generalize sm K (fun p => K.mul (AvgLoss.nu K G w l χ p) (kp K (w2 K w) (V2 K V) (prs l l) (δ p) 0 n p p)) (prs l l) = s1
  generalize sm K (fun p : A × A => K.mul (AvgLoss.nu K G w l χ p) (K.mul (pow K w V l n p.1 (G.mu p.1 (G.iv (G.mu (G.iv p.1) p.2)))) (pow K w V l n p.2 (G.mu p.2 (G.mu (G.iv p.1) p.2))))) (prs l l) = s2
  generalize sm K (fun p : A × A => K.mul (AvgLoss.nu K G w l χ p) (K.mul (pow K w V l n p.1 p.2) (pow K w V l n p.1 p.2))) (prs l l) = s4
  lib_ring

include S in
/-- **the loss with the average kept** -/
theorem keep (rt : Rt K O) (h1 : O.le K.zero K.one) (w0 : ∀ z, O.le K.zero (w z)) (V0 : ∀ x y, O.le K.zero (V x y))
    (e0 : ∀ u, O.le K.zero (ex u)) (tan : ∀ u, O.le (K.add K.one u) (ex u))
    (sn : ∀ x y, pow K w V l n x y = pow K w V l n y x)
    (pd : ∀ x y, O.le (K.mul (pow K w V l n x y) (pow K w V l n x y)) (K.mul (pow K w V l n x x) (pow K w V l n y y)))
    (χ0 : ∀ x, O.le K.zero (χ x)) (b2 : Li K G w l (fun x => K.mul (χ x) (χ x)))
    -- the functions for which the invariance is used
    (hR : ∀ n x y, Ri K G w l (fun z => K.mul (V x z) (pow K w V l n z y))) (U : Use K G w l χ (di K w l V n) r)
    (c1 : ∀ z, Ri K G w l (fun y => Hh K G w l V χ n y z)) (c2 : ∀ g, Li K G w l (fun z => Hh K G w l V χ n (G.mu g z) z))
    -- the paths and their costs
    (γ : A × A → Nat → A) (γ0 : ∀ p, γ p 0 = G.on) (γT : ∀ p : A × A, γ p (0 + n + 1) = G.mu (G.iv p.1) p.2)
    (δ : A × A → Nat → A × A → A × A → R) (δ0 : ∀ i t x y, O.le K.zero (δ i t x y))
    (hs2 : ∀ i t x y, O.le (K.mul (g K (V2 K V) ex (δ i) t x y) (g K (V2 K V) ex (δ i) t x y))
      (K.mul (V2 K V (G.mu x.1 (γ i t), G.mu x.2 (G.iv (γ i t))) (G.mu y.1 (γ i (t + 1)), G.mu y.2 (G.iv (γ i (t + 1)))))
        (V2 K V (G.mu x.1 (G.iv (γ i t)), G.mu x.2 (γ i t)) (G.mu y.1 (G.iv (γ i (t + 1))), G.mu y.2 (γ i (t + 1))))))
    (D J J' c e : R) (hJ : K.add J J = K.add K.one J') (c0 : O.le K.zero c) (ee : O.le K.zero e)
    (he : O.le (K.add e (K.mul (K.mul c c) J)) (K.mul (K.add c c) (K.add K.one (K.neg D))))
    (hc : O.le (I K w l (fun g => K.mul (au K G w l χ g) (au K G w l (di K w l V n) (G.mu g (G.mu g g))))) (K.mul J' (I K w l (fun g => K.mul (au K G w l χ g) (au K G w l (di K w l V n) g)))))
    (hD : O.le (sm K (fun p => K.mul (AvgLoss.nu K G w l χ p) (kp K (w2 K w) (V2 K V) (prs l l) (δ p) 0 n p p)) (prs l l)) (K.mul D (I K w l (fun g => K.mul (au K G w l χ g) (au K G w l (di K w l V n) g))))) :
    O.le (K.mul e (I K w l (fun g => K.mul (au K G w l χ g) (au K G w l (di K w l V n) g)))) (K.mul (I K w l (fun x => K.mul (χ x) (χ x))) (hs K w (pow K w V l n) l)) := by
  -- the squares
  have u : O.le (sm K (fun p : A × A => K.mul (AvgLoss.nu K G w l χ p) (K.mul (pow K w V l n p.1 p.2) (pow K w V l n p.1 p.2))) (prs l l)) (K.mul (I K w l (fun x => K.mul (χ x) (χ x))) (hs K w (pow K w V l n) l)) := by
    have m := sm_mo K O (fun p : A × A => K.mul (AvgLoss.nu K G w l χ p) (K.mul (pow K w V l n p.1 p.2) (pow K w V l n p.1 p.2)))
      (fun p => K.mul (I K w l (fun x => K.mul (χ x) (χ x))) (K.mul (w2 K w p) (K.mul (pow K w V l n p.1 p.2) (pow K w V l n p.1 p.2)))) (prs l l) (fun p _ =>
        of_cert K O _ _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ (w0 p.1) (w0 p.2)) (TwistGap.sq0 K O (pow K w V l n p.1 p.2)))
          (to_sub K O _ _ (au_pk K O G w l χ rt h1 w0 χ0 b2 (G.mu p.1 (G.iv p.2))))) (by
            show K.add (K.mul (I K w l (fun x => K.mul (χ x) (χ x))) _) (K.neg (K.mul (K.mul (K.mul (w p.1) (w p.2)) (au K G w l χ (G.mu p.1 (G.iv p.2)))) _)) = _
            unfold w2
            lib_ring))
    rw [sm_sc] at m
    have q3 : sm K (fun p : A × A => K.mul (w2 K w p) (K.mul (pow K w V l n p.1 p.2) (pow K w V l n p.1 p.2))) (prs l l) = hs K w (pow K w V l n) l := by
      rw [sm_prs]
      rfl
    rw [q3] at m
    exact m
  exact O.le_trans _ _ _ (mid K O G S w l V χ r ex n rt h1 w0 V0 e0 tan sn pd χ0 hR U c1 c2 γ γ0 γT δ δ0 hs2 D J J' c e hJ c0 ee he hc hD) u

end

section
open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec GaussSum CellLoss PathShift PathMean TwoLoop CellPair GroupMv PairCube CubeMono PolyInv SliceGp LinkInv PolyMap InvLoss PushPoly PolyLoss PosCube

variable (χ : Nat → Un ratR → Q)

theorem chn_pn (b : Nat) (h : ∀ i, Pd b (χ i)) : ∀ n i : Nat, PN b n (chn χ n i)
  | 0, _ => trivial
  | n + 1, i => ⟨fun y => pd_cg b _ _ (fun x => ratR.mul_comm (χ i x) (chn χ n (i + 1) y)) (pd_sc b (chn χ n (i + 1) y) (χ i) (h i)), fun x => pn_sc b n (χ i x) _ (chn_pn b h n (i + 1))⟩

/-- **n links** -/
theorem links (n a b : Nat) (w1 : Un ratR → Q) (l1 : List (Un ratR)) (w0 : ∀ u, ratO.le ratR.zero (w1 u))
    (hq : ∀ f, Pd (b + b + 0 + 12 * a) f → Ri ratR (unG ratR) w1 l1 f ∧ Li ratR (unG ratR) w1 l1 f)
    (V : Cf ratR n → Cf ratR n → Q) (hV : TK a n V) (V0 : ∀ x y, ratO.le ratR.zero (V x y))
    (hχ : ∀ i, Pd b (χ i)) (χ0 : ∀ i x, ratO.le ratR.zero (χ i x)) (cub : ∀ i, OneCub w1 l1 χ (b + b + 0 + 12 * a) i)
    (ex : Q → Q) (m : Nat) (e0 : ∀ u, ratO.le ratR.zero (ex u)) (tan : ∀ u, ratO.le (ratR.add ratR.one u) (ex u))
    (sn : ∀ x y, pow ratR (wn w1 n) V (ln l1 n) m x y = pow ratR (wn w1 n) V (ln l1 n) m y x)
    (pd : ∀ x y, ratO.le (ratR.mul (pow ratR (wn w1 n) V (ln l1 n) m x y) (pow ratR (wn w1 n) V (ln l1 n) m x y)) (ratR.mul (pow ratR (wn w1 n) V (ln l1 n) m x x) (pow ratR (wn w1 n) V (ln l1 n) m y y)))
    (γ : Cf ratR n × Cf ratR n → Nat → Cf ratR n) (γ0 : ∀ p, γ p 0 = (cfG ratR n).on) (γT : ∀ p, γ p (0 + m + 1) = (cfG ratR n).mu ((cfG ratR n).iv p.1) p.2)
    (δ : Cf ratR n × Cf ratR n → Nat → Cf ratR n × Cf ratR n → Cf ratR n × Cf ratR n → Q) (δ0 : ∀ i t x y, ratO.le ratR.zero (δ i t x y))
    (h : ∀ i t x y, ratO.le (ratR.mul (g ratR (V2 ratR V) ex (δ i) t x y) (g ratR (V2 ratR V) ex (δ i) t x y))
      (ratR.mul (V2 ratR V ((cfG ratR n).mu x.1 (γ i t), (cfG ratR n).mu x.2 ((cfG ratR n).iv (γ i t))) ((cfG ratR n).mu y.1 (γ i (t + 1)), (cfG ratR n).mu y.2 ((cfG ratR n).iv (γ i (t + 1)))))
        (V2 ratR V ((cfG ratR n).mu x.1 ((cfG ratR n).iv (γ i t)), (cfG ratR n).mu x.2 (γ i t)) ((cfG ratR n).mu y.1 ((cfG ratR n).iv (γ i (t + 1))), (cfG ratR n).mu y.2 (γ i (t + 1))))))
    (D : Q) (D1 : ratO.le D ratR.one)
    (hD : ratO.le (sm ratR (fun p => ratR.mul (AvgLoss.nu ratR (cfG ratR n) (wn w1 n) (ln l1 n) (chn χ n 0) p) (kp ratR (w2 ratR (wn w1 n)) (V2 ratR V) (prs (ln l1 n) (ln l1 n)) (δ p) 0 m p p)) (prs (ln l1 n) (ln l1 n)))
      (ratR.mul D (I ratR (wn w1 n) (ln l1 n) (fun g => ratR.mul (au ratR (cfG ratR n) (wn w1 n) (ln l1 n) (chn χ n 0) g) (au ratR (cfG ratR n) (wn w1 n) (ln l1 n) (di ratR (wn w1 n) (ln l1 n) V m) g))))) :
    ratO.le (ratR.mul (ratR.mul (ratR.add ratR.one (ratR.neg D)) (ratR.add ratR.one (ratR.neg D)))
        (I ratR (wn w1 n) (ln l1 n) (fun g => ratR.mul (au ratR (cfG ratR n) (wn w1 n) (ln l1 n) (chn χ n 0) g) (au ratR (cfG ratR n) (wn w1 n) (ln l1 n) (di ratR (wn w1 n) (ln l1 n) V m) g))))
      (ratR.mul (I ratR (wn w1 n) (ln l1 n) (fun x => ratR.mul (chn χ n 0 x) (chn χ n 0 x))) (hs ratR (wn w1 n) (pow ratR (wn w1 n) V (ln l1 n) m) (ln l1 n))) := by
  have H := conf w1 l1 (b + b + 0 + 12 * a) hq n
  obtain ⟨U, _, hR, c1, c2⟩ := all n (wn w1 n) (ln l1 n) a b 0 V hV (chn χ n 0) (chn_pn χ b hχ n 0) (fun _ _ => ratR.one) (fun _ => pn_c 0 _ n) (fun _ => pn_c 0 _ n) (b + b + 0 + 12 * a) (Nat.le_refl _) H m
  have d1 := to_sub ratR ratO _ _ D1
  refine keep ratR ratO (cfG ratR n) (asC n) (wn w1 n) (ln l1 n) V (chn χ n 0) (fun _ _ => ratR.one) ex m rtQ IntBox.one_nn' (wn_nn w1 w0 n) V0 e0 tan sn pd (chn_nn χ χ0 n 0) ((H _ (pn_le (b + b) _ (by lib_nat_le) n _ (pn_mu b b n _ _ (chn_pn χ b hχ n 0) (chn_pn χ b hχ n 0)))).2) hR U c1 c2
    γ γ0 γT δ δ0 h D ratR.one ratR.one (ratR.add ratR.one (ratR.neg D)) _ rfl d1 (ratO.mul_nonneg _ _ d1 d1) (TripleE.le_of_eq' ratR ratO _ _ (by lib_ring)) ?_ hD
  rw [ratR.one_mul]
  exact comp w1 l1 (a + a) (b + b + 0 + 12 * a) (by lib_nat_le) hq w0 χ cub n 0 _ (pn_dia n (wn w1 n) (ln l1 n) a V hV m)

end

end ConcLoss

#print axioms ConcLoss.au_pk
#print axioms ConcLoss.mid
#print axioms ConcLoss.keep
#print axioms ConcLoss.chn_pn
#print axioms ConcLoss.links
