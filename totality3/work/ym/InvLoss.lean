/-
  ym/InvLoss — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 30c-2): the loss of the power of a kernel V on a group, with
  the invariance of the weighted sum assumed only for the functions to which it is applied and without an exponential function.
  ym/AvgLoss needs the invariance for every function and an exact law ex(x + y) = ex(x) ex(y); neither holds for finite sums on SU(2) with
  rational numbers.  Here ex is any function with ex ≥ 0 and 1 + u ≤ ex(u), and the only property of the kernel is
        (ex(−δ) V(x,y))² ≤ V(a x, a y) V(b x, b y)
  for the two opposite moves a, b of a step, with a cost δ ≥ 0.
    low       the power of the kernels ex(−δ) V is at least pow − kp, kp the cost summed along the paths
    sq        its square is at most the product of the powers between the moved ends
    two       2 c (Σ ν pow − Σ ν kp) ≤ Σ ν pow(a,a) + c² Σ ν pow(b,b) for every c ≥ 0
    mo_pair   the moves of a pair by right multiplication keep the powers
    cubed     Σ_y Σ_z H(y,z) = Σ_g Σ_u H(g (g u), g u)
    avg       (|χ| Σ d)² ≤ Σ_ω β(ω) a(ω)
    loss      **if the mean cost is at most D and Σ β(ω) a(ω³) ≤ J' Σ β(ω) a(ω), 2 J = 1 + J', then
              e (|χ| tr Vᵀ)² ≤ |χ| tr (Vᵀ)² for every 0 ≤ e ≤ 2 c (1 − D) − c² J**
  D and J' are not bounded here for the kernel of a lattice slice.
  Finite sums over an ordered commutative ring with Rt.  Lean 4 core only, no axioms.
-/
import ym.PolyInv
import ym.PushProd
import ym.TripleE

namespace InvLoss

open YMChain QBinom UVRec GaussSum CellLoss PathShift PathMean TwoLoop CellPair GroupMv PairCube CubeMono PolyInv

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem stp (p k q e d : R) (p0 : O.le K.zero p) (k0 : O.le K.zero k) (q0 : O.le K.zero q) (e0 : O.le K.zero e) (d0 : O.le K.zero d)
    (h : O.le (K.add K.one (K.neg d)) e) (i : O.le (K.add p (K.neg k)) q) : O.le (K.add p (K.neg (K.add (K.mul d p) k))) (K.mul e q) := by
  cases O.le_total d K.one with
  | inl a =>
    exact of_cert K O _ _ _ (nn_add K O _ _ (nn_add K O _ _ (O.mul_nonneg _ _ (to_sub K O _ _ h) q0) (O.mul_nonneg _ _ (to_sub K O _ _ a) (to_sub K O _ _ i))) (O.mul_nonneg _ _ d0 k0)) (by lib_ring)
  | inr a =>
    exact of_cert K O _ _ _ (nn_add K O _ _ (nn_add K O _ _ (O.mul_nonneg _ _ e0 q0) (O.mul_nonneg _ _ p0 (to_sub K O _ _ a))) k0) (by lib_ring)

theorem amg (rt : Rt K O) (c g p q : R) (p0 : O.le K.zero p) (q0 : O.le K.zero q) (h : O.le (K.mul g g) (K.mul p q)) :
    O.le (K.mul (K.add c c) g) (K.add p (K.mul (K.mul c c) q)) := by
  have cc := TwistGap.sq0 K O c
  refine rt _ _ (nn_add K O _ _ p0 (O.mul_nonneg _ _ cc q0)) ?_
  have m := O.mul_nonneg _ _ cc (to_sub K O _ _ h)
  have m2 := nn_add K O _ _ m m
  exact of_cert K O _ _ _ (nn_add K O _ _ (TwistGap.sq0 K O (K.add p (K.neg (K.mul (K.mul c c) q)))) (nn_add K O _ _ m2 m2)) (by lib_ring)

section
variable {A : Type} (w : A → R) (V : A → A → R) (l : List A) (ex : R → R) (k : Nat → A → A → R)
variable (w0 : ∀ z, O.le K.zero (w z)) (V0 : ∀ x y, O.le K.zero (V x y)) (e0 : ∀ u, O.le K.zero (ex u)) (tan : ∀ u, O.le (K.add K.one u) (ex u)) (k0 : ∀ t x y, O.le K.zero (k t x y))

include w0 V0 k0 in
theorem kp_nn : ∀ n t x y, O.le K.zero (kp K w V l k t n x y)
  | 0, t, x, y => O.mul_nonneg _ _ (k0 t x y) (V0 x y)
  | n + 1, t, x, y => sm_nn K O _ l (fun z _ => O.mul_nonneg _ _ (w0 z) (O.mul_nonneg _ _ (V0 x z)
      (nn_add K O _ _ (O.mul_nonneg _ _ (k0 t x z) (pow_nn K O w V l w0 V0 n z y)) (kp_nn n (t + 1) z y))))

include w0 V0 e0 tan k0 in
/-- **the power with cost from below** -/
theorem low : ∀ n t x y, O.le (K.add (pow K w V l n x y) (K.neg (kp K w V l k t n x y))) (gp K w V l ex k t n x y)
  | 0, t, x, y => by
    refine of_cert K O _ _ _ (O.mul_nonneg _ _ (V0 x y) (to_sub K O _ _ (tan (K.neg (k t x y))))) ?_
    show K.add (K.mul (ex (K.neg (k t x y))) (V x y)) (K.neg (K.add (V x y) (K.neg (K.mul (k t x y) (V x y))))) = _
    generalize ex (K.neg (k t x y)) = q
    lib_ring
  | n + 1, t, x, y => by
    have r := sm_mo K O (fun z => K.add (K.mul (w z) (K.mul (V x z) (pow K w V l n z y)))
        (K.mul (K.neg K.one) (K.mul (w z) (K.mul (V x z) (K.add (K.mul (k t x z) (pow K w V l n z y)) (kp K w V l k (t + 1) n z y))))))
      (fun z => K.mul (w z) (K.mul (g K V ex k t x z) (gp K w V l ex k (t + 1) n z y))) l (fun z _ => by
        have i := stp K O _ _ _ _ _ (pow_nn K O w V l w0 V0 n z y) (kp_nn K O w V l k w0 V0 k0 n (t + 1) z y) (gp_nn K O w V l ex k w0 V0 e0 n (t + 1) z y) (e0 (K.neg (k t x z)))
          (k0 t x z) (tan (K.neg (k t x z))) (low n (t + 1) z y)
        refine of_cert K O _ _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ (w0 z) (V0 x z)) (to_sub K O _ _ i)) ?_
        unfold g
        generalize ex (K.neg (k t x z)) = p
        generalize gp K w V l ex k (t + 1) n z y = u
        generalize kp K w V l k (t + 1) n z y = v
        generalize pow K w V l n z y = f
        lib_ring)
    rw [sm_ad, sm_sc] at r
    have j : K.add (pow K w V l (n + 1) x y) (K.neg (kp K w V l k t (n + 1) x y)) = K.add (pow K w V l (n + 1) x y) (K.mul (K.neg K.one) (kp K w V l k t (n + 1) x y)) := by
      generalize pow K w V l (n + 1) x y = f
      generalize kp K w V l k t (n + 1) x y = v
      lib_ring
    rw [j]
    exact r

/-- the moves a keep the powers -/
def Mo (a : Nat → A → A) : Prop := ∀ t n x y, sm K (fun z => K.mul (w z) (K.mul (V (a t x) (a (t + 1) z)) (pow K w V l n (a (t + 1) z) y))) l = pow K w V l (n + 1) (a t x) y

include w0 V0 e0 in
/-- **the square of the power with cost** -/
theorem sq (rt : Rt K O) (h1 : O.le K.zero K.one) (a b : Nat → A → A) (ia : Mo K w V l a) (ib : Mo K w V l b)
    (h : ∀ t x y, O.le (K.mul (g K V ex k t x y) (g K V ex k t x y)) (K.mul (V (a t x) (a (t + 1) y)) (V (b t x) (b (t + 1) y)))) : ∀ n t x y,
    O.le (K.mul (gp K w V l ex k t n x y) (gp K w V l ex k t n x y))
      (K.mul (pow K w V l n (a t x) (a (t + n + 1) y)) (pow K w V l n (b t x) (b (t + n + 1) y)))
  | 0, t, x, y => h t x y
  | n + 1, t, x, y => by
    have j : t + (n + 1) + 1 = t + 1 + n + 1 := by lib_nat
    rw [j]
    rw [← ia t n x (a (t + 1 + n + 1) y), ← ib t n x (b (t + 1 + n + 1) y)]
    have P := pow_nn K O w V l w0 V0 n
    have c := cs_ab K O rt K.one h1 (fun z => K.mul (w z) (K.mul (g K V ex k t x z) (gp K w V l ex k (t + 1) n z y)))
      (fun z => K.mul (w z) (K.mul (V (a t x) (a (t + 1) z)) (pow K w V l n (a (t + 1) z) (a (t + 1 + n + 1) y))))
      (fun z => K.mul (w z) (K.mul (V (b t x) (b (t + 1) z)) (pow K w V l n (b (t + 1) z) (b (t + 1 + n + 1) y))))
      (fun z => O.mul_nonneg _ _ (w0 z) (O.mul_nonneg _ _ (g_nn K O V ex k V0 e0 t x z) (gp_nn K O w V l ex k w0 V0 e0 n (t + 1) z y)))
      (fun z => O.mul_nonneg _ _ (w0 z) (O.mul_nonneg _ _ (V0 _ _) (P _ _))) (fun z => O.mul_nonneg _ _ (w0 z) (O.mul_nonneg _ _ (V0 _ _) (P _ _)))
      (fun z => by
        have s := h t x z
        have i := sq rt h1 a b ia ib h n (t + 1) z y
        have p1 := O.mul_nonneg _ _ (V0 (a t x) (a (t + 1) z)) (V0 (b t x) (b (t + 1) z))
        have p2 := TwistGap.sq0 K O (gp K w V l ex k (t + 1) n z y)
        show O.le (K.mul K.one (K.mul (K.mul (w z) (K.mul (g K V ex k t x z) (gp K w V l ex k (t + 1) n z y))) (K.mul (w z) (K.mul (g K V ex k t x z) (gp K w V l ex k (t + 1) n z y)))))
          (K.mul (K.mul (w z) (K.mul (V (a t x) (a (t + 1) z)) (pow K w V l n (a (t + 1) z) (a (t + 1 + n + 1) y))))
            (K.mul (w z) (K.mul (V (b t x) (b (t + 1) z)) (pow K w V l n (b (t + 1) z) (b (t + 1 + n + 1) y)))))
        generalize gp K w V l ex k (t + 1) n z y = m at i p2 ⊢
        generalize pow K w V l n (a (t + 1) z) (a (t + 1 + n + 1) y) = ma at i ⊢
        generalize pow K w V l n (b (t + 1) z) (b (t + 1 + n + 1) y) = mb at i ⊢
        generalize V (a t x) (a (t + 1) z) = va at s p1 ⊢
        generalize V (b t x) (b (t + 1) z) = vb at s p1 ⊢
        refine of_cert K O _ _ _ (O.mul_nonneg _ _ (TwistGap.sq0 K O (w z)) (nn_add K O _ _ (O.mul_nonneg _ _ p1 (to_sub K O _ _ i)) (O.mul_nonneg _ _ (to_sub K O _ _ s) p2))) ?_
        generalize g K V ex k t x z = v
        generalize w z = u
        lib_ring) l
    rw [K.one_mul] at c
    exact c

variable {I : Type} (ν : I → R) (L : List I) (X Y : I → A) (d : I → Nat → A → A → R) (af ab : I → Nat → A → A)

include w0 V0 e0 tan in
/-- **the first order is removed** -/
theorem two (rt : Rt K O) (h1 : O.le K.zero K.one) (n0 : ∀ i, O.le K.zero (ν i)) (d0 : ∀ i t x y, O.le K.zero (d i t x y))
    (ia : ∀ i, Mo K w V l (af i)) (ib : ∀ i, Mo K w V l (ab i))
    (h : ∀ i t x y, O.le (K.mul (g K V ex (d i) t x y) (g K V ex (d i) t x y)) (K.mul (V (af i t x) (af i (t + 1) y)) (V (ab i t x) (ab i (t + 1) y)))) (n : Nat) (c : R) (c0 : O.le K.zero c) :
    O.le (K.add (K.mul (K.add c c) (sm K (fun i => K.mul (ν i) (pow K w V l n (X i) (Y i))) L)) (K.mul (K.neg (K.add c c)) (sm K (fun i => K.mul (ν i) (kp K w V l (d i) 0 n (X i) (Y i))) L)))
      (K.add (sm K (fun i => K.mul (ν i) (pow K w V l n (af i 0 (X i)) (af i (0 + n + 1) (Y i)))) L)
        (K.mul (K.mul c c) (sm K (fun i => K.mul (ν i) (pow K w V l n (ab i 0 (X i)) (ab i (0 + n + 1) (Y i)))) L))) := by
  have P := pow_nn K O w V l w0 V0 n
  rw [← sm_sc, ← sm_sc, ← sm_ad, ← sm_sc, ← sm_ad]
  refine sm_mo K O _ _ L (fun i _ => ?_)
  have a := low K O w V l ex (d i) w0 V0 e0 tan (d0 i) n 0 (X i) (Y i)
  have b := amg K O rt c _ _ _ (P _ _) (P _ _) (sq K O w V l ex (d i) w0 V0 e0 rt h1 (af i) (ab i) (ia i) (ib i) (h i) n 0 (X i) (Y i))
  refine of_cert K O _ _ _ (O.mul_nonneg _ _ (n0 i) (nn_add K O _ _ (to_sub K O _ _ b) (O.mul_nonneg _ _ (nn_add K O _ _ c0 c0) (to_sub K O _ _ a)))) ?_
  generalize pow K w V l n (af i 0 (X i)) (af i (0 + n + 1) (Y i)) = p1
  generalize pow K w V l n (ab i 0 (X i)) (ab i (0 + n + 1) (Y i)) = p2
  generalize pow K w V l n (X i) (Y i) = p3
  generalize kp K w V l (d i) 0 n (X i) (Y i) = p4
  generalize gp K w V l ex (d i) 0 n (X i) (Y i) = p5
  lib_ring

end

section
variable {A : Type} (G : Gp A) (S : As G) (w : A → R) (l : List A) (V : A → A → R)

/-- a sum over pairs of a product -/
theorem pr_fg (f h : A → R) : sm K (fun p : A × A => K.mul (w2 K w p) (K.mul (f p.1) (h p.2))) (prs l l) = K.mul (I K w l f) (I K w l h) := by
  rw [sm_prs, ← PushProd.I_fg K w l w l f h]
  refine sm_cg K _ _ (fun x => ?_) l
  show _ = K.mul (w x) (sm K (fun y => K.mul (w y) (K.mul (f x) (h y))) l)
  rw [← sm_sc]
  refine sm_cg K _ _ (fun y => ?_) l
  show K.mul (K.mul (w x) (w y)) (K.mul (f x) (h y)) = _
  lib_ring

/-- **the moves of a pair by right multiplication** -/
theorem mo_pair (hR : ∀ n x y, Ri K G w l (fun z => K.mul (V x z) (pow K w V l n z y))) (a b : Nat → A) :
    Mo K (w2 K w) (V2 K V) (prs l l) (fun t p => (G.mu p.1 (a t), G.mu p.2 (b t))) := fun t n x y => by
  rw [pow_two]
  have e1 : pow K w V l (n + 1) (G.mu x.1 (a t)) y.1 = I K w l (fun z => K.mul (V (G.mu x.1 (a t)) (G.mu z (a (t + 1)))) (pow K w V l n (G.mu z (a (t + 1))) y.1)) := (hR n _ y.1 (a (t + 1))).symm
  have e2 : pow K w V l (n + 1) (G.mu x.2 (b t)) y.2 = I K w l (fun z => K.mul (V (G.mu x.2 (b t)) (G.mu z (b (t + 1)))) (pow K w V l n (G.mu z (b (t + 1))) y.2)) := (hR n _ y.2 (b (t + 1))).symm
  show _ = K.mul (pow K w V l (n + 1) (G.mu x.1 (a t)) y.1) (pow K w V l (n + 1) (G.mu x.2 (b t)) y.2)
  rw [e1, e2, ← pr_fg]
  refine sm_cg K _ _ (fun p => ?_) (prs l l)
  refine congrArg (K.mul (w2 K w p)) ?_
  rw [pow_two]
  show K.mul (K.mul (V (G.mu x.1 (a t)) (G.mu p.1 (a (t + 1)))) (V (G.mu x.2 (b t)) (G.mu p.2 (b (t + 1))))) (K.mul (pow K w V l n (G.mu p.1 (a (t + 1))) y.1) (pow K w V l n (G.mu p.2 (b (t + 1))) y.2)) = _
  lib_ring

/-- **the change of variables** -/
theorem cubed (H : A → A → R) (c1 : ∀ z, Ri K G w l (fun y => H y z)) (c2 : ∀ g, Li K G w l (fun z => H (G.mu g z) z)) :
    I K w l (fun y => I K w l (fun z => H y z)) = I K w l (fun g => I K w l (fun u => H (G.mu g (G.mu g u)) (G.mu g u))) := by
  rw [I_sw K w l H, I_cg K w l _ _ (fun z => (c1 z z).symm), I_sw K w l (fun z g => H (G.mu g z) z)]
  exact I_cg K w l _ _ (fun g => (c2 g g).symm)

variable (χ d : A → R) (r : A → A → R)

include S in
/-- **the mean over the translates of one cell** -/
theorem avg (U : Use K G w l χ d r) (b0 : Li K G w l χ) (rt : Rt K O) (h1 : O.le K.zero K.one) (w0 : ∀ z, O.le K.zero (w z)) (W : O.le (sm K w l) K.one)
    (χ0 : ∀ x, O.le K.zero (χ x)) (d0 : ∀ x, O.le K.zero (d x)) :
    O.le (K.mul (K.mul (I K w l χ) (I K w l d)) (K.mul (I K w l χ) (I K w l d))) (I K w l (fun g => K.mul (au K G w l χ g) (au K G w l d g))) := by
  have s0 : ∀ x, O.le K.zero (tl K G w l χ d x) := fun x => I_nn K O w l w0 _ (fun y => O.mul_nonneg _ _ (d0 y) (χ0 _))
  have CS := cs_ab K O rt K.one h1 (fun x => K.mul (w x) (tl K G w l χ d x)) w (fun x => K.mul (w x) (K.mul (tl K G w l χ d x) (tl K G w l χ d x)))
    (fun x => O.mul_nonneg _ _ (w0 x) (s0 x)) w0 (fun x => O.mul_nonneg _ _ (w0 x) (TwistGap.sq0 K O _))
    (fun x => of_cert K O _ _ _ (O.le_refl K.zero) (by lib_ring)) l
  rw [K.one_mul] at CS
  have e1 : sm K (fun x => K.mul (w x) (tl K G w l χ d x)) l = K.mul (I K w l χ) (I K w l d) := by
    refine Eq.trans (I_sw K w l (fun x y => K.mul (d y) (χ (G.mu y x)))) ?_
    refine Eq.trans (I_cg K w l _ (fun y => K.mul (I K w l χ) (d y)) (fun y => ?_)) (I_c K w l _ _)
    rw [I_c, b0 y, K.mul_comm]
  have e2 : sm K (fun x => K.mul (w x) (K.mul (tl K G w l χ d x) (tl K G w l χ d x))) l = I K w l (fun g => K.mul (au K G w l χ g) (au K G w l d g)) := (form1 K G S w l χ d r U).symm
  rw [e1, e2] at CS
  have n0 : O.le K.zero (I K w l (fun g => K.mul (au K G w l χ g) (au K G w l d g))) := I_nn K O w l w0 _ (fun g => O.mul_nonneg _ _
    (I_nn K O w l w0 _ (fun u => O.mul_nonneg _ _ (χ0 _) (χ0 _))) (I_nn K O w l w0 _ (fun u => O.mul_nonneg _ _ (d0 _) (d0 _))))
  refine O.le_trans _ _ _ CS ?_
  exact of_cert K O _ _ _ (O.mul_nonneg _ _ n0 (to_sub K O _ _ W)) (by lib_ring)

variable (ex : R → R) (n : Nat)

/-- the diagonal of the power -/
def di (x : A) : R := pow K w V l n x x

/-- the pairs with both ends moved -/
def Hh (y z : A) : R := K.mul (au K G w l χ (G.mu y (G.iv z))) (K.mul (di K w l V n (G.mu y (G.iv (G.mu (G.iv y) z)))) (di K w l V n (G.mu z (G.mu (G.iv y) z))))

include S in
/-- **the loss** -/
theorem loss (rt : Rt K O) (h1 : O.le K.zero K.one) (w0 : ∀ z, O.le K.zero (w z)) (W : O.le (sm K w l) K.one) (V0 : ∀ x y, O.le K.zero (V x y))
    (e0 : ∀ u, O.le K.zero (ex u)) (tan : ∀ u, O.le (K.add K.one u) (ex u))
    (sn : ∀ x y, pow K w V l n x y = pow K w V l n y x)
    (pd : ∀ x y, O.le (K.mul (pow K w V l n x y) (pow K w V l n x y)) (K.mul (pow K w V l n x x) (pow K w V l n y y)))
    (χ0 : ∀ x, O.le K.zero (χ x)) (χ1 : ∀ x, O.le (χ x) K.one)
    -- the functions for which the invariance is used
    (hR : ∀ n x y, Ri K G w l (fun z => K.mul (V x z) (pow K w V l n z y))) (U : Use K G w l χ (di K w l V n) r) (b0 : Li K G w l χ)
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
    O.le (K.mul e (K.mul (K.mul (I K w l χ) (tr K w (pow K w V l n) l)) (K.mul (I K w l χ) (tr K w (pow K w V l n) l)))) (K.mul (I K w l χ) (hs K w (pow K w V l n) l)) := by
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
  -- the squares
  have u : O.le (sm K (fun p : A × A => K.mul (AvgLoss.nu K G w l χ p) (K.mul (pow K w V l n p.1 p.2) (pow K w V l n p.1 p.2))) (prs l l)) (K.mul (I K w l χ) (hs K w (pow K w V l n) l)) := by
    have m := sm_mo K O (fun p : A × A => K.mul (AvgLoss.nu K G w l χ p) (K.mul (pow K w V l n p.1 p.2) (pow K w V l n p.1 p.2)))
      (fun p => K.mul (I K w l χ) (K.mul (w2 K w p) (K.mul (pow K w V l n p.1 p.2) (pow K w V l n p.1 p.2)))) (prs l l) (fun p _ =>
        of_cert K O _ _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ (w0 p.1) (w0 p.2)) (TwistGap.sq0 K O (pow K w V l n p.1 p.2)))
          (to_sub K O _ _ (au_le K O G w l w0 χ χ0 χ1 (G.mu p.1 (G.iv p.2))))) (by
            show K.add (K.mul (sm K (fun x => K.mul (w x) (χ x)) l) _) (K.neg (K.mul (K.mul (K.mul (w p.1) (w p.2)) (au K G w l χ (G.mu p.1 (G.iv p.2)))) _)) = _
            unfold w2
            lib_ring))
    rw [sm_sc] at m
    have q3 : sm K (fun p : A × A => K.mul (w2 K w p) (K.mul (pow K w V l n p.1 p.2) (pow K w V l n p.1 p.2))) (prs l l) = hs K w (pow K w V l n) l := by
      rw [sm_prs]
      rfl
    rw [q3] at m
    exact m
  have a := avg K O G S w l χ (di K w l V n) r U b0 rt h1 w0 W χ0 (fun x => PN x x)
  have a' : O.le (K.mul (K.mul (I K w l χ) (tr K w (pow K w V l n) l)) (K.mul (I K w l χ) (tr K w (pow K w V l n) l))) (I K w l (fun g => K.mul (au K G w l χ g) (au K G w l (di K w l V n) g))) := a
  have T' := O.le_trans _ _ _ T (O.add_le_add _ _ _ _ (O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ q') u) (O.le_refl _))
  have j' := O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ q) j
  have Q0 : O.le K.zero (I K w l (fun g => K.mul (au K G w l χ g) (au K G w l (di K w l V n) g))) := O.le_trans _ _ _ (TwistGap.sq0 K O _) a'
  generalize I K w l (fun g => K.mul (au K G w l χ g) (au K G w l (di K w l V n) g)) = Z at *
  have f1 := O.mul_nonneg _ _ ee (to_sub K O _ _ a')
  have f2 := O.mul_nonneg _ _ Q0 (to_sub K O _ _ he)
  have f3 := O.mul_nonneg _ _ (nn_add K O _ _ c0 c0) (to_sub K O _ _ hD)
  have f4 := O.mul_nonneg _ _ (TwistGap.sq0 K O c) (to_sub K O _ _ j')
  refine of_cert K O _ _ _ (nn_add K O _ _ (nn_add K O _ _ (nn_add K O _ _ f1 f2) (nn_add K O _ _ f3 f4)) (to_sub K O _ _ T')) ?_
  generalize sm K (fun p => K.mul (AvgLoss.nu K G w l χ p) (kp K (w2 K w) (V2 K V) (prs l l) (δ p) 0 n p p)) (prs l l) = s1
  generalize sm K _ (prs l l) = s2
  generalize tr K w (pow K w V l n) l = s3
  generalize hs K w (pow K w V l n) l = s4
  generalize I K w l χ = s5
  lib_ring

end

end InvLoss

#print axioms InvLoss.stp
#print axioms InvLoss.amg
#print axioms InvLoss.kp_nn
#print axioms InvLoss.low
#print axioms InvLoss.sq
#print axioms InvLoss.two
#print axioms InvLoss.pr_fg
#print axioms InvLoss.mo_pair
#print axioms InvLoss.cubed
#print axioms InvLoss.avg
#print axioms InvLoss.loss
