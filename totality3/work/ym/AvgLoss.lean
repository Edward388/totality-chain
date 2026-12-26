/-
  ym/AvgLoss — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 27): the loss of the power of a kernel ex(ac(x,y)) on a
  group with an invariant weighted sum, with one cell averaged over its translates in place of a division into cells.
  χ is any function with values in [0,1], |χ| its sum, β its autocorrelation; d(x) = Vᵀ(x,x), a the autocorrelation of d, and
  Q = Σ_ω β(ω) a(ω).
    Cube     **open for the kernel of a slice**: Σ_ω β(ω) a(ω³) ≤ J' Q, a comparison on one copy of the group
    Curv     **open for the kernel of a slice**: the mean of the second difference over the pairs weighted by β(y z⁻¹) is at most D
    loss     **Cube and Curv give ex(−(D + J − 1)) (|χ| tr Vᵀ)² ≤ |χ| tr (Vᵀ)², 2 J = 1 + J'**; so the loss is at most ex(D + J − 1)/|χ|
  Compared with ym/CellPair the number of cells N is 1/|χ| exactly, and J' has the simple form Cube.
  Finite sums over an ordered commutative ring with Rt and an exponential function.  Lean 4 core only, no axioms.
-/
import ym.PairCube

namespace AvgLoss

open YMChain QBinom UVRec GaussSum CellLoss PathShift FlatStep PathMean TwoLoop CellPair GroupMv PairCube

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

section
variable {A : Type} (G : Gp A) (S : As G) (w : A → R) (l : List A) (ac : A → A → R) (ex : R → R) (n : Nat) (χ : A → R)

/-- the weight of a pair -/
def nu (p : A × A) : R := K.mul (w2 K w p) (au K G w l χ (G.mu p.1 (G.iv p.2)))
/-- the diagonal of the power -/
def dia (x : A) : R := pow K w (kr ac ex) l n x x
/-- the weighted sum of the pairs of closed paths -/
def Q : R := sm K (fun g => K.mul (w g) (K.mul (au K G w l χ g) (au K G w l (dia K w l ac ex n) g))) l

/-- **open**: the third power of the ratio -/
def Cube (J' : R) : Prop :=
  O.le (sm K (fun g => K.mul (w g) (K.mul (au K G w l χ g) (au K G w l (dia K w l ac ex n) (G.mu g (G.mu g g))))) l) (K.mul J' (Q K G w l ac ex n χ))

/-- **open**: the mean of the second difference along the paths γ -/
def Curv (γ : A × A → Nat → A) (D : R) : Prop :=
  O.le (sm K (fun p => K.mul (nu K G w l χ p) (kp K (w2 K w) (V2 K (kr ac ex)) (prs l l)
    (fun t x y => K.add (s2 K G ac (γ p t) (γ p (t + 1)) x.1 y.1) (s2 K G ac (γ p t) (γ p (t + 1)) x.2 y.2)) 0 n p p)) (prs l l)) (K.mul D (Q K G w l ac ex n χ))

theorem as_two (F : A → A → R) : sm K (fun p : A × A => K.mul (nu K G w l χ p) (F p.1 p.2)) (prs l l) =
    sm K (fun y => K.mul (w y) (sm K (fun z => K.mul (w z) (K.mul (au K G w l χ (G.mu y (G.iv z))) (F y z))) l)) l := by
  rw [sm_prs]
  refine sm_cg K _ _ (fun y => ?_) l
  rw [← sm_sc]
  refine sm_cg K _ _ (fun z => ?_) l
  show K.mul (K.mul (K.mul (w y) (w z)) (au K G w l χ (G.mu y (G.iv z)))) (F y z) = _
  lib_ring

include S in
/-- **the loss** -/
theorem loss (rt : Rt K O) (h1 : O.le K.zero K.one) (w0 : ∀ z, O.le K.zero (w z)) (W : O.le (sm K w l) K.one) (e0 : ∀ u, O.le K.zero (ex u)) (E : Ex K O ex)
    (tan : ∀ u, O.le (K.add K.one u) (ex u)) (e1 : ex K.zero = K.one)
    (hi : ∀ g (f : A → R), sm K (fun z => K.mul (w z) (f (G.mu z g))) l = sm K (fun z => K.mul (w z) (f z)) l)
    (hl : ∀ g (f : A → R), sm K (fun z => K.mul (w z) (f (G.mu g z))) l = sm K (fun z => K.mul (w z) (f z)) l)
    (sn : ∀ x y, pow K w (kr ac ex) l n x y = pow K w (kr ac ex) l n y x)
    (pd : ∀ x y, O.le (K.mul (pow K w (kr ac ex) l n x y) (pow K w (kr ac ex) l n x y)) (K.mul (pow K w (kr ac ex) l n x x) (pow K w (kr ac ex) l n y y)))
    (χ0 : ∀ x, O.le K.zero (χ x)) (χ1 : ∀ x, O.le (χ x) K.one)
    (γ : A × A → Nat → A) (γ0 : ∀ p, γ p 0 = G.on) (γT : ∀ p : A × A, γ p (0 + n + 1) = G.mu (G.iv p.1) p.2) (D J J' : R) (hJ : K.add J J = K.add K.one J')
    (hc : Cube K O G w l ac ex n χ J') (hD : Curv K O G w l ac ex n χ γ D) :
    O.le (K.mul (ex (K.neg (K.add D (K.add J (K.neg K.one))))) (K.mul (K.mul (sm K (fun x => K.mul (w x) (χ x)) l) (tr K w (pow K w (kr ac ex) l n) l)) (K.mul (sm K (fun x => K.mul (w x) (χ x)) l) (tr K w (pow K w (kr ac ex) l n) l))))
      (K.mul (sm K (fun x => K.mul (w x) (χ x)) l) (hs K w (pow K w (kr ac ex) l n) l)) := by
  have V0 : ∀ x y, O.le K.zero (kr ac ex x y) := fun x y => e0 _
  have PN := pow_nn K O w (kr ac ex) l w0 V0 n
  have b0 : ∀ g, O.le K.zero (au K G w l χ g) := fun g => sm_nn K O _ l (fun u _ => O.mul_nonneg _ _ (w0 u) (O.mul_nonneg _ _ (χ0 _) (χ0 _)))
  have ν0 : ∀ p, O.le K.zero (nu K G w l χ p) := fun p => O.mul_nonneg _ _ (O.mul_nonneg _ _ (w0 p.1) (w0 p.2)) (b0 _)
  let M := mv K O G w l ac ex n E hi γ γ0 γT
  have z : sm K (fun p : A × A => K.mul (nu K G w l χ p) (K.mul (pow K w (kr ac ex) l n p.1 p.1) (pow K w (kr ac ex) l n p.2 p.2))) (prs l l) = Q K G w l ac ex n χ := by
    rw [as_two K G w l χ (fun y z => K.mul (pow K w (kr ac ex) l n y y) (pow K w (kr ac ex) l n z z))]
    exact pair_same K G S w l hi (au K G w l χ) (dia K w l ac ex n)
  have z2 : sm K (fun p : A × A => K.mul (nu K G w l χ p) (pow K (w2 K w) (V2 K (kr ac ex)) (prs l l) n p p)) (prs l l) = Q K G w l ac ex n χ := by
    rw [← z]
    exact sm_cg K _ _ (fun p => by rw [pow_two]) (prs l l)
  -- the ends of the opposite move
  have c : sm K (fun p : A × A => K.mul (nu K G w l χ p) (K.mul (pow K w (kr ac ex) l n (M.m p) (M.m p)) (pow K w (kr ac ex) l n (M.m' p) (M.m' p)))) (prs l l) =
      sm K (fun g => K.mul (w g) (K.mul (au K G w l χ g) (au K G w l (dia K w l ac ex n) (G.mu g (G.mu g g))))) l := by
    have a := as_two K G w l χ (fun y z => K.mul (dia K w l ac ex n (G.mu y (G.iv (G.mu (G.iv y) z)))) (dia K w l ac ex n (G.mu z (G.mu (G.iv y) z))))
    exact a.trans (pair_cube K G S w l hi hl (au K G w l χ) (dia K w l ac ex n))
  have j := EndMove.diag K O (pow K w (kr ac ex) l n) (nu K G w l χ) M.m M.m' (prs l l) rt ν0 PN pd J J' hJ (by
    rw [c, z]
    exact hc)
  rw [z] at j
  have T := TwoSide.two_side K O (w2 K w) (V2 K (kr ac ex)) (prs l l) ex (fun p => O.mul_nonneg _ _ (w0 p.1) (w0 p.2)) (fun p q => O.mul_nonneg _ _ (V0 _ _) (V0 _ _)) e0 E tan e1
    (nu K G w l χ) (prs l l) (fun p => p) (fun p => p) M.kf M.kb M.d M.af M.ab ν0 M.ia M.ib M.hf M.hb M.hd n D J
    (by
      rw [z2]
      have q : sm K (fun p => K.mul (nu K G w l χ p) (pow K (w2 K w) (V2 K (kr ac ex)) (prs l l) n (M.ab p 0 p) (M.ab p (0 + n + 1) p))) (prs l l) =
          sm K (fun p => K.mul (nu K G w l χ p) (K.mul (pow K w (kr ac ex) l n p.1 (M.m p)) (pow K w (kr ac ex) l n p.2 (M.m' p)))) (prs l l) :=
        sm_cg K _ _ (fun p => by rw [M.bs p, M.bt p, pow_two]) (prs l l)
      rw [q]
      exact j)
    (by
      rw [z2]
      exact hD)
  rw [z2] at T
  -- the squares
  have u : O.le (sm K (fun p : A × A => K.mul (nu K G w l χ p) (pow K (w2 K w) (V2 K (kr ac ex)) (prs l l) n (M.af p 0 p) (M.af p (0 + n + 1) p))) (prs l l))
      (K.mul (sm K (fun x => K.mul (w x) (χ x)) l) (hs K w (pow K w (kr ac ex) l n) l)) := by
    have e : ∀ p : A × A, K.mul (nu K G w l χ p) (pow K (w2 K w) (V2 K (kr ac ex)) (prs l l) n (M.af p 0 p) (M.af p (0 + n + 1) p)) =
        K.mul (nu K G w l χ p) (K.mul (pow K w (kr ac ex) l n p.1 p.2) (pow K w (kr ac ex) l n p.1 p.2)) := fun p => by
      rw [M.es p, M.et p, pow_two]
      show K.mul (nu K G w l χ p) (K.mul (pow K w (kr ac ex) l n p.1 p.2) (pow K w (kr ac ex) l n p.2 p.1)) = _
      rw [sn p.2 p.1]
    rw [sm_cg K _ _ e (prs l l)]
    have m := sm_mo K O (fun p : A × A => K.mul (nu K G w l χ p) (K.mul (pow K w (kr ac ex) l n p.1 p.2) (pow K w (kr ac ex) l n p.1 p.2)))
      (fun p => K.mul (sm K (fun x => K.mul (w x) (χ x)) l) (K.mul (w2 K w p) (K.mul (pow K w (kr ac ex) l n p.1 p.2) (pow K w (kr ac ex) l n p.1 p.2)))) (prs l l) (fun p _ =>
        of_cert K O _ _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ (w0 p.1) (w0 p.2)) (TwistGap.sq0 K O (pow K w (kr ac ex) l n p.1 p.2)))
          (to_sub K O _ _ (au_le K O G w l w0 χ χ0 χ1 (G.mu p.1 (G.iv p.2))))) (by
            show K.add _ (K.neg (K.mul (K.mul (K.mul (w p.1) (w p.2)) (au K G w l χ (G.mu p.1 (G.iv p.2)))) _)) = _
            unfold w2
            lib_ring))
    rw [sm_sc] at m
    have q : sm K (fun p : A × A => K.mul (w2 K w p) (K.mul (pow K w (kr ac ex) l n p.1 p.2) (pow K w (kr ac ex) l n p.1 p.2))) (prs l l) = hs K w (pow K w (kr ac ex) l n) l := by
      rw [sm_prs]
      rfl
    rw [q] at m
    exact m
  have a := avg K O G S w l hi hl rt h1 w0 W χ (dia K w l ac ex n) χ0 (fun x => PN x x)
  have a' : O.le (K.mul (K.mul (sm K (fun x => K.mul (w x) (χ x)) l) (tr K w (pow K w (kr ac ex) l n) l)) (K.mul (sm K (fun x => K.mul (w x) (χ x)) l) (tr K w (pow K w (kr ac ex) l n) l))) (Q K G w l ac ex n χ) := a
  exact O.le_trans _ _ _ (of_cert K O _ _ _ (O.mul_nonneg _ _ (e0 (K.neg (K.add D (K.add J (K.neg K.one))))) (to_sub K O _ _ a')) (by lib_ring)) (O.le_trans _ _ _ T u)

end

end AvgLoss

#print axioms AvgLoss.as_two
#print axioms AvgLoss.loss
