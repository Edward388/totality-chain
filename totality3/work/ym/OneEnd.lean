/-
  ym/OneEnd — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 25): the loss from closed paths of which one end is moved,
  with the mean of the second difference over the loops AND over the displacements; no comparison of weights is left.
  The kernel is ex(ac(x,y)) on a group with an invariant weighted sum (ym/GroupMv).  For a displacement h let γ_t be any path in the group
  from 1 to h; the closed paths c → c are moved by γ_t to paths c → c h, in the opposite direction to paths c → c h⁻¹.
    jone      Σ_c w_c Vᵀ(c, c h⁻¹) ≤ Σ_c w_c Vᵀ(c,c): the number J of ym/TwoSide is 1, by positivity and invariance
    loss      **if the mean over h in H and over the loops of the second difference is at most D, then
              (ex(−D) |H| Z)² ≤ |H| tr (Vᵀ)²**, Z = tr Vᵀ, |H| the weight of H; so the loss is at most ex(2 D) / |H|
  Differences to ym/LoopMean: the mean is also over h; and to ym/CellPair: the ends are not cubed, J' does not occur.
  Limit of this form: H must have the full dimension.  In a direction with a restoring force a displacement of size 1 costs of order β and
  one of size β^(−1/2) makes |H| small, so with many such directions the bound is exponential in their number (an estimate, not proved
  here); it is meant for the few flat directions, the others needing the pairs of ym/CellPair.
  A bound of D for the kernel of a lattice slice is not proved here.
  Finite sums over an ordered commutative ring with Rt and an exponential function.  Lean 4 core only, no axioms.
-/
import ym.ExpanSum

namespace OneEnd

open YMChain QBinom UVRec GaussSum CellLoss PathShift FlatStep PathMean TwoLoop GroupMv

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem am1 (rt : Rt K O) (a p q : R) (p0 : O.le K.zero p) (q0 : O.le K.zero q) (h : O.le (K.mul a a) (K.mul p q)) : O.le (K.add a a) (K.add p q) := by
  refine rt _ _ (nn_add K O _ _ p0 q0) ?_
  have m := to_sub K O _ _ h
  have m2 := nn_add K O _ _ m m
  refine of_cert K O _ _ _ (nn_add K O _ _ (TwistGap.sq0 K O (K.add p (K.neg q))) (nn_add K O _ _ m2 m2)) ?_
  lib_ring

section
variable {A : Type} (G : Gp A) (w : A → R) (l : List A) (ac : A → A → R) (ex : R → R) (n : Nat)

/-- **the opposite move does not increase the sum** -/
theorem jone (rt : Rt K O) (w0 : ∀ z, O.le K.zero (w z)) (V : A → A → R) (V0 : ∀ x y, O.le K.zero (V x y)) (pd : ∀ x y, O.le (K.mul (V x y) (V x y)) (K.mul (V x x) (V y y)))
    (hi : ∀ g (f : A → R), sm K (fun z => K.mul (w z) (f (G.mu z g))) l = sm K (fun z => K.mul (w z) (f z)) l) (h : A) :
    O.le (sm K (fun c => K.mul (w c) (V c (G.mu c h))) l) (sm K (fun c => K.mul (w c) (V c c)) l) := by
  refine CurlMove.half K O _ _ ?_
  have t := sm_mo K O (fun c => K.add (K.mul (w c) (V c (G.mu c h))) (K.mul (w c) (V c (G.mu c h)))) (fun c => K.add (K.mul (w c) (V c c)) (K.mul (w c) (V (G.mu c h) (G.mu c h)))) l (fun c _ =>
    of_cert K O _ _ _ (O.mul_nonneg _ _ (w0 c) (to_sub K O _ _ (am1 K O rt _ _ _ (V0 _ _) (V0 _ _) (pd c (G.mu c h))))) (by lib_ring))
  rw [sm_ad, sm_ad, hi h (fun c => V c c)] at t
  exact t

/-- the sum over the points and the displacements -/
theorem two_sum (H : List A) (v : A → R) (f : A → A → R) :
    sm K (fun p : A × A => K.mul (K.mul (w p.1) (v p.2)) (f p.1 p.2)) (prs H l) = sm K (fun h => K.mul (v h) (sm K (fun c => K.mul (w c) (f c h)) l)) H := by
  rw [sm_prs, LoopMean.sw]
  refine sm_cg K _ _ (fun h => ?_) H
  rw [← sm_sc]
  refine sm_cg K _ _ (fun c => ?_) l
  show K.mul (K.mul (w c) (v h)) (f c h) = _
  lib_ring

/-- **the loss** -/
theorem loss (rt : Rt K O) (h1 : O.le K.zero K.one) (w0 : ∀ z, O.le K.zero (w z)) (W : O.le (sm K w l) K.one) (e0 : ∀ u, O.le K.zero (ex u)) (E : Ex K O ex)
    (tan : ∀ u, O.le (K.add K.one u) (ex u)) (e1 : ex K.zero = K.one)
    (hi : ∀ g (f : A → R), sm K (fun z => K.mul (w z) (f (G.mu z g))) l = sm K (fun z => K.mul (w z) (f z)) l)
    (pd : ∀ x y, O.le (K.mul (pow K w (kr ac ex) l n x y) (pow K w (kr ac ex) l n x y)) (K.mul (pow K w (kr ac ex) l n x x) (pow K w (kr ac ex) l n y y)))
    (H : List A) (v : A → R) (v0 : ∀ h, O.le K.zero (v h))
    (bp : ∀ x (f : A → R), (∀ y, O.le K.zero (f y)) → O.le (sm K (fun h => K.mul (v h) (f (G.mu x h))) H) (sm K (fun y => K.mul (w y) (f y)) l))
    (γ : A → Nat → A) (γ0 : ∀ h, γ h 0 = G.on) (γT : ∀ h, γ h (0 + n + 1) = h) (D : R)
    (hD : O.le (sm K (fun h => K.mul (v h) (sm K (fun c => K.mul (w c) (kp K w (kr ac ex) l (fun t x y => s2 K G ac (γ h t) (γ h (t + 1)) x y) 0 n c c)) l)) H)
      (K.mul D (K.mul (sm K v H) (tr K w (pow K w (kr ac ex) l n) l)))) :
    O.le (K.mul (K.mul (ex (K.neg D)) (K.mul (sm K v H) (tr K w (pow K w (kr ac ex) l n) l))) (K.mul (ex (K.neg D)) (K.mul (sm K v H) (tr K w (pow K w (kr ac ex) l n) l))))
      (K.mul (sm K v H) (hs K w (pow K w (kr ac ex) l n) l)) := by
  have V0 : ∀ x y, O.le K.zero (kr ac ex x y) := fun x y => e0 _
  have PN := pow_nn K O w (kr ac ex) l w0 V0 n
  have vH := sm_nn K O v H (fun h _ => v0 h)
  -- the sum over the closed paths
  have z : sm K (fun p : A × A => K.mul (K.mul (w p.1) (v p.2)) (pow K w (kr ac ex) l n p.1 p.1)) (prs H l) = K.mul (sm K v H) (tr K w (pow K w (kr ac ex) l n) l) := by
    rw [two_sum K w l H v (fun c _ => pow K w (kr ac ex) l n c c)]
    show sm K (fun h => K.mul (v h) (tr K w (pow K w (kr ac ex) l n) l)) H = _
    rw [sm_cg K _ (fun h => K.mul (tr K w (pow K w (kr ac ex) l n) l) (v h)) (fun h => K.mul_comm _ _) H, sm_sc]
    exact K.mul_comm _ _
  have stp : ∀ g g' x y, K.mul (ex (K.neg (K.add (ac x y) (K.neg (ac (G.mu x g) (G.mu y g')))))) (kr ac ex x y) = kr ac ex (G.mu x g) (G.mu y g') := fun g g' x y => by
    show K.mul (ex _) (ex _) = ex _
    rw [← E.ad]
    refine congrArg ex ?_
    lib_ring
  have T := TwoSide.two_side K O w (kr ac ex) l ex w0 V0 e0 E tan e1 (fun p : A × A => K.mul (w p.1) (v p.2)) (prs H l) (fun p => p.1) (fun p => p.1)
    (fun p t x y => K.add (ac x y) (K.neg (ac (G.mu x (γ p.2 t)) (G.mu y (γ p.2 (t + 1))))))
    (fun p t x y => K.add (ac x y) (K.neg (ac (G.mu x (G.iv (γ p.2 t))) (G.mu y (G.iv (γ p.2 (t + 1)))))))
    (fun p t x y => s2 K G ac (γ p.2 t) (γ p.2 (t + 1)) x y)
    (fun p t x => G.mu x (γ p.2 t)) (fun p t x => G.mu x (G.iv (γ p.2 t))) (fun p => O.mul_nonneg _ _ (w0 p.1) (v0 p.2))
    (fun p t f => hi (γ p.2 t) f) (fun p t f => hi (G.iv (γ p.2 t)) f)
    (fun p t x y => by
      show O.le (K.mul (ex _) (kr ac ex x y)) _
      rw [stp]
      exact O.le_refl _)
    (fun p t x y => by
      show O.le (K.mul (ex _) (kr ac ex x y)) _
      rw [stp]
      exact O.le_refl _)
    (fun p t x y => of_cert K O _ _ _ (O.le_refl K.zero) (by
      unfold s2
      lib_ring)) n D K.one
    (by
      rw [z, K.one_mul]
      have e : ∀ p : A × A, K.mul (K.mul (w p.1) (v p.2)) (pow K w (kr ac ex) l n (G.mu p.1 (G.iv (γ p.2 0))) (G.mu p.1 (G.iv (γ p.2 (0 + n + 1))))) =
          K.mul (K.mul (w p.1) (v p.2)) (pow K w (kr ac ex) l n p.1 (G.mu p.1 (G.iv p.2))) := fun p => by rw [γ0, γT, G.iv1, G.mu1]
      rw [sm_cg K _ _ e (prs H l), two_sum K w l H v (fun c h => pow K w (kr ac ex) l n c (G.mu c (G.iv h)))]
      have m := sm_mo K O (fun h => K.mul (v h) (sm K (fun c => K.mul (w c) (pow K w (kr ac ex) l n c (G.mu c (G.iv h)))) l)) (fun h => K.mul (tr K w (pow K w (kr ac ex) l n) l) (v h)) H (fun h _ =>
        of_cert K O _ _ _ (O.mul_nonneg _ _ (v0 h) (to_sub K O _ _ (jone K O G w l rt w0 (pow K w (kr ac ex) l n) PN pd hi (G.iv h)))) (by
          show _ = K.mul (v h) (K.add (tr K w (pow K w (kr ac ex) l n) l) (K.neg _))
          lib_ring))
      rw [sm_sc, K.mul_comm] at m
      exact m)
    (by
      rw [z, two_sum K w l H v (fun c h => kp K w (kr ac ex) l (fun t x y => s2 K G ac (γ h t) (γ h (t + 1)) x y) 0 n c c)]
      exact hD)
  have e' : ∀ p : A × A, K.mul (K.mul (w p.1) (v p.2)) (pow K w (kr ac ex) l n (G.mu p.1 (γ p.2 0)) (G.mu p.1 (γ p.2 (0 + n + 1)))) =
      K.mul (K.mul (w p.1) (v p.2)) (pow K w (kr ac ex) l n p.1 (G.mu p.1 p.2)) := fun p => by rw [γ0, γT, G.mu1]
  have T' : O.le (K.mul (ex (K.neg (K.add D (K.add K.one (K.neg K.one))))) (sm K (fun p : A × A => K.mul (K.mul (w p.1) (v p.2)) (pow K w (kr ac ex) l n p.1 p.1)) (prs H l)))
      (sm K (fun p : A × A => K.mul (K.mul (w p.1) (v p.2)) (pow K w (kr ac ex) l n (G.mu p.1 (γ p.2 0)) (G.mu p.1 (γ p.2 (0 + n + 1))))) (prs H l)) := T
  rw [z, sm_cg K _ _ e' (prs H l), show K.add D (K.add K.one (K.neg K.one)) = D by lib_ring] at T'
  have NN := O.mul_nonneg _ _ (e0 (K.neg D)) (O.mul_nonneg _ _ vH (sm_nn K O (fun x => K.mul (w x) (pow K w (kr ac ex) l n x x)) l (fun x _ => O.mul_nonneg _ _ (w0 x) (PN x x))))
  have SQ := PlaqMove.mul_sq K O _ _ _ _ NN (O.le_trans _ _ _ NN T') T' T'
  -- Cauchy–Schwarz over the points and the displacements
  have ν0 : ∀ p : A × A, O.le K.zero (K.mul (w p.1) (v p.2)) := fun p => O.mul_nonneg _ _ (w0 p.1) (v0 p.2)
  have CS := cs_ab K O rt K.one h1 (fun p : A × A => K.mul (K.mul (w p.1) (v p.2)) (pow K w (kr ac ex) l n p.1 (G.mu p.1 p.2))) (fun p => K.mul (w p.1) (v p.2))
    (fun p => K.mul (K.mul (w p.1) (v p.2)) (K.mul (pow K w (kr ac ex) l n p.1 (G.mu p.1 p.2)) (pow K w (kr ac ex) l n p.1 (G.mu p.1 p.2))))
    (fun p => O.mul_nonneg _ _ (ν0 p) (PN _ _)) ν0 (fun p => O.mul_nonneg _ _ (ν0 p) (TwistGap.sq0 K O _))
    (fun p => of_cert K O _ _ _ (O.le_refl K.zero) (by lib_ring)) (prs H l)
  rw [K.one_mul] at CS
  -- the weight of the pairs
  have A1 : O.le (sm K (fun p : A × A => K.mul (w p.1) (v p.2)) (prs H l)) (sm K v H) := by
    have e2 : sm K (fun p : A × A => K.mul (w p.1) (v p.2)) (prs H l) = K.mul (sm K v H) (sm K w l) := by
      rw [sm_prs, sm_cg K _ (fun x => K.mul (sm K v H) (w x)) (fun x => by
        show sm K (fun y => K.mul (w x) (v y)) H = _
        rw [sm_sc]
        exact K.mul_comm _ _) l, sm_sc]
    rw [e2]
    exact of_cert K O _ _ _ (O.mul_nonneg _ _ vH (to_sub K O _ _ W)) (by lib_ring)
  -- the squares over the pairs
  have A2 : O.le (sm K (fun p : A × A => K.mul (K.mul (w p.1) (v p.2)) (K.mul (pow K w (kr ac ex) l n p.1 (G.mu p.1 p.2)) (pow K w (kr ac ex) l n p.1 (G.mu p.1 p.2)))) (prs H l))
      (hs K w (pow K w (kr ac ex) l n) l) := by
    rw [sm_prs]
    refine sm_mo K O _ _ l (fun x _ => ?_)
    have e3 : sm K (fun y => K.mul (K.mul (w x) (w y)) (K.mul (pow K w (kr ac ex) l n x y) (pow K w (kr ac ex) l n x y))) l =
        K.mul (w x) (sm K (fun y => K.mul (w y) (K.mul (pow K w (kr ac ex) l n x y) (pow K w (kr ac ex) l n x y))) l) := by
      rw [← sm_sc]
      exact sm_cg K _ _ (fun y => by lib_ring) l
    have e4 : sm K (fun h => K.mul (K.mul (w x) (v h)) (K.mul (pow K w (kr ac ex) l n x (G.mu x h)) (pow K w (kr ac ex) l n x (G.mu x h)))) H =
        K.mul (w x) (sm K (fun h => K.mul (v h) (K.mul (pow K w (kr ac ex) l n x (G.mu x h)) (pow K w (kr ac ex) l n x (G.mu x h)))) H) := by
      rw [← sm_sc]
      exact sm_cg K _ _ (fun y => by lib_ring) H
    show O.le (sm K (fun h => K.mul (K.mul (w x) (v h)) (K.mul (pow K w (kr ac ex) l n x (G.mu x h)) (pow K w (kr ac ex) l n x (G.mu x h)))) H) _
    rw [e3, e4]
    exact of_cert K O _ _ _ (O.mul_nonneg _ _ (w0 x) (to_sub K O _ _ (bp x (fun y => K.mul (pow K w (kr ac ex) l n x y) (pow K w (kr ac ex) l n x y)) (fun y => TwistGap.sq0 K O _)))) (by lib_ring)
  have B0 := sm_nn K O (fun p : A × A => K.mul (K.mul (w p.1) (v p.2)) (K.mul (pow K w (kr ac ex) l n p.1 (G.mu p.1 p.2)) (pow K w (kr ac ex) l n p.1 (G.mu p.1 p.2)))) (prs H l)
    (fun p _ => O.mul_nonneg _ _ (ν0 p) (TwistGap.sq0 K O _))
  have PR := PlaqMove.mul_sq K O _ _ _ _ (sm_nn K O (fun p : A × A => K.mul (w p.1) (v p.2)) (prs H l) (fun p _ => ν0 p)) (O.le_trans _ _ _ B0 A2) A1 A2
  exact O.le_trans _ _ _ SQ (O.le_trans _ _ _ CS PR)

end

end OneEnd

#print axioms OneEnd.jone
#print axioms OneEnd.two_sum
#print axioms OneEnd.loss
