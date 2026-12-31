/-
  ym/RootPiv — T45, CL1-b3 (Band0, region of BandP, step 47m-15q): the root of the tree and the constant fields in the pivots.
  With a mass κ on the sums Σ_x A_i(x) only, which gauge transformations do not change, the periodic box stays positive and still splits.  Two things remain:
    gaugeT   ym/GaugePiv.gauge for any function T of L φ + K B in the place of the sum of the squares
    rootT    the term of |Δφ + d*B|² at the root is minus the sum of the others: |L φ|² + (Σ (L φ)_i)² has a product of the pivots **≤ (1 + a) (∏ p(L))²**, a sites
             besides the root
    base     |∇f|² + κ (Σ f)² on N sites has the product **κ N² ∏ p(L)**, L the form |∇φ|² with φ = 0 at the root (HYPOTHESIS: the form after the shift by f(root))
  By hand, not proved here: the gauge-fixed periodic form then has a product ≥ (∏ p(|∇|² + κ (Σ)²))² κ² N³.  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.LatHodge

namespace RootPiv

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec (to_sub of_cert nn_add)
open YMChain (Pos)
open SU2Char (cN)
open SU2CharExp (cN_nn)
open PivAdd PivMove
open PivFun (tv tv_ext Is su ev_tv nr_tv sur fe mf)
open ModeSum (su_ext su_add su_mul su_swap)
open BoxPiv (fin)
open PivCat (mx)
open PivSqr GaugePiv

section
variable (a b : Nat)

/-- **the gauge-fixed form, for any function of L φ + K B** -/
theorem gaugeT (l : Nat → Nat → Q) (ls : ∀ i j, i < a → j < a → l i j = l j i) (DL : PD a) (hL : Is a DL (fun f => su a (fun i => ratR.mul (Lm a l f i) (f i))))
    (T : (Nat → Q) → Q) (hT : ∀ u v : Nat → Q, (∀ i, i < a → u i = v i) → T u = T v) (D1 : PD a) (h1 : Is a D1 (fun f => T (Lm a l f))) (D2 : PD b) (G : (Nat → Q) → Q)
    (hG : Is b D2 G) (D : PD (b + a)) (F : (Nat → Q) → Q) (hD : Is (b + a) D F) (M K : Nat → Nat → Q)
    (h : ∀ f : Nat → Q, F (mf M f) = ratR.add (G (fun j => f (a + j))) (T (fun i => ratR.add (Lm a l f i) (su b (fun j => ratR.mul (K i j) (f (a + j))))))) :
    pd (b + a) D = ratR.mul (pd a D1) (pd b D2) := by
  obtain ⟨E1, a1, a2⟩ := tri (b + a) D F hD M
  obtain ⟨E2, b1, b2, b3⟩ := PivPer.all (b + a) (rt a b) (rt_m a b) (rt_i a b) E1 a1.1
  obtain ⟨k, hk⟩ := fin (fun _ => ratR.zero) (fun j g => ∀ i, i < a → Lm a l g i = K i j) b (fun j _ => sol a l ls DL hL (fun i => K i j))
  rw [← a2, ← b3]
  refine PivCat.cat_eq a b (fun i j => k j i) D1 D2 E2 _ G (fun f => F (mf M (fun i => f (rt a b i)))) h1 hG ⟨b1, fun f => (b2 f).trans (a1.2 _)⟩ (fun f => ?_)
  rw [h]
  have g : G (fun j => f (rt a b (a + j))) = G f := by
    rw [← hG.2, ← hG.2]
    exact congrArg (S b D2) (tv_ext b _ _ (fun j _ => congrArg f (rt_2 a b j)))
  have q : ∀ i, i < a → ratR.add (Lm a l (fun i => f (rt a b i)) i) (su b (fun j => ratR.mul (K i j) (f (rt a b (a + j))))) = Lm a l (mx b (fun i j => k j i) f) i := fun i hi => by
    have s1 : Lm a l (fun i => f (rt a b i)) i = Lm a l (fun i => f (b + i)) i := su_ext a _ _ (fun j hj => congrArg (fun z => ratR.mul (l i j) (f z)) (rt_1 a b j hj))
    have s2 : su b (fun j => ratR.mul (K i j) (f (rt a b (a + j)))) = Lm a l (fun i => su b (fun j => ratR.mul (k j i) (f j))) i := by
      unfold Lm
      rw [su_ext a (fun j => ratR.mul (l i j) (su b (fun j' => ratR.mul (k j' j) (f j')))) (fun j => su b (fun j' => ratR.mul (l i j) (ratR.mul (k j' j) (f j')))) (fun j _ => (su_mul _ _ _).symm), su_swap]
      refine su_ext b _ _ (fun j hj => ?_)
      rw [rt_2, ← hk j hj i hi, ratR.mul_comm]
      unfold Lm
      rw [← su_mul]
      exact su_ext a _ _ (fun j' _ => by lib_ring)
    rw [s1, s2, ← lm_a]
    rfl
  rw [g, hT _ (Lm a l (mx b (fun i j => k j i) f)) q]
  exact ratR.add_comm _ _
end

/-- (Σ x)² ≤ n Σ x² -/
theorem cs : ∀ (n : Nat) (x : Nat → Q), ratO.le (ratR.mul (su n x) (su n x)) (ratR.mul (cN ratR n) (su n (fun i => ratR.mul (x i) (x i))))
  | 0, _ => by
    refine of_cert ratR ratO _ _ ratR.zero (ratO.le_refl _) ?_
    show ratR.add (ratR.mul ratR.zero ratR.zero) (ratR.neg (ratR.mul ratR.zero ratR.zero)) = ratR.zero
    lib_ring
  | n + 1, x => by
    show ratO.le (ratR.mul (ratR.add (x n) (su n x)) (ratR.add (x n) (su n x))) (ratR.mul (ratR.add ratR.one (cN ratR n)) (ratR.add (ratR.mul (x n) (x n)) (su n (fun i => ratR.mul (x i) (x i)))))
    have h := cs n x
    -- 2 y s ≤ n y² + Σ x² follows from Σ (x_i − y)² ≥ 0
    have m : ratR.add (su n (fun i => ratR.mul (ratR.add (x i) (ratR.neg (x n))) (ratR.add (x i) (ratR.neg (x n))))) ratR.zero =
        ratR.add (ratR.add (su n (fun i => ratR.mul (x i) (x i))) (ratR.mul (cN ratR n) (ratR.mul (x n) (x n)))) (ratR.neg (ratR.mul (ratR.add ratR.one ratR.one) (ratR.mul (x n) (su n x)))) := by
      generalize x n = y
      clear h
      induction n with
      | zero =>
        show ratR.add ratR.zero ratR.zero = ratR.add (ratR.add ratR.zero (ratR.mul ratR.zero (ratR.mul y y))) (ratR.neg (ratR.mul (ratR.add ratR.one ratR.one) (ratR.mul y ratR.zero)))
        lib_ring
      | succ n ih =>
        show ratR.add (ratR.add (ratR.mul (ratR.add (x n) (ratR.neg y)) (ratR.add (x n) (ratR.neg y))) (su n (fun i => ratR.mul (ratR.add (x i) (ratR.neg y)) (ratR.add (x i) (ratR.neg y))))) ratR.zero =
          ratR.add (ratR.add (ratR.add (ratR.mul (x n) (x n)) (su n (fun i => ratR.mul (x i) (x i)))) (ratR.mul (ratR.add ratR.one (cN ratR n)) (ratR.mul y y))) (ratR.neg (ratR.mul (ratR.add ratR.one ratR.one) (ratR.mul y (ratR.add (x n) (su n x)))))
        rw [ratR.add_assoc, ih]
        generalize su n (fun i => ratR.mul (x i) (x i)) = u
        generalize su n x = v
        generalize cN ratR n = w
        generalize x n = z
        lib_ring
    have p := ModeSum.su_nn n (fun i => ratR.mul (ratR.add (x i) (ratR.neg (x n))) (ratR.add (x i) (ratR.neg (x n)))) (fun i _ => TwistGap.sq0 ratR ratO _)
    refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ p (ratO.le_refl ratR.zero)) (to_sub ratR ratO _ _ h)) ?_
    rw [m]
    generalize su n (fun i => ratR.mul (x i) (x i)) = u
    generalize su n x = v
    generalize cN ratR n = w
    generalize x n = z
    lib_ring

/-- **the term at the root** -/
theorem rootT (a : Nat) (l : Nat → Nat → Q) (ls : ∀ i j, i < a → j < a → l i j = l j i) (DL : PD a) (hL : Is a DL (fun f => su a (fun i => ratR.mul (Lm a l f i) (f i)))) :
    ∃ E : PD a, Is a E (fun f => ratR.add (su a (fun i => ratR.mul (Lm a l f i) (Lm a l f i))) (ratR.mul (su a (Lm a l f)) (su a (Lm a l f)))) ∧
      ratO.le (pd a E) (ratR.mul (ratR.add ratR.one (cN ratR a)) (ratR.mul (pd a DL) (pd a DL))) := by
  obtain ⟨D, c1, c2⟩ := sqx a l ls DL hL
  have e : ∀ f : Nat → Q, ev a (tv a (fun j => su a (fun i => l i j))) (tv a f) = su a (Lm a l f) := fun f => by
    rw [ev_tv]
    show _ = su a (fun i => su a (fun j => ratR.mul (l i j) (f j)))
    rw [su_swap]
    refine su_ext a _ _ (fun j _ => ?_)
    rw [ratR.mul_comm, ← su_mul]
    exact su_ext a _ _ (fun i _ => ratR.mul_comm _ _)
  obtain ⟨E, d1, d2, d3⟩ := one a D c1.1 (tv a (fun j => su a (fun i => l i j))) ratR.one (cN ratR a) (GaussPos.one_nn ratR ratO) (cN_nn ratR ratO (GaussPos.one_nn ratR ratO) a) (fun x => by
    rw [← sur a x, e, c1.2]
    exact cs a _)
  refine ⟨E, ⟨d1, fun f => ?_⟩, ?_⟩
  · rw [d2, e, c1.2, ratR.one_mul]
  · rw [ratR.one_mul, c2] at d3
    exact d3

/-- **the constant fields** -/
theorem base (a : Nat) (DL : PD a) (H : (Nat → Q) → Q) (hL : Is a DL H) (κ N : Q) (κ0 : Pos ratR ratO κ) (N0 : Pos ratR ratO N) (D : PD (a + 1)) (F : (Nat → Q) → Q) (hD : Is (a + 1) D F) (M : Nat → Nat → Q)
    (h : ∀ f : Nat → Q, F (mf M f) = ratR.add (H (fun j => f (1 + j))) (ratR.mul κ (ratR.mul (ratR.add (ratR.mul N (f 0)) (su a (fun j => f (1 + j)))) (ratR.add (ratR.mul N (f 0)) (su a (fun j => f (1 + j))))))) :
    pd (a + 1) D = ratR.mul (ratR.mul κ (ratR.mul N N)) (pd a DL) := by
  have i : ratR.mul N (invQ N) = ratR.one := mul_invQ N N0.2
  generalize invQ N = v at i
  obtain ⟨E1, a1, a2⟩ := tri (a + 1) D F hD M
  obtain ⟨E2, b1, b2, b3⟩ := PivPer.all (a + 1) (rt 1 a) (rt_m 1 a) (rt_i 1 a) E1 a1.1
  obtain ⟨D1, hD1⟩ : ∃ D1 : PD 1, D1 = ((ratR.mul κ (ratR.mul N N), ()), ()) := ⟨_, rfl⟩
  have h1 : Is 1 D1 (fun f => ratR.mul (ratR.mul κ (ratR.mul N N)) (ratR.mul (f 0) (f 0))) := by
    rw [hD1]
    refine ⟨⟨PivRev.pos_mul _ _ κ0 (PivRev.pos_mul _ _ N0 N0), trivial⟩, fun f => ?_⟩
    show ratR.add (ratR.mul (ratR.mul κ (ratR.mul N N)) (ratR.mul (ratR.add (f 0) ratR.zero) (ratR.add (f 0) ratR.zero))) ratR.zero = ratR.mul (ratR.mul κ (ratR.mul N N)) (ratR.mul (f 0) (f 0))
    lib_ring
  have p1 : pd 1 D1 = ratR.mul κ (ratR.mul N N) := by
    rw [hD1]
    show ratR.mul (ratR.mul κ (ratR.mul N N)) ratR.one = _
    lib_ring
  rw [← a2, ← b3, ← p1]
  refine PivCat.cat_eq 1 a (fun _ _ => v) D1 DL E2 _ H (fun f => F (mf M (fun i => f (rt 1 a i)))) h1 hL ⟨b1, fun f => (b2 f).trans (a1.2 _)⟩ (fun f => ?_)
  rw [h]
  have g : H (fun j => f (rt 1 a (1 + j))) = H f := by
    rw [← hL.2, ← hL.2]
    exact congrArg (S a DL) (tv_ext a _ _ (fun j _ => congrArg f (rt_2 1 a j)))
  have g2 : su a (fun j => f (rt 1 a (1 + j))) = su a f := su_ext a _ _ (fun j _ => congrArg f (rt_2 1 a j))
  have g3 : rt 1 a 0 = a + 0 := rt_1 1 a 0 (Nat.lt_succ_self 0)
  rw [g, g2, g3]
  show _ = ratR.add (ratR.mul (ratR.mul κ (ratR.mul N N)) (ratR.mul (ratR.add (f (a + 0)) (su a (fun j => ratR.mul v (f j)))) (ratR.add (f (a + 0)) (su a (fun j => ratR.mul v (f j)))))) (H f)
  rw [su_mul]
  generalize f (a + 0) = x
  generalize su a f = y
  generalize H f = z
  have q : ratR.mul N (ratR.add x (ratR.mul v y)) = ratR.add (ratR.mul N x) y := by
    have q' : ratR.mul N (ratR.add x (ratR.mul v y)) = ratR.add (ratR.mul N x) (ratR.mul (ratR.mul N v) y) := by lib_ring
    rw [q', i, ratR.one_mul]
  rw [← q]
  generalize ratR.add x (ratR.mul v y) = t
  lib_ring

end RootPiv
#print axioms RootPiv.gaugeT
#print axioms RootPiv.cs
#print axioms RootPiv.rootT
#print axioms RootPiv.base
