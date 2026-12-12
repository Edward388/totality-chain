/-
  ns/SumGronwall.lean — T37 (goal G859c2-s6d, piece a): discrete Gronwall in summed form and the conditional bound,
  over an ordered ring. With R_n = K₀ + Σ_{t<n} b_t Z_t, b_t ≥ 0, c ≥ 0:
    sum_gronwall    c·Z_n ≤ R_n (all n)  ⇒  c^n·R_n ≤ Π_{t<n}(c + b_t)·K₀
    sum_gronwall_Z  the same hypothesis  ⇒  c^n·(c·Z_n) ≤ Π_{t<n}(c + b_t)·K₀
    weier           x_t ≥ 0  ⇒  Π_{t<n}(c + x_t)·(c − Σ_{t<n} x_t) ≤ c^(n+1)        (Weierstrass product inequality)
    cond_gronwall   c ≠ 0, K₀ ≥ 0, Σ_{t<n} b_t ≤ c  ⇒  Z_n·(c − Σ_{t<n} b_t) ≤ K₀
    cond_half       moreover Z_n ≥ 0 and 2·Σ_{t<n} b_t ≤ c  ⇒  c·Z_n ≤ 2·K₀
  No exponential: the product of the Gronwall factors is controlled by the sum of the coefficients through the
  Weierstrass inequality, so a time-integrated bound on b (b_t = h·C·Z_t², an L²_t H¹ budget) gives the bound on Z.

  Lean 4 core plus ns/EnstGronwall (prodN, pwr), ns/EnstGlobal (le_of_mul_le).
-/
import ns.EnstGronwall

namespace SumGronwall
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge EnstGlobal EnstGronwall

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K)

theorem le_eq (x y : R) (h : x = y) : Le K O.toCone x y := by
  rw [h]; exact le_refl' K O.toCone y

/-- R_n = K₀ + Σ_{t<n} b_t Z_t -/
def Rs (K0 : R) (b Z : Nat → R) (n : Nat) : R := K.add K0 (sumN K (fun t => K.mul (b t) (Z t)) n)

/-- **Summed discrete Gronwall**: c·Z_n ≤ R_n for all n ⇒ c^n·R_n ≤ Π_{t<n}(c + b_t)·K₀. -/
theorem sum_gronwall (c K0 : R) (b Z : Nat → R) (hc : O.nn c) (hb : ∀ t, O.nn (b t))
    (hyp : ∀ n, Le K O.toCone (K.mul c (Z n)) (Rs K K0 b Z n)) :
    ∀ n, Le K O.toCone (K.mul (pwr K c n) (Rs K K0 b Z n)) (K.mul (prodN K (fun t => K.add c (b t)) n) K0)
  | 0 => by
    show Le K O.toCone (K.mul K.one (K.add K0 K.zero)) (K.mul K.one K0)
    exact le_eq K O _ _ (by lib_ring)
  | n + 1 => by
    have ih := sum_gronwall c K0 b Z hc hb hyp n
    have h1 := le_mul_nn K O.toCone (b n) _ _ (hb n) (hyp n)
    have h2 : Le K O.toCone (K.mul c (Rs K K0 b Z (n + 1))) (K.mul (K.add c (b n)) (Rs K K0 b Z n)) := by
      have e1 : K.mul c (Rs K K0 b Z (n + 1)) = K.add (K.mul c (Rs K K0 b Z n)) (K.mul (b n) (K.mul c (Z n))) := by
        show K.mul c (K.add K0 (K.add (sumN K (fun t => K.mul (b t) (Z t)) n) (K.mul (b n) (Z n))))
          = K.add (K.mul c (K.add K0 (sumN K (fun t => K.mul (b t) (Z t)) n))) (K.mul (b n) (K.mul c (Z n)))
        generalize sumN K (fun t => K.mul (b t) (Z t)) n = S
        lib_ring
      rw [e1]
      refine le_trans' K O.toCone _ _ _ (le_add' K O.toCone _ _ _ _ (le_refl' K O.toCone _) h1) (le_eq K O _ _ ?_)
      lib_ring
    have hcb : O.nn (K.add c (b n)) := O.nn_add _ _ hc (hb n)
    have m1 := le_mul_nn K O.toCone (pwr K c n) _ _ (pwr_nn K O c hc n) h2
    have m2 := le_mul_nn K O.toCone (K.add c (b n)) _ _ hcb ih
    have e1 : K.mul (pwr K c (n + 1)) (Rs K K0 b Z (n + 1)) = K.mul (pwr K c n) (K.mul c (Rs K K0 b Z (n + 1))) := by
      show K.mul (K.mul c (pwr K c n)) _ = _; lib_ring
    have e2 : K.mul (pwr K c n) (K.mul (K.add c (b n)) (Rs K K0 b Z n))
        = K.mul (K.add c (b n)) (K.mul (pwr K c n) (Rs K K0 b Z n)) := by lib_ring
    have e3 : K.mul (K.add c (b n)) (K.mul (prodN K (fun t => K.add c (b t)) n) K0)
        = K.mul (prodN K (fun t => K.add c (b t)) (n + 1)) K0 := by
      show _ = K.mul (K.mul (K.add c (b n)) (prodN K (fun t => K.add c (b t)) n)) K0; lib_ring
    rw [e1]; rw [e2] at m1; rw [e3] at m2
    exact le_trans' K O.toCone _ _ _ m1 m2

/-- **c^n·(c·Z_n) ≤ Π_{t<n}(c + b_t)·K₀.** -/
theorem sum_gronwall_Z (c K0 : R) (b Z : Nat → R) (hc : O.nn c) (hb : ∀ t, O.nn (b t))
    (hyp : ∀ n, Le K O.toCone (K.mul c (Z n)) (Rs K K0 b Z n)) (n : Nat) :
    Le K O.toCone (K.mul (pwr K c n) (K.mul c (Z n))) (K.mul (prodN K (fun t => K.add c (b t)) n) K0) :=
  le_trans' K O.toCone _ _ _ (le_mul_nn K O.toCone (pwr K c n) _ _ (pwr_nn K O c hc n) (hyp n))
    (sum_gronwall K O c K0 b Z hc hb hyp n)

/-- **Weierstrass product inequality**: Π_{t<n}(c + x_t)·(c − Σ_{t<n} x_t) ≤ c^(n+1). -/
theorem weier (c : R) (x : Nat → R) (hc : O.nn c) (hx : ∀ t, O.nn (x t)) :
    ∀ n, Le K O.toCone (K.mul (prodN K (fun t => K.add c (x t)) n) (K.add c (K.neg (sumN K x n)))) (pwr K c (n + 1))
  | 0 => by
    show Le K O.toCone (K.mul K.one (K.add c (K.neg K.zero))) (K.mul c K.one)
    exact le_eq K O _ _ (by lib_ring)
  | n + 1 => by
    have ih := weier c x hc hx n
    have hP : O.nn (prodN K (fun t => K.add c (x t)) n) :=
      prod_nn K O (fun t => K.add c (x t)) (fun t => O.nn_add _ _ hc (hx t)) n
    have hS : O.nn (sumN K x n) := sumN_nn K O.toCone x hx n
    have d : Le K O.toCone (K.mul (prodN K (fun t => K.add c (x t)) (n + 1)) (K.add c (K.neg (sumN K x (n + 1)))))
        (K.mul c (K.mul (prodN K (fun t => K.add c (x t)) n) (K.add c (K.neg (sumN K x n))))) := by
      refine ⟨K.mul (prodN K (fun t => K.add c (x t)) n) (K.add (K.mul (x n) (sumN K x n)) (K.mul (x n) (x n))),
        O.nn_mul _ _ hP (O.nn_add _ _ (O.nn_mul _ _ (hx n) hS) (O.nn_sq _)), ?_⟩
      show K.add (K.mul (K.mul (K.add c (x n)) (prodN K (fun t => K.add c (x t)) n))
          (K.add c (K.neg (K.add (sumN K x n) (x n)))))
          (K.mul (prodN K (fun t => K.add c (x t)) n) (K.add (K.mul (x n) (sumN K x n)) (K.mul (x n) (x n))))
        = K.mul c (K.mul (prodN K (fun t => K.add c (x t)) n) (K.add c (K.neg (sumN K x n))))
      generalize prodN K (fun t => K.add c (x t)) n = P
      generalize sumN K x n = S
      lib_ring
    refine le_trans' K O.toCone _ _ _ d ?_
    have m := le_mul_nn K O.toCone c _ _ hc ih
    refine le_trans' K O.toCone _ _ _ m (le_eq K O _ _ ?_)
    show K.mul c (pwr K c (n + 1)) = K.mul c (pwr K c (n + 1))
    rfl

include O in
theorem pwr_ne (c : R) (hc0 : c ≠ K.zero) (h10 : K.one ≠ K.zero) : ∀ n, pwr K c n ≠ K.zero
  | 0 => h10
  | n + 1 => fun h => by
    cases O.noZD c (pwr K c n) h with
    | inl h' => exact hc0 h'
    | inr h' => exact pwr_ne c hc0 h10 n h'

/-- **Conditional Gronwall**: Σ_{t<n} b_t ≤ c ⇒ Z_n·(c − Σ_{t<n} b_t) ≤ K₀. -/
theorem cond_gronwall (c K0 : R) (b Z : Nat → R) (hc : O.nn c) (hc0 : c ≠ K.zero) (h10 : K.one ≠ K.zero)
    (hK : O.nn K0) (hb : ∀ t, O.nn (b t))
    (hyp : ∀ n, Le K O.toCone (K.mul c (Z n)) (Rs K K0 b Z n)) (n : Nat)
    (hS : Le K O.toCone (sumN K b n) c) :
    Le K O.toCone (K.mul (Z n) (K.add c (K.neg (sumN K b n)))) K0 := by
  have hd : O.nn (K.add c (K.neg (sumN K b n))) := by
    obtain ⟨e, he, hE⟩ := hS
    have : K.add c (K.neg (sumN K b n)) = e := by rw [← hE]; lib_ring
    rw [this]; exact he
  have g := sum_gronwall_Z K O c K0 b Z hc hb hyp n
  have g2 := le_mul_nn K O.toCone (K.add c (K.neg (sumN K b n))) _ _ hd g
  have w := weier K O c b hc hb n
  have w2 := le_mul_nn K O.toCone K0 _ _ hK w
  have t : Le K O.toCone (K.mul (pwr K c n) (K.mul c (K.mul (Z n) (K.add c (K.neg (sumN K b n))))))
      (K.mul (pwr K c n) (K.mul c K0)) := by
    refine le_trans' K O.toCone _ _ _ (le_eq K O _ _ ?_) (le_trans' K O.toCone _ _ _ g2 (le_trans' K O.toCone _ _ _
      (le_eq K O _ _ ?_) (le_trans' K O.toCone _ _ _ w2 (le_eq K O _ _ ?_))))
    · lib_ring
    · lib_ring
    · show K.mul K0 (K.mul c (pwr K c n)) = _; lib_ring
  have t1 := le_of_mul_le K O (pwr K c n) _ _ (pwr_nn K O c hc n) (pwr_ne K O c hc0 h10 n) t
  exact le_of_mul_le K O c _ _ hc hc0 t1

/-- **Half budget**: Z_n ≥ 0 and 2·Σ_{t<n} b_t ≤ c ⇒ c·Z_n ≤ 2·K₀. -/
theorem cond_half (c K0 : R) (b Z : Nat → R) (hc : O.nn c) (hc0 : c ≠ K.zero) (h10 : K.one ≠ K.zero)
    (hK : O.nn K0) (hb : ∀ t, O.nn (b t))
    (hyp : ∀ n, Le K O.toCone (K.mul c (Z n)) (Rs K K0 b Z n)) (n : Nat) (hZ : O.nn (Z n))
    (hS2 : Le K O.toCone (K.add (sumN K b n) (sumN K b n)) c) :
    Le K O.toCone (K.mul c (Z n)) (K.add K0 K0) := by
  have hSn : O.nn (sumN K b n) := sumN_nn K O.toCone b hb n
  obtain ⟨e, he, hE⟩ := hS2
  have hS : Le K O.toCone (sumN K b n) c :=
    ⟨K.add (sumN K b n) e, O.nn_add _ _ hSn he, by rw [← hE]; lib_ring⟩
  have g := cond_gronwall K O c K0 b Z hc hc0 h10 hK hb hyp n hS
  have g2 := le_add' K O.toCone _ _ _ _ g g
  refine le_trans' K O.toCone _ _ _ ⟨K.mul (Z n) e, O.nn_mul _ _ hZ he, ?_⟩ g2
  rw [← hE]; lib_ring

end Gen
end SumGronwall

#print axioms SumGronwall.le_eq
#print axioms SumGronwall.sum_gronwall
#print axioms SumGronwall.sum_gronwall_Z
#print axioms SumGronwall.weier
#print axioms SumGronwall.pwr_ne
#print axioms SumGronwall.cond_gronwall
#print axioms SumGronwall.cond_half
