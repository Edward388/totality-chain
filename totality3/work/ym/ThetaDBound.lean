/-
  ym/ThetaDBound — T45, G78m route (f), part 5g: the logarithmic derivative of ϑ₄ is small.
  From ThetaDeriv.dup_deriv and ThetaDErr3.derr: with a = ϑ₃⁽ᴺ⁾(y), b = ϑ₄⁽ᴺ⁾(y), a′ = U_N(c² y^{c²}),
  b′ = T_N(c² y^{c²}), b₂ = ϑ₄⁽ᴺ⁾(y²), U′ = U_N(2c² y^{2c²}), E′ = (2N+1)·2Mn(N)y^{(N+1)²}:
      |b| ≤ β₁, |b₂| ≤ β₂  ⇒  |a b′| ≤ β₂U′ + U′β₂ + E′ + a′β₁                         (th4d_bound)
  so the β-type sums Σ(−1)^d d² y^{d²} are as small as ϑ₄ itself (times polynomial factors).
  Lean 4 core only, no axioms.
-/
import ym.ThetaDErr3

namespace ThetaDBound

open YMChain LinkIntegral SU2Char ThetaDup5 ThetaDErr2 ThetaDeriv ThetaDErr3

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

/-- |x y| ≤ X Y, upper half -/
theorem pb_up (x y X Y : R) (hX : O.le K.zero X) (hx : O.le (K.neg X) x ∧ O.le x X) (hy : O.le (K.neg Y) y ∧ O.le y Y) :
    O.le (K.mul x y) (K.mul X Y) := by
  cases O.le_total K.zero y with
  | inl h =>
    have s1 := O.mul_le_mul_right _ _ _ hx.2 h
    have s2 := O.mul_le_mul_right _ _ _ hy.2 hX
    rw [K.mul_comm y X, K.mul_comm Y X] at s2
    exact O.le_trans _ _ _ s1 s2
  | inr h =>
    have ny : O.le K.zero (K.neg y) := by
      have := Signed.neg_le_neg K O _ _ h
      rw [show K.neg K.zero = K.zero by lib_ring] at this
      exact this
    have nx : O.le (K.neg x) X := by
      have := Signed.neg_le_neg K O _ _ hx.1
      rw [AltDiff.neg_neg'] at this
      exact this
    have nyY : O.le (K.neg y) Y := by
      have := Signed.neg_le_neg K O _ _ hy.1
      rw [AltDiff.neg_neg'] at this
      exact this
    have s1 := O.mul_le_mul_right _ _ _ nx ny
    have s2 := O.mul_le_mul_right _ _ _ nyY hX
    rw [K.mul_comm (K.neg y) X, K.mul_comm Y X] at s2
    rw [show K.mul x y = K.mul (K.neg x) (K.neg y) by lib_ring]
    exact O.le_trans _ _ _ s1 s2

/-- |x y| ≤ X Y -/
theorem pb (x y X Y : R) (hX : O.le K.zero X) (hx : O.le (K.neg X) x ∧ O.le x X) (hy : O.le (K.neg Y) y ∧ O.le y Y) :
    O.le (K.neg (K.mul X Y)) (K.mul x y) ∧ O.le (K.mul x y) (K.mul X Y) := by
  refine ⟨?_, pb_up K O x y X Y hX hx hy⟩
  have hx' : O.le (K.neg X) (K.neg x) ∧ O.le (K.neg x) X := ThetaDErr2.neg_bnd K O _ _ hx
  have u := pb_up K O (K.neg x) y X Y hX hx' hy
  have := Signed.neg_le_neg K O _ _ u
  rw [show K.neg (K.mul (K.neg x) y) = K.mul x y by lib_ring] at this
  exact this

theorem add_bnd (u v x z : R) (hx : O.le (K.neg u) x ∧ O.le x u) (hz : O.le (K.neg v) z ∧ O.le z v) :
    O.le (K.neg (K.add u v)) (K.add x z) ∧ O.le (K.add x z) (K.add u v) := by
  refine ⟨?_, O.add_le_add _ _ _ _ hx.2 hz.2⟩
  have := O.add_le_add _ _ _ _ hx.1 hz.1
  rw [show K.add (K.neg u) (K.neg v) = K.neg (K.add u v) by lib_ring] at this
  exact this

theorem tU_nn (h1 : O.le K.zero K.one) (g : Nat → R) (hg : ∀ c, O.le K.zero (g c)) (N : Nat) :
    O.le K.zero (AltDiff.tU K g N) := by
  have := ThetaLow.tU_mono K O h1 g hg 0 N
  rw [Nat.zero_add] at this
  exact O.le_trans _ _ _ (hg 0) this

/-- **ϑ₄′ is small** -/
theorem th4d_bound (h1 : O.le K.zero K.one) (y : R) (hy0 : O.le K.zero y) (hy1 : O.le y K.one) (N : Nat)
    (β1 β2 : R) (hβ2 : O.le K.zero β2)
    (hb : O.le (K.neg β1) (AltDiff.tS K (fun c => pwR K y (c * c)) N) ∧ O.le (AltDiff.tS K (fun c => pwR K y (c * c)) N) β1)
    (hb2 : O.le (K.neg β2) (AltDiff.tS K (f2 K y) N) ∧ O.le (AltDiff.tS K (f2 K y) N) β2) :
    O.le (K.neg (K.add (K.add (K.add (K.mul β2 (AltDiff.tU K (f2d K y) N)) (K.mul (AltDiff.tU K (f2d K y) N) β2))
          (QBinom.sumN K (fun _ => K.mul (AltDiff.two K) (K.mul (cN K (Mn N)) (pwR K y ((N + 1) * (N + 1))))) (2 * N + 1)))
        (K.mul (AltDiff.tU K (fun c => K.mul (cN K (c * c)) (pwR K y (c * c))) N) β1)))
      (K.mul (AltDiff.tU K (fun c => pwR K y (c * c)) N) (AltDiff.tS K (fun c => K.mul (cN K (c * c)) (pwR K y (c * c))) N))
    ∧ O.le (K.mul (AltDiff.tU K (fun c => pwR K y (c * c)) N) (AltDiff.tS K (fun c => K.mul (cN K (c * c)) (pwR K y (c * c))) N))
      (K.add (K.add (K.add (K.mul β2 (AltDiff.tU K (f2d K y) N)) (K.mul (AltDiff.tU K (f2d K y) N) β2))
          (QBinom.sumN K (fun _ => K.mul (AltDiff.two K) (K.mul (cN K (Mn N)) (pwR K y ((N + 1) * (N + 1))))) (2 * N + 1)))
        (K.mul (AltDiff.tU K (fun c => K.mul (cN K (c * c)) (pwR K y (c * c))) N) β1)) := by
  have e := dup_deriv K y N
  have dE := derr K O h1 y hy0 hy1 N
  have hnn' : ∀ c, O.le K.zero (f2d K y c) := fun c =>
    O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 _) (pw_nn K O y hy0 h1 _)
  have hU' := tU_nn K O h1 (f2d K y) hnn' N
  have hb2' := AltDiff.t_bnd K O (f2d K y) (f2d K y) (fun k => ⟨O.le_trans _ _ _ (by
      have := Signed.neg_le_neg K O _ _ (hnn' k)
      rw [show K.neg K.zero = K.zero by lib_ring] at this
      exact this) (hnn' k), O.le_refl _⟩) N
  have ha' : O.le K.zero (AltDiff.tU K (fun c => K.mul (cN K (c * c)) (pwR K y (c * c))) N) :=
    tU_nn K O h1 _ (fun c => O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 _) (pw_nn K O y hy0 h1 _)) N
  have hts : AltDiff.tS K (fun c => K.mul (cN K (2 * (c * c))) (pwR K y (2 * (c * c)))) N = AltDiff.tS K (f2d K y) N := rfl
  rw [hts] at e
  generalize AltDiff.tU K (fun c => pwR K y (c * c)) N = a at e ⊢
  generalize AltDiff.tS K (fun c => K.mul (cN K (c * c)) (pwR K y (c * c))) N = b' at e ⊢
  generalize AltDiff.tU K (fun c => K.mul (cN K (c * c)) (pwR K y (c * c))) N = a' at e ha' ⊢
  generalize AltDiff.tS K (fun c => pwR K y (c * c)) N = b at e hb ⊢
  generalize AltDiff.tS K (f2 K y) N = b2 at e hb2 ⊢
  generalize AltDiff.tS K (f2d K y) N = b2' at e hb2' ⊢
  generalize AltDiff.tU K (f2d K y) N = U' at hb2' hU' ⊢
  generalize (errD K y N).2 = Er at e dE ⊢
  have key : K.mul a b' = K.add (K.add (K.add (K.mul b2 b2') (K.mul b2' b2)) Er) (K.neg (K.mul a' b)) := by
    rw [← e]; lib_ring
  rw [key]
  have p1 := pb K O b2 b2' β2 U' hβ2 hb2 hb2'
  have p2 := pb K O b2' b2 U' β2 hU' hb2' hb2
  have p3 := ThetaDErr2.neg_bnd K O _ _ (ThetaDErr2.mul_bnd K O a' β1 b ha' hb)
  exact add_bnd K O _ _ _ _ (add_bnd K O _ _ _ _ (add_bnd K O _ _ _ _ p1 p2) dE) p3

end ThetaDBound

#print axioms ThetaDBound.pb_up
#print axioms ThetaDBound.pb
#print axioms ThetaDBound.add_bnd
#print axioms ThetaDBound.tU_nn
#print axioms ThetaDBound.th4d_bound
