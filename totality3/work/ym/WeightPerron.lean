/-
  ym/WeightPerron — T45, G79 (a): the flowed SU(2) weight makes every transfer-matrix entry strictly positive, so the
  strict Perron gap of YMChain.perron_gap applies. If T i j = 1 + Σ_{n≥1} a_n^{(j′)} χ^{ij}_n with the flowed
  activities a^{(j′)} = mkIt L a j′ (1 :: a ∈ Cone(2⁻⁸)) and character values |χ^{ij}_n| ≤ n + 1, then
  T i j ≥ 1 − 2^{-(16j′+29)} ≥ 1/2 > 0 for all i, j (WeightPosJ.weight_pos_j), and every eigenvalue μ ≠ λ of T
  on a finite index set has |μ| < λ. Lean 4 core only, no axioms.
-/
import ym.WeightPosJ
import ym.TripleE

namespace WeightPerron

open YMChain LinkIntegral SU2Char ConeBound MigdalCone

variable {R : Type} (K : DetChain.CRing R) (O : ORing K) (F : OField.OF K O)

/-- 0 ≤ h ≤ 1 ⇒ h^{m+1} ≤ h -/
theorem pw_le_self (h1 : O.le K.zero K.one) (h : R) (h0 : O.le K.zero h) (hl : O.le h K.one) :
    ∀ m, O.le (pwR K h (m + 1)) h
  | 0 => TripleE.le_of_eq' K O _ _ (by show K.mul K.one h = h; lib_ring)
  | m + 1 => by
    show O.le (K.mul (pwR K h (m + 1)) h) h
    have a := O.mul_le_mul_right _ _ h (pw_le_self h1 h h0 hl m) h0
    have b := O.mul_le_mul_right _ _ h hl h0
    exact O.le_trans _ _ _ a (O.le_trans _ _ _ b (TripleE.le_of_eq' K O _ _ (by lib_ring)))

/-- **every entry of the flowed transfer matrix is ≥ h (= 1/2), hence Pos** -/
theorem entry_pos (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (h : R) (hh : K.add h h = K.one)
    (h0 : O.le K.zero h) (a : List R) (ha : Bd K O (pwR K h 8) 0 (K.one :: a)) (L j : Nat) (χ : Nat → R)
    (hχ : ∀ n, O.le (K.neg (cN K (n + 1))) (χ n) ∧ O.le (χ n) (cN K (n + 1))) :
    Pos K O (K.add K.one (SU2Char.dot K 1 (mkIt K O F L a j) χ)) := by
  have hl : O.le h K.one := by
    have := O.add_le_add _ _ _ _ (O.le_refl h) h0; rw [DetChain.add_zero', hh] at this; exact this
  have w := WeightPosJ.weight_pos_j K O F h1 h10 h hh h0 a ha L j χ hχ
  have p := pw_le_self K O h1 h h0 hl (16 * j + 28)
  -- 1 − h^{16j+29} ≥ 1 − h = h
  have s : O.le h (K.add K.one (K.neg (pwR K h (16 * j + 29)))) := by
    have q := O.add_le_add _ _ _ _ (O.le_refl (K.add K.one (K.neg (pwR K h (16 * j + 29))))) p
    have e1 : K.add (K.add K.one (K.neg (pwR K h (16 * j + 29)))) (pwR K h (16 * j + 28 + 1))
        = K.one := by rw [show 16 * j + 28 + 1 = 16 * j + 29 by lib_nat]; lib_ring
    rw [e1] at q
    have r := O.add_le_add _ _ _ _ q (O.le_refl (K.neg h))
    have eh : h = K.add K.one (K.neg h) := by rw [← hh]; lib_ring
    exact O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ eh) (O.le_trans _ _ _ r (TripleE.le_of_eq' K O _ _ (by lib_ring)))
  have ge := O.le_trans _ _ _ s w.1
  have hne : h ≠ K.zero := fun e => h10 (by rw [← hh, e]; lib_ring)
  refine ⟨w.2.2, fun e => hne (O.le_antisymm _ _ (by rw [e] at ge; exact ge) h0)⟩

/-- **strict Perron gap for the flowed transfer matrix** (finite index set a₀ :: rest) -/
theorem flowed_gap (A : AbsLaws K O) (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (h : R) (hh : K.add h h = K.one)
    (h0 : O.le K.zero h) (a : List R) (ha : Bd K O (pwR K h 8) 0 (K.one :: a)) (L j : Nat)
    (χ : Nat → Nat → Nat → R) (hχ : ∀ i k n, O.le (K.neg (cN K (n + 1))) (χ i k n) ∧ O.le (χ i k n) (cN K (n + 1)))
    (u w : Nat → R) (lam mu : R) (a0 : Nat) (rest : List Nat) (hu : ∀ i, Pos K O (u i))
    (heu : ∀ i, sumK K (fun k => K.mul (K.add K.one (SU2Char.dot K 1 (mkIt K O F L a j) (χ i k))) (u k)) (a0 :: rest) = K.mul lam (u i))
    (hew : ∀ i, sumK K (fun k => K.mul (K.add K.one (SU2Char.dot K 1 (mkIt K O F L a j) (χ i k))) (w k)) (a0 :: rest) = K.mul mu (w i))
    (i0 : Nat) (hi0 : memL i0 (a0 :: rest)) (hw0 : w i0 ≠ K.zero) (hne : mu ≠ lam) :
    O.le (A.abs mu) lam ∧ A.abs mu ≠ lam :=
  perron_gap K O A (fun i k => K.add K.one (SU2Char.dot K 1 (mkIt K O F L a j) (χ i k))) u w lam mu a0 rest
    (fun i k => entry_pos K O F h1 h10 h hh h0 a ha L j (χ i k) (hχ i k)) hu heu hew i0 hi0 hw0 hne

end WeightPerron

#print axioms WeightPerron.pw_le_self
#print axioms WeightPerron.entry_pos
#print axioms WeightPerron.flowed_gap
