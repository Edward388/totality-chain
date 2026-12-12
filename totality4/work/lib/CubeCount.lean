/-
  lib/CubeCount.lean — T46 shared library, cycle 49: number of cube roots (p ≡ 1 mod 3).

  p = 2m + 3 prime, p − 1 = 3e, 𝔽_p = LibMod.znR (k m), counts are natural-number sums (over allZN):
    cube_factor        ω³ = 1, 1 + ω + ω² = 0 ⇒ x³ − b³ = (x − b)(x − bω)(x − bω²)
    count_zero         #{x : x³ = 0} = 1
    count_cube         b ≠ 0 ⇒ #{x : x³ = b³} = 3
    count_noncube      (∀ b, b³ ≠ c) ⇒ #{x : x³ = c} = 0
    count_by_chi       c ≠ 0 ⇒ #{x : x³ = c} = 3·[χ₃(c) = 1]        (via CubicCrit)
  (Point count of y² = x³ + D: Σ_y #{x : x³ = y² − D}.)

  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.CubicCrit
import lib.LinComb

namespace LibCubeCount
open DetChain LibRing LibSum LibSemi LibMod LibZp LibEulerCrit LibLegSum LibDist LibCubic LibCubicCrit

variable (m e : Nat) (hp : Prime1 (k m)) (he : k m = 3 * e)

/-- Cube counting. -/
abbrev cntCube (c : ZN (k m)) : Nat := sum natS (fun x => indK natS (decide (pw (F m) x 3 = c))) (allZN m)

theorem cube_factor (ω b x : ZN (k m)) (h1 : (F m).add ((F m).add (F m).one ω) ((F m).mul ω ω) = (F m).zero) :
    (F m).mul ((F m).mul (sub (F m) x b) (sub (F m) x ((F m).mul b ω))) (sub (F m) x ((F m).mul b ((F m).mul ω ω)))
      = sub (F m) (pw (F m) x 3) (pw (F m) b 3) := by
  let K := F m
  -- s = 1+ω+ω²: (x−b)(x−bω)(x−bω²) − (x³ − b³) = s·(−b x² + b² ω x + b³ (1 − ω))
  show K.mul (K.mul (sub K x b) (sub K x (K.mul b ω))) (sub K x (K.mul b (K.mul ω ω)))
    = sub K (K.mul (K.mul (K.mul K.one x) x) x) (K.mul (K.mul (K.mul K.one b) b) b)
  lib_lc K [h1] [K.add (K.add (K.neg (K.mul b (K.mul x x))) (K.mul (K.mul (K.mul b b) ω) x)) (K.mul (K.mul (K.mul b b) b) (sub K K.one ω))]

include hp

theorem count_zero : cntCube m (F m).zero = 1 := by
  have e : ∀ x, indK natS (decide (pw (F m) x 3 = (F m).zero)) = indK natS (decide (x = (F m).zero)) := by
    intro x
    rw [LibGS.decide_congr (p := pw (F m) x 3 = (F m).zero) (q := x = (F m).zero)
      (fun h => by
        have h' : (F m).mul ((F m).mul ((F m).mul (F m).one x) x) x = (F m).zero := h
        cases zp_noZD (k m) hp _ _ h' with
        | inr h2 => exact h2
        | inl h2 => cases zp_noZD (k m) hp _ _ h2 with
          | inr h3 => exact h3
          | inl h3 => cases zp_noZD (k m) hp _ _ h3 with
            | inr h4 => exact h4
            | inl h4 => exact absurd h4 (one_ne_zero' m))
      (fun h => by rw [h]; show (F m).mul ((F m).mul ((F m).mul (F m).one (F m).zero) (F m).zero) (F m).zero = (F m).zero; lib_ring)]
  unfold cntCube
  rw [sum_ext natS _ _ e]
  exact onehot_allZN m natS _

omit hp in
theorem count_noncube (c : ZN (k m)) (hc : ∀ b, pw (F m) b 3 ≠ c) : cntCube m c = 0 := by
  have e : ∀ x, indK natS (decide (pw (F m) x 3 = c)) = 0 := by intro x; rw [decide_eq_false (hc x)]; rfl
  unfold cntCube
  rw [sum_ext natS _ _ e]; exact sum_zero natS _

include he

theorem count_cube (b : ZN (k m)) (hb : b ≠ (F m).zero) : cntCube m (pw (F m) b 3) = 3 := by
  let K := F m
  obtain ⟨g, hg0, hg⟩ := chi3_nontrivial m e hp he
  obtain ⟨h3, h1⟩ := omega_props m e hp he g hg0 hg
  generalize chi3 m e g = ω at h3 h1 hg
  -- the three roots are distinct
  have nz : ∀ u v : ZN (k m), u ≠ K.zero → v ≠ K.zero → K.mul u v ≠ K.zero := fun u v hu hv e0 => by
    cases zp_noZD (k m) hp u v e0 with
    | inl h => exact hu h
    | inr h => exact hv h
  have ω0 : ω ≠ K.zero := by
    intro e0; apply one_ne_zero' m; rw [← h3, e0]; show K.mul (K.mul (K.mul K.one K.zero) K.zero) K.zero = K.zero; lib_ring
  have ω1 : sub K ω K.one ≠ K.zero := fun e0 => hg (LibVieta.sub_zero_eq K _ _ e0)
  have ω2 : sub K (K.mul ω ω) K.one ≠ K.zero := by
    intro e0
    -- ω² = 1 ⇒ ω = ω³ / ω² … : ω = ω·ω² = ω³ = 1
    have : ω = K.one := by
      have hω2 := LibVieta.sub_zero_eq K _ _ e0
      calc ω = K.mul ω (K.mul ω ω) := by rw [hω2]; lib_ring
        _ = pw K ω 3 := by show _ = K.mul (K.mul (K.mul K.one ω) ω) ω; lib_ring
        _ = K.one := h3
    exact hg this
  have ω12 : sub K (K.mul ω ω) ω ≠ K.zero := by
    rw [show sub K (K.mul ω ω) ω = K.mul ω (sub K ω K.one) by lib_ring]; exact nz _ _ ω0 ω1
  have d01 : b ≠ (K.mul b ω) := fun e0 => nz _ _ hb ω1 (by show K.mul b (sub K ω K.one) = K.zero; rw [show K.mul b (sub K ω K.one) = sub K (K.mul b ω) b by lib_ring, ← e0]; lib_ring)
  have d02 : b ≠ (K.mul b (K.mul ω ω)) := fun e0 => nz _ _ hb ω2 (by rw [show K.mul b (sub K (K.mul ω ω) K.one) = sub K (K.mul b (K.mul ω ω)) b by lib_ring, ← e0]; lib_ring)
  have d12 : (K.mul b ω) ≠ (K.mul b (K.mul ω ω)) := fun e0 => nz _ _ hb ω12 (by rw [show K.mul b (sub K (K.mul ω ω) ω) = sub K (K.mul b (K.mul ω ω)) (K.mul b ω) by lib_ring, ← e0]; lib_ring)
  have e : ∀ x, indK natS (decide (pw K x 3 = pw K b 3))
      = indK natS (decide (x = b)) + indK natS (decide (x = (K.mul b ω))) + indK natS (decide (x = (K.mul b (K.mul ω ω)))) := by
    intro x
    have fac := cube_factor m ω b x h1
    have iff3 : pw K x 3 = pw K b 3 ↔ (x = b ∨ x = (K.mul b ω) ∨ x = (K.mul b (K.mul ω ω))) := by
      constructor
      · intro h
        have h0 : K.mul (K.mul (sub K x b) (sub K x (K.mul b ω))) (sub K x (K.mul b (K.mul ω ω))) = K.zero := by rw [fac, h]; lib_ring
        cases zp_noZD (k m) hp _ _ h0 with
        | inr h2 => exact Or.inr (Or.inr (LibVieta.sub_zero_eq K _ _ h2))
        | inl h2 => cases zp_noZD (k m) hp _ _ h2 with
          | inl h3 => exact Or.inl (LibVieta.sub_zero_eq K _ _ h3)
          | inr h3 => exact Or.inr (Or.inl (LibVieta.sub_zero_eq K _ _ h3))
      · intro h
        have h0 : K.mul (K.mul (sub K x b) (sub K x (K.mul b ω))) (sub K x (K.mul b (K.mul ω ω))) = K.zero := by
          rcases h with h | h | h <;> rw [h] <;> lib_ring
        have := fac.symm.trans h0
        exact LibVieta.sub_zero_eq K _ _ this
    by_cases hx0 : x = b
    · rw [decide_eq_true (iff3.2 (Or.inl hx0)), decide_eq_true hx0,
        decide_eq_false (fun h => d01 (hx0.symm.trans h)), decide_eq_false (fun h => d02 (hx0.symm.trans h))]; rfl
    · by_cases hx1 : x = (K.mul b ω)
      · rw [decide_eq_true (iff3.2 (Or.inr (Or.inl hx1))), decide_eq_false hx0, decide_eq_true hx1,
          decide_eq_false (fun h => d12 (hx1.symm.trans h))]; rfl
      · by_cases hx2 : x = (K.mul b (K.mul ω ω))
        · rw [decide_eq_true (iff3.2 (Or.inr (Or.inr hx2))), decide_eq_false hx0, decide_eq_false hx1, decide_eq_true hx2]; rfl
        · rw [decide_eq_false (fun h => by
              rcases iff3.1 h with h' | h' | h'
              · exact hx0 h'
              · exact hx1 h'
              · exact hx2 h'), decide_eq_false hx0, decide_eq_false hx1, decide_eq_false hx2]; rfl
  show sum natS (fun x => indK natS (decide (pw K x 3 = pw K b 3))) (allZN m) = 3
  rw [sum_ext natS _ _ e]
  have s1 : sum natS (fun x => indK natS (decide (x = b)) + indK natS (decide (x = (K.mul b ω))) + indK natS (decide (x = (K.mul b (K.mul ω ω))))) (allZN m)
      = sum natS (fun x => indK natS (decide (x = b)) + indK natS (decide (x = (K.mul b ω)))) (allZN m)
        + sum natS (fun x => indK natS (decide (x = (K.mul b (K.mul ω ω))))) (allZN m) := sum_add natS _ _ _
  have s2 : sum natS (fun x => indK natS (decide (x = b)) + indK natS (decide (x = (K.mul b ω)))) (allZN m)
      = sum natS (fun x => indK natS (decide (x = b))) (allZN m) + sum natS (fun x => indK natS (decide (x = (K.mul b ω)))) (allZN m) :=
    sum_add natS _ _ _
  rw [s1, s2]
  rw [show sum natS (fun x => indK natS (decide (x = b))) (allZN m) = 1 from onehot_allZN m natS b,
    show sum natS (fun x => indK natS (decide (x = (K.mul b ω)))) (allZN m) = 1 from onehot_allZN m natS (K.mul b ω),
    show sum natS (fun x => indK natS (decide (x = (K.mul b (K.mul ω ω))))) (allZN m) = 1 from onehot_allZN m natS (K.mul b (K.mul ω ω))]

/-- c ≠ 0 ⇒ #{x : x³ = c} = 3·[χ₃(c) = 1]. -/
theorem count_by_chi (c : ZN (k m)) (hc : c ≠ (F m).zero) :
    cntCube m c = 3 * indK natS (decide (chi3 m e c = (F m).one)) := by
  by_cases h : chi3 m e c = (F m).one
  · obtain ⟨b, hb⟩ := (cubic_criterion m e hp he c hc).1 h
    have hb0 : b ≠ (F m).zero := by
      intro e0; apply hc; rw [← hb, e0]; show (F m).mul (pw (F m) (F m).zero 2) (F m).zero = (F m).zero; lib_ring
    rw [decide_eq_true h, ← hb, count_cube m e hp he b hb0]; rfl
  · rw [decide_eq_false h, count_noncube m c (fun b hb => h ((cubic_criterion m e hp he c hc).2 ⟨b, hb⟩))]; rfl

end LibCubeCount

#print axioms LibCubeCount.cube_factor
#print axioms LibCubeCount.count_zero
#print axioms LibCubeCount.count_cube
#print axioms LibCubeCount.count_noncube
#print axioms LibCubeCount.count_by_chi
