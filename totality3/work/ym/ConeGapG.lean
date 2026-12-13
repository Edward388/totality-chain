/-
  ym/ConeGapG — T45C-CL1-G-c step 1: a character-cone weight has small fluctuation, for every compact group.
  The SU(2) form is ym/ConeGap (|χ_n| ≤ n + 1).  For any finite family of irreducibles with dimensions d_i ≥ 0,
  levels l_i, class functions χ_i with |χ_i| ≤ d_i (the character bound |χ_ρ(g)| ≤ d_ρ) and coefficients in the
  cone 0 ≤ a_i ≤ A d_i y^{l_i}:
      |Σ_{i<L} a_i χ_i|  ≤  A Σ_{i<L} d_i² y^{l_i},
  the small-activity input of the strong-coupling gap once the non-trivial part (l_i ≥ 1) is summed and the
  dimension series Σ d_i² y^{l_i} is bounded (polynomial growth of dimensions).
    sum_abs    −Σ a_i g_i ≤ Σ a_i χ_i ≤ Σ a_i g_i for a_i ≥ 0, |χ_i| ≤ g_i
    cone_abs   the bound above
    tail_fac   Σ d_i² y^{m + l′_i} = y^m Σ d_i² y^{l′_i}
    cone_tail  on levels ≥ m: |Σ a_i χ_i| ≤ A y^m Σ d_i² y^{l′_i}
  Lean 4 core only, no axioms.
-/
import ym.ConeGap
import ym.FusionCone

namespace ConeGapG

open YMChain LinkIntegral ExpProdE

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem sum_abs (a g χ : Nat → R) (ha : ∀ i, O.le K.zero (a i))
    (hχ : ∀ i, O.le (K.neg (g i)) (χ i) ∧ O.le (χ i) (g i)) :
    ∀ n, O.le (K.neg (sumR K (fun i => K.mul (a i) (g i)) n)) (sumR K (fun i => K.mul (a i) (χ i)) n) ∧
      O.le (sumR K (fun i => K.mul (a i) (χ i)) n) (sumR K (fun i => K.mul (a i) (g i)) n)
  | 0 => by
    refine ⟨?_, O.le_refl _⟩
    show O.le (K.neg K.zero) K.zero
    have e : K.neg K.zero = K.zero := by
      have := DetChain.add_neg' K K.zero; rw [DetChain.add_zero'] at this; exact this
    rw [e]; exact O.le_refl _
  | n + 1 => by
    obtain ⟨l, u⟩ := sum_abs a g χ ha hχ n
    have l1 := O.mul_le_mul_right _ _ (a n) (hχ n).1 (ha n)
    have u1 := O.mul_le_mul_right _ _ (a n) (hχ n).2 (ha n)
    rw [DetChain.neg_mul_left] at l1
    constructor
    · show O.le (K.neg (K.add (sumR K (fun i => K.mul (a i) (g i)) n) (K.mul (a n) (g n))))
        (K.add (sumR K (fun i => K.mul (a i) (χ i)) n) (K.mul (a n) (χ n)))
      rw [ConeGap.neg_add K, K.mul_comm (a n), K.mul_comm (a n)]
      exact O.add_le_add _ _ _ _ l l1
    · show O.le (K.add (sumR K (fun i => K.mul (a i) (χ i)) n) (K.mul (a n) (χ n)))
        (K.add (sumR K (fun i => K.mul (a i) (g i)) n) (K.mul (a n) (g n)))
      rw [K.mul_comm (a n), K.mul_comm (a n)]
      exact O.add_le_add _ _ _ _ u u1

/-- **cone ⇒ small fluctuation**: |Σ a_i χ_i| ≤ A Σ d_i² y^{l_i} -/
theorem cone_abs (A y : R) (lev : Nat → Nat) (d a χ : Nat → R) (hd : ∀ i, O.le K.zero (d i))
    (ha0 : ∀ i, O.le K.zero (a i)) (ha : ∀ i, O.le (a i) (K.mul (K.mul A (d i)) (pwR K y (lev i))))
    (hχ : ∀ i, O.le (K.neg (d i)) (χ i) ∧ O.le (χ i) (d i)) (L : Nat) :
    O.le (K.neg (K.mul A (sumR K (fun i => K.mul (K.mul (d i) (d i)) (pwR K y (lev i))) L)))
        (sumR K (fun i => K.mul (a i) (χ i)) L) ∧
      O.le (sumR K (fun i => K.mul (a i) (χ i)) L)
        (K.mul A (sumR K (fun i => K.mul (K.mul (d i) (d i)) (pwR K y (lev i))) L)) := by
  obtain ⟨l, u⟩ := sum_abs K O a d χ ha0 hχ L
  have m : O.le (sumR K (fun i => K.mul (a i) (d i)) L)
      (sumR K (fun i => K.mul (K.mul (K.mul A (d i)) (pwR K y (lev i))) (d i)) L) :=
    FusionCone.sumR_mono K O _ _ (fun i => O.mul_le_mul_right _ _ _ (ha i) (hd i)) L
  have e : ∀ n, sumR K (fun i => K.mul (K.mul (K.mul A (d i)) (pwR K y (lev i))) (d i)) n =
      K.mul A (sumR K (fun i => K.mul (K.mul (d i) (d i)) (pwR K y (lev i))) n) := by
    intro n
    induction n with
    | zero => show K.zero = K.mul A K.zero; lib_ring
    | succ n ih =>
      show K.add (sumR K (fun i => K.mul (K.mul (K.mul A (d i)) (pwR K y (lev i))) (d i)) n)
          (K.mul (K.mul (K.mul A (d n)) (pwR K y (lev n))) (d n)) =
        K.mul A (K.add (sumR K (fun i => K.mul (K.mul (d i) (d i)) (pwR K y (lev i))) n)
          (K.mul (K.mul (d n) (d n)) (pwR K y (lev n))))
      rw [ih]
      generalize sumR K (fun i => K.mul (K.mul (d i) (d i)) (pwR K y (lev i))) n = s
      lib_ring
  rw [e] at m
  exact ⟨O.le_trans _ _ _ (ConeGap.neg_le K O _ _ m) l, O.le_trans _ _ _ u m⟩

/-- the non-trivial part (levels m + l′_i) carries the factor y^m -/
theorem tail_fac (y : R) (lev' : Nat → Nat) (d : Nat → R) (m : Nat) : ∀ L,
    sumR K (fun i => K.mul (K.mul (d i) (d i)) (pwR K y (m + lev' i))) L =
      K.mul (pwR K y m) (sumR K (fun i => K.mul (K.mul (d i) (d i)) (pwR K y (lev' i))) L)
  | 0 => by show K.zero = K.mul (pwR K y m) K.zero; lib_ring
  | L + 1 => by
    show K.add (sumR K (fun i => K.mul (K.mul (d i) (d i)) (pwR K y (m + lev' i))) L)
        (K.mul (K.mul (d L) (d L)) (pwR K y (m + lev' L))) =
      K.mul (pwR K y m) (K.add (sumR K (fun i => K.mul (K.mul (d i) (d i)) (pwR K y (lev' i))) L)
        (K.mul (K.mul (d L) (d L)) (pwR K y (lev' L))))
    rw [tail_fac y lev' d m L, GKS.pwR_add K y m (lev' L)]
    generalize sumR K (fun i => K.mul (K.mul (d i) (d i)) (pwR K y (lev' i))) L = s
    generalize pwR K y m = p
    generalize pwR K y (lev' L) = q
    lib_ring

/-- **cone ⇒ fluctuation ≤ A y^m D** on representations of level ≥ m, D = Σ d_i² y^{l_i − m} -/
theorem cone_tail (A y : R) (m : Nat) (lev' : Nat → Nat) (d a χ : Nat → R) (hd : ∀ i, O.le K.zero (d i))
    (ha0 : ∀ i, O.le K.zero (a i)) (ha : ∀ i, O.le (a i) (K.mul (K.mul A (d i)) (pwR K y (m + lev' i))))
    (hχ : ∀ i, O.le (K.neg (d i)) (χ i) ∧ O.le (χ i) (d i)) (L : Nat) :
    O.le (K.neg (K.mul A (K.mul (pwR K y m) (sumR K (fun i => K.mul (K.mul (d i) (d i)) (pwR K y (lev' i))) L))))
        (sumR K (fun i => K.mul (a i) (χ i)) L) ∧
      O.le (sumR K (fun i => K.mul (a i) (χ i)) L)
        (K.mul A (K.mul (pwR K y m) (sumR K (fun i => K.mul (K.mul (d i) (d i)) (pwR K y (lev' i))) L))) := by
  have c : O.le (K.neg (K.mul A (sumR K (fun i => K.mul (K.mul (d i) (d i)) (pwR K y (m + lev' i))) L)))
        (sumR K (fun i => K.mul (a i) (χ i)) L) ∧
      O.le (sumR K (fun i => K.mul (a i) (χ i)) L)
        (K.mul A (sumR K (fun i => K.mul (K.mul (d i) (d i)) (pwR K y (m + lev' i))) L)) :=
    cone_abs K O A y (fun i => m + lev' i) d a χ hd ha0 ha hχ L
  rw [tail_fac K y lev' d m L] at c
  exact c

end ConeGapG

#print axioms ConeGapG.sum_abs
#print axioms ConeGapG.cone_abs
#print axioms ConeGapG.tail_fac
#print axioms ConeGapG.cone_tail
