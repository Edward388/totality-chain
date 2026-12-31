/-
  lib/OrbitGen.lean — T46 shared library, cycle 621 (G380): orbit counting for any order (including composite) (general version of agent1 Orbit4·Orbit6).

  any commutative ring, τ^{q+1} = id, H∘τ = H, H vanishes at points of proper-divisor period (0 < d < q+1, τ^d x = x), sum invariant under τ:
    perB          whether x has a period d with 1 ≤ d ≤ k (Bool)
    perB_iff      perB x k = true ↔ ∃ d, 0 < d ∧ d ≤ k ∧ τ^d x = x
    count1'       the orbit of an x with no period has exactly one representative
    orbit_gen     Σ_x H x = Σ_{i ≤ q} Σ_x H x·[x orbit representative]
  Lean 4 core only, no axioms.
-/
import lib.E3Sim

namespace LibOrbitGen
open DetChain LibRing LibSum LibSemi LibLegSum LibOrbitP

variable {R : Type} (K : CRing R) {A : Type} (τ : A → A) (code : A → Nat) (q : Nat)

def perB (dec : DecidableEq A) (x : A) : Nat → Bool
  | 0 => false
  | d + 1 => cond (perB dec x d) true (decide (it τ (d + 1) x = x))

theorem perB_true (dec : DecidableEq A) (x : A) : ∀ k, perB τ dec x k = true → ∃ d, 0 < d ∧ d ≤ k ∧ it τ d x = x
  | 0, h => Bool.noConfusion h
  | k + 1, h => by
    have h' : cond (perB τ dec x k) true (decide (it τ (k + 1) x = x)) = true := h
    cases hb : perB τ dec x k
    · rw [hb] at h'
      exact ⟨k + 1, Nat.succ_pos k, Nat.le_refl _, of_decide_eq_true h'⟩
    · obtain ⟨d, h0, hd, e⟩ := perB_true dec x k hb
      exact ⟨d, h0, Nat.le_trans hd (Nat.le_succ k), e⟩

theorem perB_false (dec : DecidableEq A) (x : A) : ∀ k, perB τ dec x k = false → ∀ d, 0 < d → d ≤ k → it τ d x ≠ x
  | 0, _, d, h0, hd, _ => absurd (Nat.lt_of_lt_of_le h0 hd) (Nat.lt_irrefl 0)
  | k + 1, h, d, h0, hd, e => by
    have h' : cond (perB τ dec x k) true (decide (it τ (k + 1) x = x)) = false := h
    cases hb : perB τ dec x k
    · rw [hb] at h'
      cases Nat.lt_or_ge d (k + 1) with
      | inl hl => exact perB_false dec x k hb d h0 (Nat.le_of_lt_succ hl) e
      | inr hg =>
        have ed : d = k + 1 := Nat.le_antisymm hd hg
        rw [ed] at e
        rw [decide_eq_true e] at h'; exact Bool.noConfusion h'
    · rw [hb] at h'; exact Bool.noConfusion h'

theorem uniq' (hinj : ∀ u v, code u = code v → u = v) (hper : ∀ x, it τ (q + 1) x = x)
    (x : A) (i j : Nat) (hij : i < j) (hj : j < q + 1) (he : code (it τ i x) = code (it τ j x)) :
    ∃ d, 0 < d ∧ d < q + 1 ∧ it τ d x = x := by
  obtain ⟨d, hd⟩ := LibNatSub.le_ex (Nat.le_of_lt hij)
  have hy : it τ d (it τ i x) = it τ i x := by
    rw [← it_add, Nat.add_comm, ← hd]; exact (hinj _ _ he).symm
  have hd0 : 0 < d := by
    cases d with
    | zero => rw [Nat.add_zero] at hd; rw [hd] at hij; exact absurd hij (Nat.lt_irrefl _)
    | succ d' => exact Nat.succ_pos d'
  have hdq : d < q + 1 := Nat.lt_of_le_of_lt (by rw [hd]; exact Nat.le_add_left d i) hj
  obtain ⟨e, he'⟩ := LibNatSub.le_ex (Nat.le_of_lt (Nat.lt_trans hij hj))
  have h1 : it τ e (it τ i x) = x := by rw [← it_add, Nat.add_comm, ← he']; exact hper x
  refine ⟨d, hd0, hdq, ?_⟩
  calc it τ d x = it τ d (it τ e (it τ i x)) := by rw [h1]
    _ = it τ e (it τ d (it τ i x)) := (it_add τ d e _).symm.trans ((congrArg (fun k => it τ k (it τ i x)) (Nat.add_comm d e)).trans (it_add τ e d _))
    _ = x := by rw [hy, h1]

theorem count1' (hinj : ∀ u v, code u = code v → u = v) (hper : ∀ x, it τ (q + 1) x = x)
    (x : A) (hx : ∀ d, 0 < d → d < q + 1 → it τ d x ≠ x) :
    sum (toSemi K) (fun i => Ls K τ code q (it τ i x)) (rng (q + 1)) = K.one := by
  obtain ⟨i0, hi0, e0⟩ := mnf_att' q (fun i => code (it τ i x))
  have hpt : ∀ i, i ∈ rng (q + 1) → Ls K τ code q (it τ i x) = K.mul (indK (toSemi K) (decide (i = i0))) K.one := by
    intro i hi
    have hi' := LibBinom.mem_rng hi
    show indK (toSemi K) (decide (code (it τ i x) = mo τ code q (it τ i x))) = _
    rw [mo_it τ code q hper x i]
    have hm : mo τ code q x = code (it τ i0 x) := e0
    rw [hm, LibGS.decide_congr (p := code (it τ i x) = code (it τ i0 x)) (q := i = i0)
      (fun h => by
        cases Nat.lt_or_ge i i0 with
        | inl hl => obtain ⟨d, a, b, c⟩ := uniq' τ code q hinj hper x i i0 hl hi0 h; exact absurd c (hx d a b)
        | inr hg =>
          cases Nat.lt_or_ge i0 i with
          | inl hl => obtain ⟨d, a, b, c⟩ := uniq' τ code q hinj hper x i0 i hl hi' h.symm; exact absurd c (hx d a b)
          | inr hg' => exact Nat.le_antisymm hg' hg)
      (fun h => by rw [h])]
    generalize indK (toSemi K) (decide (i = i0)) = d; lib_ring
  rw [sum_ext_mem (toSemi K) _ _ _ hpt]
  exact LibDetKernel.pick_rng K (q + 1) i0 hi0 (fun _ => K.one)

/-- **Σ_x H x = Σ_{i ≤ q} Σ_x H x·[x orbit representative]** (any order q + 1). -/
theorem orbit_gen (els : List A) (hinj : ∀ u v, code u = code v → u = v) (hper : ∀ x, it τ (q + 1) x = x)
    (hperm : ∀ f : A → R, sum (toSemi K) f els = sum (toSemi K) (fun x => f (τ x)) els)
    (H : A → R) (hH : ∀ x, H (τ x) = H x) (hfixd : ∀ x d, 0 < d → d < q + 1 → it τ d x = x → H x = K.zero)
    (dec : DecidableEq A) :
    sum (toSemi K) H els
      = sum (toSemi K) (fun _ => sum (toSemi K) (fun x => K.mul (H x) (Ls K τ code q x)) els) (rng (q + 1)) := by
  have step1 : sum (toSemi K) H els
      = sum (toSemi K) (fun x => sum (toSemi K) (fun i => K.mul (H x) (Ls K τ code q (it τ i x))) (rng (q + 1))) els := by
    apply sum_ext (toSemi K); intro x
    refine Eq.trans ?_ (mul_sum (toSemi K) (H x) _ _)
    cases hb : perB τ dec x q with
    | true =>
      obtain ⟨d, h0, hd, e⟩ := perB_true τ dec x q hb
      rw [hfixd x d h0 (Nat.lt_succ_of_le hd) e]; show K.zero = K.mul K.zero _
      generalize sum (toSemi K) (fun i => Ls K τ code q (it τ i x)) (rng (q + 1)) = S; lib_ring
    | false =>
      rw [count1' K τ code q hinj hper x (fun d h0 hd => perB_false τ dec x q hb d h0 (Nat.le_of_lt_succ hd))]
      show H x = K.mul (H x) K.one; lib_ring
  rw [step1, sum_swap (toSemi K)]
  apply sum_ext (toSemi K); intro i
  refine Eq.trans (sum_ext (toSemi K) _ (fun x => (fun y => K.mul (H y) (Ls K τ code q y)) (it τ i x)) (fun x => by
    show K.mul (H x) _ = K.mul (H (it τ i x)) _; rw [H_it τ H hH x i]) _) ?_
  exact sum_it K τ els hperm (fun y => K.mul (H y) (Ls K τ code q y)) i

end LibOrbitGen

#print axioms LibOrbitGen.orbit_gen

#print axioms LibOrbitGen.perB_true
#print axioms LibOrbitGen.perB_false
#print axioms LibOrbitGen.uniq'
#print axioms LibOrbitGen.count1'
