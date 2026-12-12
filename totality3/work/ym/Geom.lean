/-
  ym/Geom — T45, cycle 87 (Lad5 step 6): natural-number casts and the geometric tail.

    natR_add, natR_mul, natR_pow, natR_mono      casts of ℕ into the ordered ring
    geom_tail        0 ≤ r ≤ 1:  (1 − r) · Σ_{K ≤ k < N} r^k ≤ r^K
    shell_bound      if every y ∈ ys has K ≤ sh y < N and the k-th shell has at most s β^k elements, then
                     Σ_{y ∈ ys} C u^{sh y} ≤ C s Σ_{K ≤ k < N} (u β)^k
  With β = Dg + 2 (BallSize) and r = u(Dg + 2) < 1 at strong coupling, the total change of ⟨O⟩ when plaquettes outside
  the K-ball are added is at most κ C s r^K/(1 − r), uniformly in the final volume.

  Lean 4 core only, proofs by hand, no axioms.
-/
import ym.ShellSum

namespace Geom

open YMChain LinkIntegral Indep Signed ShellSum Closure

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem natR_add (a : Nat) : ∀ b, natR K (a + b) = K.add (natR K a) (natR K b)
  | 0 => by show natR K a = K.add (natR K a) K.zero; rw [DetChain.add_zero']
  | b + 1 => by show K.add (natR K (a + b)) K.one = K.add (natR K a) (K.add (natR K b) K.one); rw [natR_add a b, K.add_assoc]

theorem natR_mul (a : Nat) : ∀ b, natR K (a * b) = K.mul (natR K a) (natR K b)
  | 0 => (DetChain.mul_zero K _).symm
  | b + 1 => by
    show natR K (a * b + a) = K.mul (natR K a) (K.add (natR K b) K.one)
    rw [natR_add, natR_mul a b, K.distrib, K.mul_comm (natR K a) K.one, K.one_mul]

theorem natR_pow (a : Nat) : ∀ k, natR K (a ^ k) = pwR K (natR K a) k
  | 0 => by show K.add K.zero K.one = K.one; rw [K.zero_add]
  | k + 1 => by show natR K (a ^ k * a) = K.mul (pwR K (natR K a) k) (natR K a); rw [natR_mul, natR_pow a k]

theorem natR_nn (h1 : O.le K.zero K.one) : ∀ a, O.le K.zero (natR K a)
  | 0 => O.le_refl _
  | a + 1 => by have := O.add_le_add _ _ _ _ (natR_nn h1 a) h1; rw [K.zero_add] at this; exact this

theorem natR_mono (h1 : O.le K.zero K.one) (a b : Nat) (h : a ≤ b) : O.le (natR K a) (natR K b) := by
  obtain ⟨c, e⟩ := Nat.le.dest h
  rw [← e, natR_add]
  have := O.add_le_add _ _ _ _ (O.le_refl (natR K a)) (natR_nn K O h1 c)
  rw [DetChain.add_zero'] at this; exact this

/-- `Σ_{K ≤ k < N} r^k` -/
def tail (r : R) (Kk : Nat) : Nat → R
  | 0 => K.zero
  | N + 1 => K.add (tail r Kk N) (if Kk ≤ N then pwR K r N else K.zero)

theorem tail_zero (r : R) (Kk : Nat) : ∀ N, N ≤ Kk → tail K r Kk N = K.zero
  | 0, _ => rfl
  | N + 1, h => by
    show K.add (tail K r Kk N) (if Kk ≤ N then pwR K r N else K.zero) = K.zero
    rw [tail_zero r Kk N (Nat.le_of_succ_le h), MaskSum.ineg (fun h' => Nat.not_succ_le_self N (Nat.le_trans h h')), K.zero_add]

/-- **Geometric tail.** -/
theorem geom_tail (h1 : O.le K.zero K.one) (r : R) (hr0 : O.le K.zero r) (hr1 : O.le r K.one) (Kk : Nat) :
    ∀ N, O.le (K.mul (K.add K.one (K.neg r)) (tail K r Kk N)) (pwR K r Kk) := by
  -- (1 − r) Σ_{K≤k<N} r^k = r^K − r^N (N ≥ K) or 0
  have key : ∀ N, K.add (K.mul (K.add K.one (K.neg r)) (tail K r Kk N)) (if Kk ≤ N then pwR K r N else pwR K r Kk)
      = pwR K r Kk := by
    intro N
    induction N with
    | zero =>
      show K.add (K.mul _ K.zero) (if Kk ≤ 0 then pwR K r 0 else pwR K r Kk) = _
      rw [DetChain.mul_zero, K.zero_add]
      by_cases e : Kk ≤ 0
      · rw [MaskSum.ip e, Nat.le_zero.mp e]
      · rw [MaskSum.ineg e]
    | succ N ih =>
      show K.add (K.mul (K.add K.one (K.neg r)) (K.add (tail K r Kk N) (if Kk ≤ N then pwR K r N else K.zero)))
        (if Kk ≤ N + 1 then pwR K r (N + 1) else pwR K r Kk) = _
      by_cases e : Kk ≤ N
      · rw [MaskSum.ip e, MaskSum.ip (Nat.le_succ_of_le e)] at *
        rw [K.distrib, K.add_assoc, ← ih]
        congr 1
        -- (1 − r) r^N + r^{N+1} = r^N
        show K.add (K.mul (K.add K.one (K.neg r)) (pwR K r N)) (K.mul (pwR K r N) r) = pwR K r N
        rw [DetChain.right_distrib, K.one_mul, neg_mul', K.mul_comm r, K.add_assoc, K.add_comm (K.neg _), K.add_neg,
          DetChain.add_zero']
      · have tz : tail K r Kk N = K.zero := tail_zero K r Kk N (Nat.le_of_lt (Nat.lt_of_not_le e))
        rw [MaskSum.ineg e, tz, DetChain.add_zero', DetChain.mul_zero, K.zero_add]
        by_cases e2 : Kk ≤ N + 1
        · rw [MaskSum.ip e2, Nat.le_antisymm e2 (Nat.lt_of_not_le e)]
        · rw [MaskSum.ineg e2]
  intro N
  have := key N
  have hp : O.le K.zero (if Kk ≤ N then pwR K r N else pwR K r Kk) := by
    by_cases e : Kk ≤ N
    · rw [MaskSum.ip e]; exact AreaLower.pw_nn K O r hr0 h1 N
    · rw [MaskSum.ineg e]; exact AreaLower.pw_nn K O r hr0 h1 Kk
  have a := O.add_le_add _ _ _ _ (O.le_refl (K.mul (K.add K.one (K.neg r)) (tail K r Kk N))) hp
  rw [DetChain.add_zero', this] at a
  exact a

theorem rng_tail (r c : R) (Kk : Nat) : ∀ N,
    sumK K (fun k => if Kk ≤ k then K.mul c (pwR K r k) else K.zero) (rng N) = K.mul c (tail K r Kk N)
  | 0 => (DetChain.mul_zero K c).symm
  | N + 1 => by
    show sumK K _ (rng N ++ [N]) = K.mul c (K.add (tail K r Kk N) (if Kk ≤ N then pwR K r N else K.zero))
    rw [MaskSum.sumK_app, rng_tail r c Kk N, K.distrib]
    congr 1
    show K.add (if Kk ≤ N then K.mul c (pwR K r N) else K.zero) K.zero = _
    rw [DetChain.add_zero']
    by_cases e : Kk ≤ N
    · rw [MaskSum.ip e, MaskSum.ip e]
    · rw [MaskSum.ineg e, MaskSum.ineg e, DetChain.mul_zero]

theorem ccount_zero (sh : Nat → Nat) (k : Nat) : ∀ ys : List Nat, (∀ y, memL y ys → sh y ≠ k) → ccount sh k ys = 0
  | [], _ => rfl
  | y :: ys, h => by
    show cnt (decide (sh y = k) :: _) = 0
    rw [decide_eq_false (h y (Or.inl rfl))]
    exact ccount_zero sh k ys (fun y' hy' => h y' (Or.inr hy'))

/-- **Shell bound.** -/
theorem shell_bound (h1 : O.le K.zero K.one) (C u : R) (hC : O.le K.zero C) (hu : O.le K.zero u)
    (sh : Nat → Nat) (Kk N s β : Nat) (ys : List Nat)
    (hsh : ∀ y, memL y ys → Kk ≤ sh y ∧ sh y < N) (hcnt : ∀ k, ccount sh k ys ≤ s * β ^ k) :
    O.le (sumK K (fun y => K.mul C (pwR K u (sh y))) ys)
      (K.mul (K.mul C (natR K s)) (tail K (K.mul u (natR K β)) Kk N)) := by
  rw [group_sum K (fun k => K.mul C (pwR K u k)) sh N ys (fun y hy => (hsh y hy).2), ← rng_tail K]
  refine MaskSum.sumK_le K O _ _ (rng N) (fun k _ => ?_)
  by_cases e : Kk ≤ k
  · rw [MaskSum.ip e]
    have hm := natR_mono K O h1 _ _ (hcnt k)
    rw [natR_mul, natR_pow] at hm
    have t := O.mul_le_mul_right _ _ _ hm (O.mul_nonneg _ _ hC (AreaLower.pw_nn K O u hu h1 k))
    rw [K.mul_comm (natR K (ccount sh k ys)), K.mul_comm (K.mul (natR K s) (pwR K (natR K β) k))] at t
    have mul4 : ∀ a b c d : R, K.mul (K.mul a b) (K.mul c d) = K.mul (K.mul a c) (K.mul b d) := fun a b c d => by
      rw [K.mul_assoc, ← K.mul_assoc b c d, K.mul_comm b c, K.mul_assoc c b d, ← K.mul_assoc]
    refine O.le_trans _ _ _ t ?_
    rw [GKS2.pwR_mul, mul4]
    exact O.le_refl _
  · rw [MaskSum.ineg e, ccount_zero sh k ys (fun y hy h => e (h ▸ (hsh y hy).1))]
    show O.le (K.mul (K.mul C (pwR K u k)) K.zero) K.zero
    rw [DetChain.mul_zero]; exact O.le_refl _

end Geom

#print axioms Geom.natR_pow
#print axioms Geom.natR_mono
#print axioms Geom.geom_tail
#print axioms Geom.shell_bound
