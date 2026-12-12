/-
  ym/CSGap — T45C-g5 step a: the transfer-matrix gap from reflection positivity and clustering, without an
  eigenvector.  In an Archimedean ordered ring, let c n = ⟨v, Tⁿ v⟩ be the correlation sequence of a vector v of the
  reflection-positivity space (c n = ⟨θF · τₙ F⟩ on the lattice).  Reflection positivity gives the Cauchy–Schwarz
  inequality c(m)² ≤ c(0) · c(2m); clustering of v (v orthogonal to the vacuum) gives c(n) ≤ C uⁿ c(0).  Then
      c(1) ≤ u · c(0),
  i.e. ⟨v, T v⟩ ≤ u ⟨v, v⟩: the transfer matrix has norm at most u on the complement of the vacuum, so the energy
  −log u is a lower bound for the mass gap.  Proof: iterating Cauchy–Schwarz along 2ᵏ gives
  c(1)^{2ᵏ} ≤ c(0)^{2ᵏ−1} c(2ᵏ) ≤ C (u c(0))^{2ᵏ}, and a bound λᴺ ≤ C bᴺ along the sequence N = 2ᵏ fixes λ ≤ b
  (SpecGap.lower_pow and the Archimedean property).
    ee, ee_succ, ee_ge           the exponents 2ᵏ − 1 without subtraction
    sq_mono, pw_mul              0 ≤ x ≤ y ⇒ x² ≤ y²; (ab)ⁿ = aⁿbⁿ
    cs_iter                      c(1)^{ee k + 1} ≤ c(0)^{ee k} · c(ee k + 1)
    rate_sub                     λ^{ee k + 1} ≤ C b^{ee k + 1} for all k ⇒ λ ≤ b
    cs_err                       the same with an error: Q(b, −a) ≥ −E ⇒ a(ac − b²) ≥ −E
    cs_quad                      Q(x, y) = a x² + 2bxy + c y² ≥ 0 at (b, −a), a > 0 ⇒ b² ≤ ac
    cs_gap                       the statement above
    cs_fin                       finite-volume form: CS up to 2^{k−1}, clustering at 2ᵏ ⇒ c(1)^{2ᵏ} ≤ C (u c(0))^{2ᵏ}
  Lean 4 core only, no axioms.
-/
import ym.SpecGap
import ym.GKS
import ym.Geom
import lib.RingTac
import ym.AreaLower

namespace CSGap

open YMChain LinkIntegral Indep

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

/-- `ee k = 2ᵏ − 1`. -/
def ee : Nat → Nat
  | 0 => 0
  | k + 1 => ee k + ee k + 1

theorem ee_succ (k : Nat) : ee (k + 1) + 1 = (ee k + 1) + (ee k + 1) := by
  show ee k + ee k + 1 + 1 = (ee k + 1) + (ee k + 1)
  exact congrArg Nat.succ (Nat.succ_add (ee k) (ee k)).symm

theorem ee_ge : ∀ k, k ≤ ee k
  | 0 => Nat.le_refl 0
  | k + 1 => Nat.succ_le_succ (Nat.le_trans (ee_ge k) (Nat.le_add_left _ _))

theorem sq_mono (x y : R) (hx : O.le K.zero x) (hxy : O.le x y) : O.le (K.mul x x) (K.mul y y) := by
  have hy : O.le K.zero y := O.le_trans _ _ _ hx hxy
  have a := O.mul_le_mul_right _ _ _ hxy hx
  have b := O.mul_le_mul_right _ _ _ hxy hy
  rw [K.mul_comm x y] at b
  exact O.le_trans _ _ _ a b

theorem pw_mul (a b : R) : ∀ n, pwR K (K.mul a b) n = K.mul (pwR K a n) (pwR K b n)
  | 0 => by show K.one = K.mul K.one K.one; rw [K.one_mul]
  | n + 1 => by
    show K.mul (pwR K (K.mul a b) n) (K.mul a b) = K.mul (K.mul (pwR K a n) a) (K.mul (pwR K b n) b)
    rw [pw_mul a b n]; lib_ring

/-- **Iterated Cauchy–Schwarz.** -/
theorem cs_iter (h1 : O.le K.zero K.one) (c : Nat → R) (hq : O.le K.zero (c 0)) (hl : O.le K.zero (c 1))
    (Kt : Nat) (hcs : ∀ j, j < Kt → O.le (K.mul (c (ee j + 1)) (c (ee j + 1))) (K.mul (c 0) (c ((ee j + 1) + (ee j + 1))))) :
    ∀ k, k ≤ Kt → O.le (pwR K (c 1) (ee k + 1)) (K.mul (pwR K (c 0) (ee k)) (c (ee k + 1)))
  | 0, _ => O.le_refl _
  | k + 1, hk => by
    have ih := cs_iter h1 c hq hl Kt hcs k (Nat.le_of_lt hk)
    rw [ee_succ, GKS.pwR_add]
    have hP : O.le K.zero (pwR K (c 1) (ee k + 1)) := AreaLower.pw_nn K O _ hl h1 _
    have s1 := sq_mono K O _ _ hP ih
    have hQ : O.le K.zero (K.mul (pwR K (c 0) (ee k)) (pwR K (c 0) (ee k))) :=
      O.mul_nonneg _ _ (AreaLower.pw_nn K O _ hq h1 _) (AreaLower.pw_nn K O _ hq h1 _)
    have s2 := O.mul_le_mul_right _ _ _ (hcs k hk) hQ
    refine O.le_trans _ _ _ s1 ?_
    have e1 : K.mul (K.mul (pwR K (c 0) (ee k)) (c (ee k + 1))) (K.mul (pwR K (c 0) (ee k)) (c (ee k + 1))) =
        K.mul (K.mul (c (ee k + 1)) (c (ee k + 1))) (K.mul (pwR K (c 0) (ee k)) (pwR K (c 0) (ee k))) := by
      lib_ring
    have e2 : pwR K (c 0) (ee (k + 1)) = K.mul (K.mul (pwR K (c 0) (ee k)) (pwR K (c 0) (ee k))) (c 0) := by
      show K.mul (pwR K (c 0) (ee k + ee k)) (c 0) = _
      rw [GKS.pwR_add]
    rw [e1, e2]
    have e3 : K.mul (K.mul (c 0) (c ((ee k + 1) + (ee k + 1)))) (K.mul (pwR K (c 0) (ee k)) (pwR K (c 0) (ee k))) =
        K.mul (K.mul (K.mul (pwR K (c 0) (ee k)) (pwR K (c 0) (ee k))) (c 0)) (c ((ee k + 1) + (ee k + 1))) := by
      lib_ring
    rw [← e3]; exact s2

/-- **A bound along the doubling sequence fixes the rate.** -/
theorem rate_sub (h1 : O.le K.zero K.one)
    (harch : ∀ δ M : R, O.le K.zero δ → (∀ n, O.le (K.mul (natR K n) δ) M) → δ = K.zero)
    (lam b C : R) (hb : O.le K.zero b) (hb0 : b ≠ K.zero)
    (hk : ∀ k, O.le (pwR K lam (ee k + 1)) (K.mul C (pwR K b (ee k + 1)))) : O.le lam b := by
  cases O.le_total lam b with
  | inl h => exact h
  | inr h =>
    let δ := K.add lam (K.neg b)
    have hδ : O.le K.zero δ := by
      have := O.add_le_add _ _ _ _ h (O.le_refl (K.neg b)); rw [K.add_neg] at this; exact this
    have hlam : lam = K.add b δ := by
      show lam = K.add b (K.add lam (K.neg b))
      rw [K.add_comm lam, ← K.add_assoc, K.add_neg, K.zero_add]
    have bound : ∀ k, O.le (K.mul (natR K (ee k)) δ) (K.mul C b) := by
      intro k
      have lp := SpecGap.lower_pow K O h1 b δ hb hδ (ee k)
      rw [← hlam] at lp
      have c := O.le_trans _ _ _ lp (hk k)
      have e : K.mul C (pwR K b (ee k + 1)) = K.mul (pwR K b (ee k)) (K.mul C b) := by
        show K.mul C (K.mul (pwR K b (ee k)) b) = _
        rw [← K.mul_assoc, K.mul_comm C, K.mul_assoc]
      rw [e] at c
      have pn := AreaLower.pw_nn K O b hb h1 (ee k)
      have pnz : pwR K b (ee k) ≠ K.zero := SpecGap.pw_ne K O h1 b hb hb0 (ee k)
      rw [K.mul_comm (pwR K b (ee k)), K.mul_comm (pwR K b (ee k))] at c
      have c' := O.pos_cancel _ _ _ pn pnz c
      have a := O.add_le_add _ _ _ _ (O.le_refl (K.mul (natR K (ee k)) δ)) hb
      rw [DetChain.add_zero', K.add_comm] at a
      exact O.le_trans _ _ _ a c'
    have hz : δ = K.zero := harch δ (K.mul C b) hδ (fun n =>
      O.le_trans _ _ _ (O.mul_le_mul_right _ _ _ (Geom.natR_mono K O h1 n (ee n) (ee_ge n)) hδ) (bound n))
    rw [hlam, hz, DetChain.add_zero']; exact O.le_refl _

/-- **Cauchy–Schwarz from a positive quadratic form** (one evaluation, x = b, y = −a, no division). -/
theorem cs_quad (a b c : R) (ha : O.le K.zero a) (ha0 : a ≠ K.zero)
    (hpos : O.le K.zero (K.add (K.add (K.mul a (K.mul b b)) (K.mul (K.add b b) (K.mul b (K.neg a))))
      (K.mul c (K.mul (K.neg a) (K.neg a))))) :
    O.le (K.mul b b) (K.mul a c) := by
  have e : K.add (K.add (K.mul a (K.mul b b)) (K.mul (K.add b b) (K.mul b (K.neg a))))
      (K.mul c (K.mul (K.neg a) (K.neg a))) = K.mul (K.add (K.mul a c) (K.neg (K.mul b b))) a := by
    lib_ring
  rw [e, ← DetChain.zero_mul' K a] at hpos
  have h := O.pos_cancel _ _ _ ha ha0 hpos
  have := O.add_le_add _ _ _ _ h (O.le_refl (K.mul b b))
  rw [K.zero_add, show K.add (K.add (K.mul a c) (K.neg (K.mul b b))) (K.mul b b) = K.mul a c by lib_ring] at this
  exact this

/-- **Cauchy–Schwarz with an error**: Q(b, −a) ≥ −E ⇒ a (ac − b²) ≥ −E (the finite-truncation form). -/
theorem cs_err (a b c E : R)
    (hpos : O.le (K.neg E) (K.add (K.add (K.mul a (K.mul b b)) (K.mul (K.add b b) (K.mul b (K.neg a))))
      (K.mul c (K.mul (K.neg a) (K.neg a))))) :
    O.le (K.neg E) (K.mul a (K.add (K.mul a c) (K.neg (K.mul b b)))) := by
  have e : K.add (K.add (K.mul a (K.mul b b)) (K.mul (K.add b b) (K.mul b (K.neg a))))
      (K.mul c (K.mul (K.neg a) (K.neg a))) = K.mul a (K.add (K.mul a c) (K.neg (K.mul b b))) := by
    lib_ring
  rw [e] at hpos; exact hpos

/-- **Transfer-matrix gap from reflection positivity and clustering.** -/
theorem cs_gap (h1 : O.le K.zero K.one)
    (harch : ∀ δ M : R, O.le K.zero δ → (∀ n, O.le (K.mul (natR K n) δ) M) → δ = K.zero)
    (c : Nat → R) (u C : R) (hu : O.le K.zero u) (hu0 : u ≠ K.zero)
    (hq : O.le K.zero (c 0)) (hq0 : c 0 ≠ K.zero)
    (hcs : ∀ m, O.le (K.mul (c m) (c m)) (K.mul (c 0) (c (m + m))))
    (hclust : ∀ n, O.le (c n) (K.mul (K.mul C (pwR K u n)) (c 0))) :
    O.le (c 1) (K.mul u (c 0)) := by
  have hb : O.le K.zero (K.mul u (c 0)) := O.mul_nonneg _ _ hu hq
  cases O.le_total K.zero (c 1) with
  | inr h => exact O.le_trans _ _ _ h hb
  | inl hl =>
    have hb0 : K.mul u (c 0) ≠ K.zero := fun e => hq0 (O.pos_mul_eq_zero _ _ hu hu0 e)
    refine rate_sub K O h1 harch (c 1) (K.mul u (c 0)) C hb hb0 (fun k => ?_)
    have s := cs_iter K O h1 c hq hl k (fun j _ => hcs (ee j + 1)) k (Nat.le_refl k)
    have t := O.mul_le_mul_right _ _ _ (hclust (ee k + 1)) (AreaLower.pw_nn K O _ hq h1 (ee k))
    refine O.le_trans _ _ _ s ?_
    rw [K.mul_comm (pwR K (c 0) (ee k)) (c (ee k + 1))]
    have e : K.mul (K.mul (K.mul C (pwR K u (ee k + 1))) (c 0)) (pwR K (c 0) (ee k)) =
        K.mul C (pwR K (K.mul u (c 0)) (ee k + 1)) := by
      rw [pw_mul K]
      show _ = K.mul C (K.mul (pwR K u (ee k + 1)) (K.mul (pwR K (c 0) (ee k)) (c 0)))
      lib_ring
    rw [e] at t; exact t

/-- **Finite-volume form**: Cauchy–Schwarz along 1, 2, …, 2^{k−1} and one clustering bound at 2ᵏ give
    c(1)^{2ᵏ} ≤ C (u c(0))^{2ᵏ} (on a periodic box of time extent above 2^{k+1}). -/
theorem cs_fin (h1 : O.le K.zero K.one) (c : Nat → R) (u C : R) (hq : O.le K.zero (c 0)) (hl : O.le K.zero (c 1))
    (k : Nat) (hcs : ∀ j, j < k → O.le (K.mul (c (ee j + 1)) (c (ee j + 1))) (K.mul (c 0) (c ((ee j + 1) + (ee j + 1)))))
    (hclust : O.le (c (ee k + 1)) (K.mul (K.mul C (pwR K u (ee k + 1))) (c 0))) :
    O.le (pwR K (c 1) (ee k + 1)) (K.mul C (pwR K (K.mul u (c 0)) (ee k + 1))) := by
  have s := cs_iter K O h1 c hq hl k hcs k (Nat.le_refl k)
  have t := O.mul_le_mul_right _ _ _ hclust (AreaLower.pw_nn K O _ hq h1 (ee k))
  refine O.le_trans _ _ _ s ?_
  rw [K.mul_comm (pwR K (c 0) (ee k)) (c (ee k + 1))]
  have e : K.mul (K.mul (K.mul C (pwR K u (ee k + 1))) (c 0)) (pwR K (c 0) (ee k)) =
      K.mul C (pwR K (K.mul u (c 0)) (ee k + 1)) := by
    rw [pw_mul K]
    show _ = K.mul C (K.mul (pwR K u (ee k + 1)) (K.mul (pwR K (c 0) (ee k)) (c 0)))
    lib_ring
  rw [e] at t; exact t

end CSGap

#print axioms CSGap.ee_succ
#print axioms CSGap.ee_ge
#print axioms CSGap.sq_mono
#print axioms CSGap.pw_mul
#print axioms CSGap.cs_iter
#print axioms CSGap.rate_sub
#print axioms CSGap.cs_quad
#print axioms CSGap.cs_err
#print axioms CSGap.cs_gap
#print axioms CSGap.cs_fin
