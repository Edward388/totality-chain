/-
  ym/InfVol4D — T45, S6: the infinite-volume limit of the 4D SU(2) strong-coupling theory.

  ~/lean/lib_shared has no real numbers yet (requested in REQUESTS.md). Completeness is therefore a structure
  hypothesis (a field of a structure, not an axiom): CComplete gives a limit to every Cauchy sequence.
    near_tri       |x − z| ≤ a, |y − z| ≤ b  ⇒  |x − y| ≤ a + b
    two_pow_ge     n ≤ 2^n
    cauchy_of_rate |a(n') − a(n)| ≤ D r^n for n' ≥ n, 0 ≤ r ≤ ½, Archimedean  ⇒  (a n) is Cauchy
    inf_vol        the limit L = lim a exists, a(n) → L, and |a(n) − L| ≤ D r^n (explicit rate)
    gap_inf        a uniform two-sided bound on finite-volume covariances (SU2Strong4D.gap_4d) holds for the limit
  The rate hypothesis is what Lad5Cauchy.uniform_cauchy gives for volumes Λ_n containing the n-ball around the
  observable (D = κCs/(1 − r), r = u(D_g + 2)); so expectations of local observables converge as Λ ↑ Z⁴, and the limit
  state keeps the exponential clustering (mass gap) and the area law bounds.

  Lean 4 core only, proofs by hand, no axioms.
-/
import ym.SU2Strong4D
import ym.GapLimit

namespace InfVol4D

open YMChain LinkIntegral SymLimit Indep Geom

variable {R : Type} [DecidableEq R] (K : DetChain.CRing R) (O : ORing K)

/-- Cauchy completeness, as a structure (the real numbers are an instance). -/
structure CComplete where
  lim : (Nat → R) → R
  conv : ∀ a : Nat → R, (∀ ε, SymLimit.Pos K O ε → ∃ N, ∀ n m, N ≤ n → N ≤ m → Near K O (a n) (a m) ε) →
    ∀ ε, SymLimit.Pos K O ε → ∃ N, ∀ n, N ≤ n → Near K O (a n) (lim a) ε

omit [DecidableEq R] in
theorem near_tri (x y z a b : R) (h1 : Near K O x z a) (h2 : Near K O y z b) : Near K O x y (K.add a b) := by
  constructor
  · -- x ≤ z + a ≤ (y + b) + a
    have s := O.le_trans _ _ _ h1.1 (O.add_le_add _ _ _ _ h2.2 (O.le_refl a))
    have e : K.add (K.add y b) a = K.add y (K.add a b) := by lib_ring
    rw [e] at s; exact s
  · have s := O.le_trans _ _ _ h2.1 (O.add_le_add _ _ _ _ h1.2 (O.le_refl b))
    have e : K.add (K.add x a) b = K.add x (K.add a b) := by lib_ring
    rw [e] at s; exact s

omit [DecidableEq R] in
theorem two_pow_ge (h1 : O.le K.zero K.one) : ∀ n, O.le (natR K n) (pwR K (SU2Strong4D.two K) n)
  | 0 => h1
  | n + 1 => by
    have ih := two_pow_ge h1 n
    have g := SU2Strong4D.pw_ge_one K O h1 (SU2Strong4D.two K)
      (by have := O.add_le_add _ _ _ _ (O.le_refl K.one) h1; rw [DetChain.add_zero'] at this; exact this) n
    -- n + 1 ≤ 2^n + 2^n = 2^{n+1}
    have s := O.add_le_add _ _ _ _ ih g
    show O.le (K.add (natR K n) K.one) (K.mul (pwR K (SU2Strong4D.two K) n) (K.add K.one K.one))
    have e : K.mul (pwR K (SU2Strong4D.two K) n) (K.add K.one K.one)
        = K.add (pwR K (SU2Strong4D.two K) n) (pwR K (SU2Strong4D.two K) n) := by lib_ring
    rw [e]; exact s

omit [DecidableEq R] in
theorem near_weaken (x y a b : R) (h : Near K O x y a) (hab : O.le a b) : Near K O x y b :=
  ⟨O.le_trans _ _ _ h.1 (O.add_le_add _ _ _ _ (O.le_refl y) hab), O.le_trans _ _ _ h.2 (O.add_le_add _ _ _ _ (O.le_refl x) hab)⟩

omit [DecidableEq R] in
theorem near_symm (x y a : R) (h : Near K O x y a) : Near K O y x a := ⟨h.2, h.1⟩

/-- **A geometric Cauchy rate gives a Cauchy sequence.** -/
theorem cauchy_of_rate (F : OField.OF K O) (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero)
    (h : R) (hh : K.add h h = K.one) (h0 : O.le K.zero h)
    (harch : ∀ x : R, ∃ n, O.le x (natR K n))
    (a : Nat → R) (D r : R) (hD : O.le K.zero D) (hr0 : O.le K.zero r) (hrh : O.le r h)
    (hstep : ∀ n n', n ≤ n' → Near K O (a n') (a n) (K.mul D (pwR K r n))) :
    ∀ ε, SymLimit.Pos K O ε → ∃ N, ∀ n m, N ≤ n → N ≤ m → Near K O (a n) (a m) ε := by
  intro ε hε
  have hne : h ≠ K.zero := fun e => h10 (by rw [← hh, e, K.zero_add])
  let δ := K.mul ε h
  have hδ0 : O.le K.zero δ := O.mul_nonneg _ _ hε.1 h0
  have hδne : δ ≠ K.zero := fun e => hne (O.pos_mul_eq_zero _ _ hε.1 hε.2 e)
  obtain ⟨N, hN⟩ := harch (K.mul D (F.inv δ))
  -- D ≤ N δ
  have d1 : O.le D (K.mul (natR K N) δ) := by
    have := O.mul_le_mul_right _ _ _ hN hδ0
    rw [K.mul_assoc, K.mul_comm (F.inv δ), F.mul_inv δ hδne, K.mul_comm D K.one, K.one_mul] at this
    exact this
  -- D h^N ≤ δ
  have hpN : O.le K.zero (pwR K h N) := AreaLower.pw_nn K O h h0 h1 N
  have d2 : O.le (K.mul D (pwR K h N)) δ := by
    have s1 := O.mul_le_mul_right _ _ _ d1 hpN
    have s2 := O.mul_le_mul_right _ _ _ (two_pow_ge K O h1 N) (O.mul_nonneg _ _ hδ0 hpN)
    have e1 : K.mul (K.mul (natR K N) δ) (pwR K h N) = K.mul (natR K N) (K.mul δ (pwR K h N)) := by lib_ring
    have e2 : K.mul (pwR K (SU2Strong4D.two K) N) (K.mul δ (pwR K h N))
        = K.mul δ (pwR K (K.mul (SU2Strong4D.two K) h) N) := by
      rw [GKS2.pwR_mul]; lib_ring
    have th : K.mul (SU2Strong4D.two K) h = K.one := by
      show K.mul (K.add K.one K.one) h = K.one; rw [DetChain.right_distrib, K.one_mul, hh]
    rw [e1] at s1
    have e3 : K.mul δ K.one = δ := by rw [K.mul_comm, K.one_mul]
    rw [e2, th, SU2Strong4D.pw_one, e3] at s2
    exact O.le_trans _ _ _ s1 s2
  have d3 : O.le (K.mul D (pwR K r N)) δ := by
    have := O.mul_le_mul_right _ _ _ (SU2Strong4D.pw_mono K O h1 r h hr0 hrh N) hD
    rw [K.mul_comm, K.mul_comm (pwR K h N)] at this
    exact O.le_trans _ _ _ this d2
  refine ⟨N, fun n m hn hm => ?_⟩
  have a1 := near_weaken K O _ _ _ _ (hstep N n hn) d3
  have a2 := near_weaken K O _ _ _ _ (hstep N m hm) d3
  have t := near_tri K O _ _ _ _ _ a1 a2
  have e : K.add δ δ = ε := by show K.add (K.mul ε h) (K.mul ε h) = ε; rw [← K.distrib, hh, K.mul_comm, K.one_mul]
  rw [e] at t; exact t

/-- **The infinite-volume limit exists, with an explicit rate.** -/
theorem inf_vol (C : CComplete K O) (F : OField.OF K O) (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero)
    (h : R) (hh : K.add h h = K.one) (h0 : O.le K.zero h)
    (harch : ∀ x : R, ∃ n, O.le x (natR K n))
    (a : Nat → R) (D r : R) (hD : O.le K.zero D) (hr0 : O.le K.zero r) (hrh : O.le r h)
    (hstep : ∀ n n', n ≤ n' → Near K O (a n') (a n) (K.mul D (pwR K r n))) :
    (∀ ε, SymLimit.Pos K O ε → ∃ N, ∀ n, N ≤ n → Near K O (a n) (C.lim a) ε) ∧
      ∀ n, Near K O (a n) (C.lim a) (K.mul D (pwR K r n)) := by
  have hc := C.conv a (cauchy_of_rate K O F h1 h10 h hh h0 harch a D r hD hr0 hrh hstep)
  have hne : h ≠ K.zero := fun e => h10 (by rw [← hh, e, K.zero_add])
  refine ⟨hc, fun n => ?_⟩
  -- for every ε: |a n − L| ≤ D r^n + ε
  have key : ∀ ε, SymLimit.Pos K O ε → Near K O (a n) (C.lim a) (K.add (K.mul D (pwR K r n)) ε) := by
    intro ε hε
    obtain ⟨N, hN⟩ := hc ε hε
    let n' := N + n
    have b1 := hN n' (Nat.le_add_right N n)
    have b2 := hstep n n' (Nat.le_add_left n N)
    exact near_tri K O _ _ _ _ _ (near_symm K O _ _ _ b2) (near_symm K O _ _ _ b1)
  constructor
  · apply le_of_near_all K O h hh h0 hne
    intro ε hε
    have := (key ε hε).1
    rw [← K.add_assoc] at this; exact this
  · apply le_of_near_all K O h hh h0 hne
    intro ε hε
    have := (key ε hε).2
    rw [← K.add_assoc] at this; exact this

/-- **Clustering survives the infinite-volume limit.** -/
theorem gap_inf (C : CComplete K O) (F : OField.OF K O) (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero)
    (h : R) (hh : K.add h h = K.one) (h0 : O.le K.zero h)
    (harch : ∀ x : R, ∃ n, O.le x (natR K n))
    (cov : Nat → R) (D r B : R) (hD : O.le K.zero D) (hr0 : O.le K.zero r) (hrh : O.le r h)
    (hstep : ∀ n n', n ≤ n' → Near K O (cov n') (cov n) (K.mul D (pwR K r n)))
    (hb : ∀ n, O.le (K.neg B) (cov n) ∧ O.le (cov n) B) :
    O.le (K.neg B) (C.lim cov) ∧ O.le (C.lim cov) B := by
  have hne : h ≠ K.zero := fun e => h10 (by rw [← hh, e, K.zero_add])
  have lv := inf_vol K O C F h1 h10 h hh h0 harch cov D r hD hr0 hrh hstep
  exact GapLimit.bound_limit K O h hh h0 hne cov (C.lim cov) B hb
    (fun ε hε => by obtain ⟨N, hN⟩ := lv.1 ε hε; exact ⟨N, hN N (Nat.le_refl N)⟩)

end InfVol4D

#print axioms InfVol4D.cauchy_of_rate
#print axioms InfVol4D.inf_vol
#print axioms InfVol4D.gap_inf
