/-
  ym/WilsonCone — T45, b1q step 8: Wilson weights at small β start in the invariant cone.

  The Wilson weight e^{t tr U} (t = β/2) has normalised character coefficients A_n = c_n/c_0 (S3, at any truncation
  Kk + 1), with 0 ≤ A_n ≤ Σ_k t^{n+2k}/(n!k!k!) ≤ 2 tⁿ (ratio_bound, bS_le, gsum_le_two). For t ≤ 2⁻³³:
    two_tn_le      2 t^{m+1} ≤ (m+2)·2^{−32(m+1)}
    wilson_cone    the list [A_0, …, A_{L−1}] lies in Cone(2⁻⁸) and starts with 1
    wilson_forever every iterate of the 4D Migdal map started from the Wilson weight at β ≤ 2⁻³² stays in Cone(2⁻⁸)
  — the Migdal flow from small β is confined to the strong-coupling cone forever (MigdalCone.mk_forever).

  Lean 4 core only, proofs by hand, no axioms.
-/
import ym.MigdalCone

namespace WilsonCone

open YMChain LinkIntegral SU2Haar SU2Char SU2CharExp ConeBound MigdalCone

variable {R : Type} (K : DetChain.CRing R) (O : ORing K) (F : OField.OF K O)

theorem two_tn_le (h1 : O.le K.zero K.one) (h t : R) (hh : K.add h h = K.one) (h0 : O.le K.zero h)
    (ht0 : O.le K.zero t) (ht : O.le t (pwR K h 33)) (m : Nat) :
    O.le (K.mul (SU2Strong4D.two K) (pwR K t (m + 1))) (K.mul (cN K (m + 1 + 1)) (pwR K (pwR K h 8) (4 * (m + 1)))) := by
  have hle : O.le h K.one := by
    have := O.add_le_add _ _ _ _ (O.le_refl h) h0; rw [DetChain.add_zero', hh] at this; exact this
  have th : K.mul (SU2Strong4D.two K) h = K.one := by
    show K.mul (K.add K.one K.one) h = K.one; rw [DetChain.right_distrib, K.one_mul, hh]
  have t0 : O.le K.zero (SU2Strong4D.two K) := by have := O.add_le_add _ _ _ _ h1 h1; rw [K.zero_add] at this; exact this
  -- 2 t^{m+1} ≤ 2 h^{33(m+1)} = h^{32(m+1)} · h^m ≤ h^{32(m+1)} ≤ (m+2) h^{32(m+1)}
  have p := SU2Strong4D.pw_mono K O h1 t _ ht0 ht (m + 1)
  have q := O.mul_le_mul_right _ _ _ p t0
  rw [K.mul_comm _ (SU2Strong4D.two K), K.mul_comm _ (SU2Strong4D.two K)] at q
  have e : K.mul (SU2Strong4D.two K) (pwR K (pwR K h 33) (m + 1)) = K.mul (pwR K (pwR K h 8) (4 * (m + 1))) (pwR K h m) := by
    rw [Migdal.pw_pw, Migdal.pw_pw, show 33 * (m + 1) = 8 * (4 * (m + 1)) + m + 1 by lib_nat]
    show _ = K.mul _ (pwR K h m)
    rw [show 8 * (4 * (m + 1)) + m + 1 = (8 * (4 * (m + 1)) + m) + 1 from rfl]
    show K.mul (SU2Strong4D.two K) (K.mul (pwR K h (8 * (4 * (m + 1)) + m)) h) = _
    rw [GKS.pwR_add]
    have : K.mul (SU2Strong4D.two K) (K.mul (K.mul (pwR K h (8 * (4 * (m + 1)))) (pwR K h m)) h)
        = K.mul (K.mul (pwR K h (8 * (4 * (m + 1)))) (pwR K h m)) (K.mul (SU2Strong4D.two K) h) := by lib_ring
    rw [this, th, K.mul_comm _ K.one, K.one_mul]
  rw [e] at q
  have hn := AreaLower.pw_nn K O (pwR K h 8) (AreaLower.pw_nn K O h h0 h1 8) h1 (4 * (m + 1))
  have r1 : O.le (K.mul (pwR K (pwR K h 8) (4 * (m + 1))) (pwR K h m)) (pwR K (pwR K h 8) (4 * (m + 1))) := by
    have := O.mul_le_mul_right _ _ _ (pw_anti K O h1 h h0 hle m 0 (Nat.zero_le m)) hn
    show O.le _ _
    rw [K.mul_comm (pwR K h m)] at this
    have e1 : pwR K h 0 = K.one := rfl
    rw [e1, K.mul_comm K.one, K.mul_comm _ K.one, K.one_mul] at this
    exact this
  have r2 : O.le (pwR K (pwR K h 8) (4 * (m + 1))) (K.mul (cN K (m + 1 + 1)) (pwR K (pwR K h 8) (4 * (m + 1)))) := by
    have g := cN_mono K O h1 1 (m + 2) (Nat.succ_le_succ (Nat.zero_le _))
    rw [cN_one] at g
    have := O.mul_le_mul_right _ _ _ g hn; rw [K.one_mul] at this; exact this
  exact O.le_trans _ _ _ q (O.le_trans _ _ _ r1 r2)

theorem two_tn_le_gen (qq : Nat) (h1 : O.le K.zero K.one) (h t : R) (hh : K.add h h = K.one) (h0 : O.le K.zero h)
    (ht0 : O.le K.zero t) (ht : O.le t (pwR K h (4 * qq + 1))) (m : Nat) :
    O.le (K.mul (SU2Strong4D.two K) (pwR K t (m + 1))) (K.mul (cN K (m + 1 + 1)) (pwR K (pwR K h qq) (4 * (m + 1)))) := by
  have hle : O.le h K.one := by
    have := O.add_le_add _ _ _ _ (O.le_refl h) h0; rw [DetChain.add_zero', hh] at this; exact this
  have th : K.mul (SU2Strong4D.two K) h = K.one := by
    show K.mul (K.add K.one K.one) h = K.one; rw [DetChain.right_distrib, K.one_mul, hh]
  have t0 : O.le K.zero (SU2Strong4D.two K) := by have := O.add_le_add _ _ _ _ h1 h1; rw [K.zero_add] at this; exact this
  -- 2 t^{m+1} ≤ 2 h^{33(m+1)} = h^{32(m+1)} · h^m ≤ h^{32(m+1)} ≤ (m+2) h^{32(m+1)}
  have p := SU2Strong4D.pw_mono K O h1 t _ ht0 ht (m + 1)
  have q := O.mul_le_mul_right _ _ _ p t0
  rw [K.mul_comm _ (SU2Strong4D.two K), K.mul_comm _ (SU2Strong4D.two K)] at q
  have e : K.mul (SU2Strong4D.two K) (pwR K (pwR K h (4 * qq + 1)) (m + 1)) = K.mul (pwR K (pwR K h qq) (4 * (m + 1))) (pwR K h m) := by
    rw [Migdal.pw_pw, Migdal.pw_pw, show (4 * qq + 1) * (m + 1) = qq * (4 * (m + 1)) + m + 1 by lib_nat]
    show _ = K.mul _ (pwR K h m)
    rw [show qq * (4 * (m + 1)) + m + 1 = (qq * (4 * (m + 1)) + m) + 1 from rfl]
    show K.mul (SU2Strong4D.two K) (K.mul (pwR K h (qq * (4 * (m + 1)) + m)) h) = _
    rw [GKS.pwR_add]
    have : K.mul (SU2Strong4D.two K) (K.mul (K.mul (pwR K h (qq * (4 * (m + 1)))) (pwR K h m)) h)
        = K.mul (K.mul (pwR K h (qq * (4 * (m + 1)))) (pwR K h m)) (K.mul (SU2Strong4D.two K) h) := by lib_ring
    rw [this, th, K.mul_comm _ K.one, K.one_mul]
  rw [e] at q
  have hn := AreaLower.pw_nn K O (pwR K h qq) (AreaLower.pw_nn K O h h0 h1 qq) h1 (4 * (m + 1))
  have r1 : O.le (K.mul (pwR K (pwR K h qq) (4 * (m + 1))) (pwR K h m)) (pwR K (pwR K h qq) (4 * (m + 1))) := by
    have := O.mul_le_mul_right _ _ _ (pw_anti K O h1 h h0 hle m 0 (Nat.zero_le m)) hn
    show O.le _ _
    rw [K.mul_comm (pwR K h m)] at this
    have e1 : pwR K h 0 = K.one := rfl
    rw [e1, K.mul_comm K.one, K.mul_comm _ K.one, K.one_mul] at this
    exact this
  have r2 : O.le (pwR K (pwR K h qq) (4 * (m + 1))) (K.mul (cN K (m + 1 + 1)) (pwR K (pwR K h qq) (4 * (m + 1)))) := by
    have g := cN_mono K O h1 1 (m + 2) (Nat.succ_le_succ (Nat.zero_le _))
    rw [cN_one] at g
    have := O.mul_le_mul_right _ _ _ g hn; rw [K.one_mul] at this; exact this
  exact O.le_trans _ _ _ q (O.le_trans _ _ _ r1 r2)

/-- the normalised Wilson character coefficients, truncated -/
def wl (t : R) (Kk L : Nat) : List R :=
  lmap (fun n => K.mul (cS K O F t n (Kk + 1)) (F.inv (cS K O F t 0 (Kk + 1)))) 0 L

/-- **Wilson weights at β = 2t ≤ 2⁻³² lie in the invariant cone Cone(2⁻⁸).** -/
theorem wilson_cone (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (h t : R) (hh : K.add h h = K.one)
    (h0 : O.le K.zero h) (ht0 : O.le K.zero t) (ht : O.le t (pwR K h 33)) (Kk L : Nat) :
    Bd K O (pwR K h 8) 0 (wl K O F t Kk L) := by
  have hle : O.le h K.one := by
    have := O.add_le_add _ _ _ _ (O.le_refl h) h0; rw [DetChain.add_zero', hh] at this; exact this
  have th : O.le t h := O.le_trans _ _ _ ht (pw_anti K O h1 h h0 hle 33 1 (by decide) |> fun x => by
    have e : pwR K h 1 = h := by show K.mul K.one h = h; rw [K.one_mul]
    rw [e] at x; exact x)
  have tt : O.le (K.mul t t) h := by
    have a := O.mul_le_mul_right _ _ _ th ht0
    have c := O.mul_le_mul_right _ _ _ th h0
    rw [K.mul_comm t h] at c
    have b := O.mul_le_mul_right _ _ _ hle h0
    rw [K.one_mul] at b
    exact O.le_trans _ _ _ (O.le_trans _ _ _ a c) b
  apply bd_of_fun
  intro n
  have rb := ratio_bound K O F h1 h10 t ht0 n Kk
  refine ⟨rb.1, ?_⟩
  cases n with
  | zero =>
    have c0 := c0_ge_one K O F h1 h10 t ht0 Kk
    rw [F.mul_inv _ (MigdalStrong.ne_of_one_le K O h1 h10 _ c0)]
    show O.le K.one (K.mul (K.add K.one K.zero) K.one)
    rw [DetChain.add_zero', K.one_mul]; exact O.le_refl _
  | succ m =>
    have b1 := MigdalStrong.bS_le K O F h1 h10 t ht0 (m + 1) (Kk + 1)
    have g := MigdalStrong.gsum_le_two K O h1 h (K.mul t t) hh h0 (O.mul_nonneg _ _ ht0 ht0) tt (Kk + 1)
    have b2 := O.mul_le_mul_right _ _ _ g (AreaLower.pw_nn K O t ht0 h1 (m + 1))
    rw [K.mul_comm _ (pwR K t _), K.mul_comm (MigdalStrong.two K) (pwR K t _)] at b2
    have tw := two_tn_le K O h1 h t hh h0 ht0 ht m
    rw [K.mul_comm (SU2Strong4D.two K)] at tw
    exact O.le_trans _ _ _ rb.2 (O.le_trans _ _ _ b1 (O.le_trans _ _ _ b2 tw))

/-- **The 4D Migdal flow from the Wilson weight at β ≤ 2⁻³² stays in the strong-coupling cone forever.** -/
theorem wilson_forever (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (h t : R) (hh : K.add h h = K.one)
    (h0 : O.le K.zero h) (ht0 : O.le K.zero t) (ht : O.le t (pwR K h 33)) (Kk L ML : Nat) :
    ∀ k, Bd K O (pwR K h 8) 0 (K.one :: mkIt K O F ML (wl K O F t Kk (L + 1)).tail k) := by
  have w := wilson_cone K O F h1 h10 h t hh h0 ht0 ht Kk (L + 1)
  have c0 := c0_ge_one K O F h1 h10 t ht0 Kk
  have hd : wl K O F t Kk (L + 1) = K.one :: (wl K O F t Kk (L + 1)).tail := by
    show K.mul _ (F.inv _) :: _ = K.one :: _
    rw [F.mul_inv _ (MigdalStrong.ne_of_one_le K O h1 h10 _ c0)]
    rfl
  rw [hd] at w
  exact mk_forever K O F h1 h10 h hh h0 _ w ML

/-- **Wilson weights at β ≤ 2⁻¹⁶ stay in the invariant cone Cone(1/16) under every 4D Migdal step.** -/
theorem wilson_forever16 (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (h t : R) (hh : K.add h h = K.one)
    (h0 : O.le K.zero h) (ht0 : O.le K.zero t) (ht : O.le t (pwR K h 17)) (Kk L ML : Nat) :
    ∀ k, Bd K O (pwR K h 4) 0 (K.one :: mkIt K O F ML (wl K O F t Kk (L + 1)).tail k) := by
  have hle : O.le h K.one := by
    have := O.add_le_add _ _ _ _ (O.le_refl h) h0; rw [DetChain.add_zero', hh] at this; exact this
  have th : O.le t h := O.le_trans _ _ _ ht (by
    have x := pw_anti K O h1 h h0 hle 17 1 (by decide)
    have e : pwR K h 1 = h := by show K.mul K.one h = h; rw [K.one_mul]
    rw [e] at x; exact x)
  have tt : O.le (K.mul t t) h := by
    have a := O.mul_le_mul_right _ _ _ th ht0
    have c := O.mul_le_mul_right _ _ _ th h0
    rw [K.mul_comm t h] at c
    have b := O.mul_le_mul_right _ _ _ hle h0
    rw [K.one_mul] at b
    exact O.le_trans _ _ _ (O.le_trans _ _ _ a c) b
  have w : Bd K O (pwR K h 4) 0 (wl K O F t Kk (L + 1)) := by
    apply bd_of_fun
    intro n
    have rb := ratio_bound K O F h1 h10 t ht0 n Kk
    refine ⟨rb.1, ?_⟩
    cases n with
    | zero =>
      have c0 := c0_ge_one K O F h1 h10 t ht0 Kk
      rw [F.mul_inv _ (MigdalStrong.ne_of_one_le K O h1 h10 _ c0)]
      show O.le K.one (K.mul (K.add K.one K.zero) K.one)
      rw [DetChain.add_zero', K.one_mul]; exact O.le_refl _
    | succ m =>
      have b1 := MigdalStrong.bS_le K O F h1 h10 t ht0 (m + 1) (Kk + 1)
      have g := MigdalStrong.gsum_le_two K O h1 h (K.mul t t) hh h0 (O.mul_nonneg _ _ ht0 ht0) tt (Kk + 1)
      have b2 := O.mul_le_mul_right _ _ _ g (AreaLower.pw_nn K O t ht0 h1 (m + 1))
      rw [K.mul_comm _ (pwR K t _), K.mul_comm (MigdalStrong.two K) (pwR K t _)] at b2
      have tw := two_tn_le_gen K O 4 h1 h t hh h0 ht0 ht m
      rw [K.mul_comm (SU2Strong4D.two K)] at tw
      exact O.le_trans _ _ _ rb.2 (O.le_trans _ _ _ b1 (O.le_trans _ _ _ b2 tw))
  have c0 := c0_ge_one K O F h1 h10 t ht0 Kk
  have hd : wl K O F t Kk (L + 1) = K.one :: (wl K O F t Kk (L + 1)).tail := by
    show K.mul _ (F.inv _) :: _ = K.one :: _
    rw [F.mul_inv _ (MigdalStrong.ne_of_one_le K O h1 h10 _ c0)]
    rfl
  rw [hd] at w
  exact mk_forever16 K O F h1 h10 h hh h0 _ w ML

end WilsonCone

#print axioms WilsonCone.two_tn_le
#print axioms WilsonCone.wilson_cone
#print axioms WilsonCone.wilson_forever
#print axioms WilsonCone.wilson_forever16
