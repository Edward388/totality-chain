/-
  ym/LinkComm — T45C-g5 step b4: the time reflection and the time translation on the link indices of the periodic
  box with H = K + 1 (2K + 2 time slices).  With M = tauL (mirrorPairs H) (the reflection) and
  Sh = tauL (cyc (SL H) (2K + 1)) (the translation by one slice),
      Sh (M (Sh ℓ)) = M ℓ      for every link ℓ of the box,
  i.e. M ∘ Sh = Sh⁻¹ ∘ M: reflecting a translated configuration is translating the reflected one backwards.
    add_left_cancel''        t + x = t + y ⇒ x = y (by hand)
    uniq_t, uniq_s           the mirror partner of a slice is unique
    rho_lt                   the translation keeps the slices of the box
    comm_link                the identity above
  Lean 4 core only, no axioms.
-/
import ym.MirrorLink
import ym.SliceRefl

namespace LinkComm

open TorusRefl SwapPair TimeShift MirrorLink SliceRefl

theorem add_left_cancel'' {x y : Nat} (t : Nat) (h : t + x = t + y) : x = y := by
  rw [Nat.add_comm t x, Nat.add_comm t y] at h
  exact TorusIdx.add_right_cancel' t h

theorem uniq_t {n t x y : Nat} (hx : t + x + 1 = n) (hy : t + y + 1 = n) : x = y :=
  add_left_cancel'' t (Nat.succ.inj (hx.trans hy.symm))

theorem uniq_s {n t x y : Nat} (hxn : x < n) (hyn : y < n) (hx : t + x = n ∨ (t = 0 ∧ x = 0))
    (hy : t + y = n ∨ (t = 0 ∧ y = 0)) : x = y := by
  cases hx with
  | inl ex =>
    cases hy with
    | inl ey => exact add_left_cancel'' t (ex.trans ey.symm)
    | inr ey =>
      rw [ey.1, Nat.zero_add] at ex
      rw [ex] at hxn; exact absurd hxn (Nat.lt_irrefl _)
  | inr ex =>
    cases hy with
    | inr ey => exact ex.2.trans ey.2.symm
    | inl ey =>
      rw [ex.1, Nat.zero_add] at ey
      rw [ey] at hyn; exact absurd hyn (Nat.lt_irrefl _)

theorem rho_lt (n c : Nat) (hc : c < n + 1) : rho n c < n + 1 := by
  obtain ⟨ilt, ieq, _⟩ := rho_all n
  cases Nat.lt_or_ge c n with
  | inl h => rw [ilt c h]; exact Nat.succ_lt_succ h
  | inr h =>
    have e : c = n := Nat.le_antisymm (Nat.le_of_lt_succ hc) h
    rw [e, ieq]; exact Nat.succ_pos n

/-- **reflection and translation on the links: Sh ∘ M ∘ Sh = M** -/
theorem comm_link (K t c1 c2 c3 μ : Nat) (ht : t < 2 * K + 2) (h1 : c1 < 2 * (K + 1)) (h2 : c2 < 2 * (K + 1))
    (h3 : c3 < 2 * (K + 1)) (hμ : μ < 4) :
    tauL (cyc (SL (K + 1)) (2 * K + 1)) (tauL (mirrorPairs (K + 1))
      (tauL (cyc (SL (K + 1)) (2 * K + 1)) (idxL (K + 1) t c1 c2 c3 μ))) =
    tauL (mirrorPairs (K + 1)) (idxL (K + 1) t c1 c2 c3 μ) := by
  have hrt : rho (2 * K + 1) t < 2 * K + 2 := rho_lt (2 * K + 1) t ht
  rw [shift_link (K + 1) (2 * K + 1) t c1 c2 c3 μ h1 h2 h3 hμ]
  cases Nat.decEq μ 0 with
  | isTrue e0 =>
    rw [e0]
    obtain ⟨u, hu, eu, mu⟩ := mirror_t (K + 1) (rho (2 * K + 1) t) c1 c2 c3 hrt h1 h2 h3
    obtain ⟨u', _, eu', mu'⟩ := mirror_t (K + 1) t c1 c2 c3 ht h1 h2 h3
    rw [mu, shift_link (K + 1) (2 * K + 1) u c1 c2 c3 0 h1 h2 h3 (Nat.succ_pos 3), mu']
    have c := comm_t K t u ht eu
    rw [uniq_t c eu']
  | isFalse n0 =>
    obtain ⟨u, hu, eu, mu⟩ := mirror_s (K + 1) (rho (2 * K + 1) t) c1 c2 c3 μ n0 hμ hrt h1 h2 h3
    obtain ⟨u', hu', eu', mu'⟩ := mirror_s (K + 1) t c1 c2 c3 μ n0 hμ ht h1 h2 h3
    rw [mu, shift_link (K + 1) (2 * K + 1) u c1 c2 c3 μ h1 h2 h3 hμ, mu']
    have c := comm_s K t u ht hu eu
    unfold Rs at c
    rw [uniq_s (rho_lt (2 * K + 1) u hu) hu' c eu']

end LinkComm

#print axioms LinkComm.add_left_cancel''
#print axioms LinkComm.uniq_t
#print axioms LinkComm.uniq_s
#print axioms LinkComm.rho_lt
#print axioms LinkComm.comm_link
