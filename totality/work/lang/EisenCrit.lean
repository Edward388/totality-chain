/-
  lang/EisenCrit — Eisenstein's criterion over ℤ (tool P1a): a monic f of degree n with p | f_i for i < n and
  p² ∤ f_0 is irreducible over ℚ (IrrQ, monic factors by Gauss's lemma). If f = g h with deg g, deg h ≥ 1, say
  p | g_0 and p ∤ h_0; walking up from j = 0, f_j ≡ g_j h_0 (mod p) when p | g_i for all i < j, and j ≤ deg g < n
  gives p | g_j (Euclid); at j = deg g this is p | 1.
    low_mul      (p | g_i for i < k) ⇒ (g h)_k ≡ g_k h_0 (mod m)
    all_dvd      p | g_i for every i ≤ deg g
    eisenstein   the criterion
  Lean 4 core plus lang/SplitI, lang/FermatUnique; proofs by hand, no axioms.
-/
import lang.SplitI
import lang.FermatUnique

namespace EisenCrit

open NumField ZPDeg ZPDeg2 ZPDeg3 ZPRed2

/-- **(p | g_i for i < k) ⇒ (g h)_k ≡ g_k h_0 (mod m)**. -/
theorem low_mul (m : Int) (h : ZP) : ∀ (g : ZP) (k : Nat), (∀ i, i < k → Exists fun t : Int => cf g i = m * t) →
    Exists fun t : Int => cf (mulZ g h) k - cf g k * cf h 0 = m * t
  | [], k, _ => ⟨0, by
      show cf [] k - cf [] k * cf h 0 = m * 0
      rw [cf_nil]; lib_int⟩
  | b :: g, 0, _ => ⟨0, by
      rw [cf_mul_cons]
      show b * cf h 0 + 0 - b * cf h 0 = m * 0
      lib_int⟩
  | b :: g, k + 1, hz =>
    match hz 0 (Nat.zero_lt_succ k), low_mul m h g k (fun i hi => hz (i + 1) (Nat.succ_lt_succ hi)) with
    | ⟨t0, h0⟩, ⟨t1, h1⟩ => ⟨t0 * cf h (k + 1) + t1, by
        rw [cf_mul_cons]
        show b * cf h (k + 1) + cf (mulZ g h) k - cf g k * cf h 0 = _
        have hb : b = m * t0 := h0
        rw [hb, (by lib_int : m * t0 * cf h (k + 1) + cf (mulZ g h) k - cf g k * cf h 0
          = m * t0 * cf h (k + 1) + (cf (mulZ g h) k - cf g k * cf h 0)), h1]
        lib_int⟩

/-- **p | g_i for every i ≤ a** (a < n, p ∤ h_0). -/
theorem all_dvd (P : Int)
    (euclid : ∀ x y q : Int, x * y = P * q → (Exists fun u : Int => x = P * u) ∨ (Exists fun u : Int => y = P * u))
    (g h f : ZP) (he : PEq (mulZ g h) f) (a n : Nat) (han : a < n)
    (hlow : ∀ i, i < n → Exists fun u : Int => cf f i = P * u)
    (hh0 : (Exists fun u : Int => cf h 0 = P * u) → False) :
    ∀ j, j ≤ a + 1 → ∀ i, i < j → Exists fun u : Int => cf g i = P * u
  | 0, _, i, hi => absurd hi (Nat.not_lt_zero i)
  | j + 1, hj, i, hi =>
    have ih := all_dvd P euclid g h f he a n han hlow hh0 j (Nat.le_of_succ_le hj)
    have jn : j < n := Nat.lt_of_le_of_lt (Nat.le_of_succ_le_succ hj) han
    have gj : Exists fun u : Int => cf g j = P * u :=
      match low_mul P h g j ih, hlow j jn with
      | ⟨t1, h1⟩, ⟨t2, h2⟩ =>
        match euclid (cf g j) (cf h 0) (t2 - t1) (by
          rw [(by lib_int : cf g j * cf h 0 = cf (mulZ g h) j - (cf (mulZ g h) j - cf g j * cf h 0)), h1, he j, h2]
          lib_int) with
        | Or.inl e => e
        | Or.inr e => (hh0 e).elim
    match tri i j with
    | Or.inl e => by rw [e]; exact gj
    | Or.inr (Or.inl ⟨k, e⟩) => ih i (by rw [e]; exact le_add k (i + 1))
    | Or.inr (Or.inr ⟨k, e⟩) => by
      rw [e] at hi
      exact absurd (Nat.lt_of_le_of_lt (le_add k (j + 1)) hi) (Nat.lt_irrefl _)

/-- **Eisenstein's criterion**. -/
theorem eisenstein (p : Nat) (hp : ∀ d, FTAChain.Dv d (p + 1 + 1) → d = 1 ∨ d = p + 1 + 1)
    (f : ZP) (hf : Monic f) (n : Nat) (hn : degZ f = n)
    (hlow : ∀ i, i < n → Exists fun u : Int => cf f i = Int.ofNat (p + 1 + 1) * u)
    (h0 : (Exists fun u : Int => cf f 0 = Int.ofNat (p + 1 + 1) * Int.ofNat (p + 1 + 1) * u) → False) : IrrQ f := by
  intro g h hg hh he
  have tf := monic_top f hf
  rw [hn] at tf
  have hv : VanAbove (mulZ g h) n := fun i => (he (i + (n + 1))).trans (tf.1 i)
  have hc : cf (mulZ g h) n ≠ 0 := by
    rw [he n, tf.2]
    exact fun e => zero_ne_one' e.symm
  have dn := deg_of_top _ _ hv hc
  rw [deg_mul_monic g h hg hh] at dn
  have euclid := fun (x y q : Int) (e : x * y = Int.ofNat (p + 1 + 1) * q) => FermatUnique.int_euclid p hp x y q e
  have h2 : 2 ≤ p + 1 + 1 := Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le p))
  cases ha : degZ g with
  | zero => exact Or.inl rfl
  | succ a' =>
    cases hb : degZ h with
    | zero => exact Or.inr rfl
    | succ b' =>
      exfalso
      have an : degZ g < n := by
        rw [← dn, hb, ha, (by lib_nat : b' + 1 + (a' + 1) = b' + (a' + 1 + 1))]
        exact le_add b' (a' + 1 + 1)
      have bn : degZ h < n := by
        rw [← dn, hb, ha, (by lib_nat : b' + 1 + (a' + 1) = a' + (b' + 1 + 1))]
        exact le_add a' (b' + 1 + 1)
      have f0 : cf f 0 = cf g 0 * cf h 0 := (he 0).symm.trans (cf_mul_zero h g)
      match hlow 0 (Nat.lt_of_le_of_lt (Nat.zero_le _) an) with
      | ⟨u0, hu0⟩ =>
        match FermatUnique.int_euclid p hp (cf g 0) (cf h 0) u0 (f0.symm.trans hu0) with
        | Or.inl ⟨ug, hug⟩ =>
          have hh0 : (Exists fun u : Int => cf h 0 = Int.ofNat (p + 1 + 1) * u) → False := fun ⟨uh, huh⟩ =>
            h0 ⟨ug * uh, by rw [f0, hug, huh]; lib_int⟩
          match all_dvd _ euclid g h f he (degZ g) n an hlow hh0 (degZ g + 1) (Nat.le_refl _) (degZ g)
            (Nat.lt_succ_self _) with
          | ⟨u, hu⟩ =>
            have e1 : (1 : Int) = Int.ofNat (p + 1 + 1) * u := (monic_top g hg).2.symm.trans hu
            exact SplitI.int_ndvd_one (p + 1 + 1) h2 u e1
        | Or.inr ⟨uh, huh⟩ =>
          have hg0 : (Exists fun u : Int => cf g 0 = Int.ofNat (p + 1 + 1) * u) → False := fun ⟨ug, hug⟩ =>
            h0 ⟨ug * uh, by rw [f0, hug, huh]; lib_int⟩
          have he' : PEq (mulZ h g) f := fun i => (ZPMod.mul_comm_cf h g i).trans (he i)
          match all_dvd _ euclid h g f he' (degZ h) n bn hlow hg0 (degZ h + 1) (Nat.le_refl _) (degZ h)
            (Nat.lt_succ_self _) with
          | ⟨u, hu⟩ =>
            have e1 : (1 : Int) = Int.ofNat (p + 1 + 1) * u := (monic_top h hh).2.symm.trans hu
            exact SplitI.int_ndvd_one (p + 1 + 1) h2 u e1

end EisenCrit

#print axioms EisenCrit.low_mul
#print axioms EisenCrit.all_dvd
#print axioms EisenCrit.eisenstein
