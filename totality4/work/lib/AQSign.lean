/-
  lib/AQSign.lean — T46 shared library (G2485, for agent1 T48 (the inert Euler factor 1 + q X²)):
    sq_to_rem      Sq d q (Int) ⇒ ∃ x, rem d (x²) = rem d q          (Nat form for QRChain)
    odd_rep        ∃ r, rem q (r²) = rem q ((q − 1) d) ⇒ ∃ u t, (2u + 1)² + d = t q
    not_inert      q odd prime, −d a square mod q ⇒ ¬ Inert K q
    not_sq_inert   q odd inert prime, q ≠ d ⇒ ¬ Sq d q
    aZ_qsq_neg     q odd inert prime, q ≠ d ⇒ aZ(q²) = −q
    aZ_rec_inert   q odd inert: aZ(q^{m+2}) = aZ(q) aZ(q^{m+1}) − q aZ(q^m)   (same recursion as at split primes)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ALocal
import lib.QRNegD
import lib.PrimeBridge
import lib.PrimePow

namespace LibAQSign
open LibInt LibGcd LibNormPiA LibNormCS LibPowCover LibResNorm LibSignTable LibNormalize LibASum LibARat
  LibInertA LibFactorStrict LibFactorO LibHeckeS LibALocal FTAChain QRChain LibQRNegD

theorem sq_to_rem (m q : Nat) (h : Sq (m + 1) (q : Int)) : ∃ x, rem (m + 1) (x * x) = rem (m + 1) q := by
  obtain ⟨s, c, hc⟩ := h
  refine ⟨s.natAbs, ?_⟩
  have e1 : ((s.natAbs * s.natAbs : Nat) : Int) = s * s := Int.natAbs_mul_self
  rw [← e1] at hc
  cases c with
  | ofNat c =>
    have : s.natAbs * s.natAbs = c * (m + 1) + q := by
      apply Int.ofNat.inj
      show ((s.natAbs * s.natAbs : Nat) : Int) = ((c : Int) * ((m + 1 : Nat) : Int) + (q : Int))
      have h2 : ((s.natAbs * s.natAbs : Nat) : Int) = ((s.natAbs * s.natAbs : Nat) : Int) - (q : Int) + (q : Int) := by lib_int
      rw [h2, hc]
      show ((m + 1 : Nat) : Int) * (c : Int) + (q : Int) = _
      lib_int
    rw [this, rem_add_mul]
  | negSucc c =>
    have : q = (c + 1) * (m + 1) + s.natAbs * s.natAbs := by
      apply Int.ofNat.inj
      show (q : Int) = (((c : Int) + 1) * ((m + 1 : Nat) : Int) + ((s.natAbs * s.natAbs : Nat) : Int))
      have h2 : (q : Int) = ((s.natAbs * s.natAbs : Nat) : Int) - (((s.natAbs * s.natAbs : Nat) : Int) - (q : Int)) := by
        lib_int
      rw [h2, hc]
      show _ - ((m + 1 : Nat) : Int) * (-((c : Int) + 1)) = _
      lib_int
    rw [this, rem_add_mul]

theorem odd_rep (c d r : Nat) (hr : rem (c + 1 + (c + 1) + 1) (r * r) = rem (c + 1 + (c + 1) + 1) ((c + 1 + (c + 1)) * d)) :
    ∃ u t, (u + u + 1) * (u + u + 1) + d = t * (c + 1 + (c + 1) + 1) := by
  have h0 : rem (c + 1 + (c + 1) + 1) (r * r + d) = 0 := by
    rw [rem_add_congr2 _ _ _ _ _ hr rfl, show (c + 1 + (c + 1)) * d + d = d * (c + 1 + (c + 1) + 1) by lib_nat]
    exact rem_zero_of_dv _ _ ⟨d, rfl⟩
  obtain ⟨t, ht⟩ := dv_of_rem_zero _ _ h0
  cases even_or_odd r with
  | inl hev =>
    obtain ⟨b, hb⟩ := hev
    refine ⟨b + c + 1, t + (r + r) + (c + 1 + (c + 1) + 1), ?_⟩
    have : (b + c + 1 + (b + c + 1) + 1) * (b + c + 1 + (b + c + 1) + 1) + d
        = (r * r + d) + (r + r + (c + 1 + (c + 1) + 1)) * (c + 1 + (c + 1) + 1) := by rw [hb]; lib_nat
    rw [this, ht]; lib_nat
  | inr hod =>
    obtain ⟨b, hb⟩ := hod
    exact ⟨b, t, by rw [← hb]; exact ht⟩

theorem not_dvd_small {q n : Nat} (h0 : 0 < n) (hlt : n < q) : ¬ q ∣ n := fun ⟨c, hc⟩ => by
  cases c with
  | zero => rw [hc, Nat.mul_zero] at h0; exact Nat.lt_irrefl 0 h0
  | succ c =>
    have : q ≤ n := by rw [hc]; show q ≤ q * c + q; exact Nat.le_add_left q _
    exact Nat.lt_irrefl n (Nat.lt_of_lt_of_le hlt this)

/-- **−d a square mod q ⇒ q is not inert.** -/
theorem not_inert (K : Int) (c d : Nat) (hK : 4 * K - 1 = (d : Int))
    (hP : ∀ x, x ∣ c + 1 + (c + 1) + 1 → x = 1 ∨ x = c + 1 + (c + 1) + 1)
    (hr : ∃ r, rem (c + 1 + (c + 1) + 1) (r * r) = rem (c + 1 + (c + 1) + 1) ((c + 1 + (c + 1)) * d)) :
    ¬ Inert K (c + 1 + (c + 1) + 1) := fun hI => by
  obtain ⟨r, hr⟩ := hr
  obtain ⟨u, t, hut⟩ := odd_rep c d r hr
  have h4 : IDv ((c + 1 + (c + 1) + 1 : Nat) : Int) (2 * (2 * N K (u : Int) 1)) := ⟨(t : Int), by
    have e : ((u + u + 1) * (u + u + 1) + d : Nat) = ((t * (c + 1 + (c + 1) + 1) : Nat) : Int) := by rw [hut]
    have e2 : (2 : Int) * (2 * N K (u : Int) 1) = (((u + u + 1) * (u + u + 1) + d : Nat) : Int) := by
      show _ = ((u : Int) + u + 1) * ((u : Int) + u + 1) + (d : Int)
      rw [← hK]; unfold N; lib_int
    rw [e2, e]
    show (t : Int) * ((c + 1 + (c + 1) + 1 : Nat) : Int) = _
    lib_int⟩
  have hq2 : ¬ IDv ((c + 1 + (c + 1) + 1 : Nat) : Int) 2 := fun h =>
    not_dvd_small (by decide) (show 2 < c + 1 + (c + 1) + 1 by
      rw [show c + 1 + (c + 1) + 1 = (c + c) + 1 + 1 + 1 by lib_nat]
      exact Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_pos _))) (idv_natAbs h)
  have hN : IDv ((c + 1 + (c + 1) + 1 : Nat) : Int) (N K (u : Int) 1) := by
    cases euclid_int hP h4 with
    | inl h => exact absurd h hq2
    | inr h =>
      cases euclid_int hP h with
      | inl h' => exact absurd h' hq2
      | inr h' => exact h'
  have h1 := (hI (u : Int) 1 hN).2
  exact not_dvd_small (Nat.succ_pos 0) (show 1 < c + 1 + (c + 1) + 1 by
    rw [show c + 1 + (c + 1) + 1 = (c + c) + 1 + 1 + 1 by lib_nat]
    exact Nat.succ_lt_succ (Nat.succ_pos _)) (idv_natAbs h1)

/-- **An odd inert prime is not a square mod d.** -/
theorem not_sq_inert (k a c : Nat) (hd4 : 4 * ((k + 2 : Nat) : Int) - 1 = ((a + a + 1 + (a + a + 1) + 1 : Nat) : Int))
    (hD : Pr (a + a + 1 + (a + a + 1) + 1)) (hq : Pr (c + 1 + (c + 1) + 1)) (hne : a + a + 1 ≠ c + 1)
    (hI : Inert ((k + 2 : Nat) : Int) (c + 1 + (c + 1) + 1)) :
    ¬ Sq (a + a + 1 + (a + a + 1) + 1) ((c + 1 + (c + 1) + 1 : Nat) : Int) := fun hs => by
  have hsq := sq_to_rem (a + a + 1 + (a + a + 1)) _ hs
  have hneg := negd_sq a c hD hq hne hsq
  have hP : ∀ x, x ∣ c + 1 + (c + 1) + 1 → x = 1 ∨ x = c + 1 + (c + 1) + 1 :=
    (LibPrimeB.prime_of_Pr hq).2
  exact not_inert _ c _ hd4 hP hneg hI

/-- **aZ(q²) = −q for an odd inert prime q.** -/
theorem aZ_qsq_neg (k e c : Nat) (h1d : 1 < e + 1) (hp : primeT (e + 1) = true) (hn : negT (e + 1) = true)
    (hpm : pmT (e + 1) = true) (hK : 4 * ((k + 2 : Nat) : Int) - 1 = ((e + 1 : Nat) : Int))
    (hq : LibPrimePow.Prime (c + 1 + (c + 1) + 1)) (hqd : c + 1 + (c + 1) + 1 ≠ e + 1)
    (hI : Inert ((k + 2 : Nat) : Int) (c + 1 + (c + 1) + 1)) :
    aZ k e ((c + 1 + (c + 1) + 1) * (c + 1 + (c + 1) + 1)) = -((c + 1 + (c + 1) + 1 : Nat) : Int) := by
  have he : e + 1 = k + 1 + (k + 1) + 1 + (k + 1 + (k + 1) + 1) + 1 := by
    apply Int.ofNat.inj
    show ((e + 1 : Nat) : Int) = ((k + 1 + (k + 1) + 1 + (k + 1 + (k + 1) + 1) + 1 : Nat) : Int)
    rw [← hK]
    show 4 * ((k : Int) + 2) - 1 = (k : Int) + 1 + ((k : Int) + 1) + 1 + ((k : Int) + 1 + ((k : Int) + 1) + 1) + 1
    lib_int
  have hDp : ∀ x, x ∣ e + 1 → x = 1 ∨ x = e + 1 := prime_of_table h1d hp
  have hD : Pr (k + 1 + (k + 1) + 1 + (k + 1 + (k + 1) + 1) + 1) :=
    LibPrimeB.Pr_of_prime (he ▸ ⟨h1d, hDp⟩)
  have hQ : Pr (c + 1 + (c + 1) + 1) := LibPrimeB.Pr_of_prime hq
  have hne : k + 1 + (k + 1) + 1 ≠ c + 1 := fun h => by
    apply hqd; rw [he, h]
  have hq1 : 1 < c + 1 + (c + 1) + 1 := hq.1
  have hidv : ¬ IDv ((e + 1 : Nat) : Int) ((c + 1 + (c + 1) + 1 : Nat) : Int) := fun h => by
    cases hq.2 _ (idv_natAbs h) with
    | inl e1 => rw [e1] at h1d; exact Nat.lt_irrefl 1 h1d
    | inr e2 => exact hqd e2.symm
  obtain ⟨s, hs, hN, ha⟩ := a_inert_sq k e h1d hp hn hpm _ hq1 hI hidv
  show (aS k e _).1 = _
  rw [ha]
  cases hs with
  | inr e2 => rw [e2]; rfl
  | inl e1 =>
    exfalso
    rw [e1] at hN
    have hsq := hN.2
    have hr : rho ((k + 2 : Nat) : Int) (((c + 1 + (c + 1) + 1 : Nat) : Int), 0) = ((c + 1 + (c + 1) + 1 : Nat) : Int) := by
      show ((c + 1 + (c + 1) + 1 : Nat) : Int) + 2 * ((k + 2 : Nat) : Int) * 0 = _
      generalize ((c + 1 + (c + 1) + 1 : Nat) : Int) = Q
      generalize ((k + 2 : Nat) : Int) = K'
      lib_int
    rw [hr, he] at hsq
    have hd4 : 4 * ((k + 2 : Nat) : Int) - 1 = ((k + 1 + (k + 1) + 1 + (k + 1 + (k + 1) + 1) + 1 : Nat) : Int) := by
      rw [hK, he]
    exact not_sq_inert k (k + 1) c hd4 hD hQ hne hI hsq

/-- **The Hecke recursion at an odd inert prime:** aZ(q^{m+2}) = aZ(q) aZ(q^{m+1}) − q aZ(q^m). -/
theorem aZ_rec_inert (k e c : Nat) (h1d : 1 < e + 1) (hp : primeT (e + 1) = true) (hn : negT (e + 1) = true)
    (hpm : pmT (e + 1) = true) (hK : 4 * ((k + 2 : Nat) : Int) - 1 = ((e + 1 : Nat) : Int))
    (hq : LibPrimePow.Prime (c + 1 + (c + 1) + 1)) (hqd : c + 1 + (c + 1) + 1 ≠ e + 1)
    (hI : Inert ((k + 2 : Nat) : Int) (c + 1 + (c + 1) + 1)) (m : Nat) :
    aZ k e (LibARec.pN (c + 1 + (c + 1) + 1) (m + 2)) =
      aZ k e (c + 1 + (c + 1) + 1) * aZ k e (LibARec.pN (c + 1 + (c + 1) + 1) (m + 1))
        - ((c + 1 + (c + 1) + 1 : Nat) : Int) * aZ k e (LibARec.pN (c + 1 + (c + 1) + 1) m) := by
  have hq1 : 1 < c + 1 + (c + 1) + 1 := hq.1
  have hidv : ¬ IDv ((e + 1 : Nat) : Int) ((c + 1 + (c + 1) + 1 : Nat) : Int) := fun h => by
    cases hq.2 _ (idv_natAbs h) with
    | inl e1 => rw [e1] at h1d; exact Nat.lt_irrefl 1 h1d
    | inr e2 => exact hqd e2.symm
  rw [aZ_qrec k e h1d hp hn hpm hK _ hq1 hI hidv m, aZ_qsq_neg k e c h1d hp hn hpm hK hq hqd hI,
    aZ_inert k e _ hq1 hI]
  generalize aZ k e (LibARec.pN (c + 1 + (c + 1) + 1) (m + 1)) = A
  generalize aZ k e (LibARec.pN (c + 1 + (c + 1) + 1) m) = B
  generalize ((c + 1 + (c + 1) + 1 : Nat) : Int) = Q
  lib_int

end LibAQSign

#print axioms LibAQSign.sq_to_rem
#print axioms LibAQSign.odd_rep
#print axioms LibAQSign.not_inert
#print axioms LibAQSign.not_sq_inert
#print axioms LibAQSign.aZ_qsq_neg
#print axioms LibAQSign.aZ_rec_inert

#print axioms LibAQSign.not_dvd_small
