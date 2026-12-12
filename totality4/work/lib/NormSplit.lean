/-
  lib/NormSplit.lean — T46 shared library (G2429–G2431, for agent1 T48 (Hecke coefficients a(p) of the CM form)):
  normalized elements of prime norm in O = ℤ[θ] (θ² = θ − K, d = 4K − 1).
    res_cj        ρ(β̄) − ρ(β) = −d β₂
    nrm_cj        β normalized ⇒ β̄ normalized
    split_two     p split, p ≠ d: the normalized elements of norm p are exactly π and π̄
    split_ne      π ≠ π̄
    split_trace   π + π̄ = (2x + y, 0)            (so a(p) = tr π)
    split_exists  p split, p ≠ d ⇒ some normalized π has norm p
    inert_nrm     (q, 0) normalized ⇔ d ∤ q and q a square mod d
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.NormFactor
import lib.PrimeRepCount
import lib.HeckeS

namespace LibNormSplit
open LibInt LibGcd LibNormPiA LibNormCS LibPowCover LibResNorm LibSignTable LibNormalize LibInertPow
  LibPrimeRepUnique LibPrimeRepCount LibHeckeS

theorem res_cj (K : Int) : ∀ a : Int × Int, rho K (cj a) - rho K a = -(4 * K - 1) * a.2
  | (x, y) => by show (x + y + 2 * K * -y) - (x + 2 * K * y) = -(4 * K - 1) * y; lib_int

/-- **Conjugation preserves normalization.** -/
theorem nrm_cj {d : Nat} (K : Int) (hK : 4 * K - 1 = (d : Int)) (β : Int × Int) (h : Nrm d K β) : Nrm d K (cj β) := by
  have hdiff : IDv (d : Int) (rho K β - rho K (cj β)) := ⟨β.2, by
    have e : rho K β - rho K (cj β) = -(rho K (cj β) - rho K β) := by lib_int
    rw [e, res_cj, hK]; lib_int⟩
  refine ⟨fun ⟨c, hc⟩ => h.1 ⟨c + β.2, ?_⟩, sq_congr h.2 hdiff⟩
  have e : rho K β = (rho K β - rho K (cj β)) + rho K (cj β) := by lib_int
  rw [e, res_cj' K β, hc, hK]; lib_int
where
  res_cj' (K : Int) (β : Int × Int) : rho K β - rho K (cj β) = (4 * K - 1) * β.2 := by
    have e : rho K β - rho K (cj β) = -(rho K (cj β) - rho K β) := by lib_int
    rw [e, res_cj]; lib_int

/-- **Normalized elements of split prime norm are π and π̄.** -/
theorem split_two (k e : Nat) (h1 : 1 < e + 1) (hp : primeT (e + 1) = true) (hn : negT (e + 1) = true)
    (hpm : pmT (e + 1) = true) (hK : 4 * ((k + 2 : Nat) : Int) - 1 = ((e + 1 : Nat) : Int))
    {p : Nat} (hP : ∀ d, d ∣ p → d = 1 ∨ d = p) (hp1 : 1 < p) (x y : Int)
    (hxy : N ((k + 2 : Nat) : Int) x y = (p : Int)) (hπ : Nrm (e + 1) ((k + 2 : Nat) : Int) (x, y))
    (u : Int × Int) (hu : Nm ((k + 2 : Nat) : Int) u = (p : Int)) (hun : Nrm (e + 1) ((k + 2 : Nat) : Int) u) :
    u = (x, y) ∨ u = cj (x, y) := by
  obtain ⟨u1, u2⟩ := u
  rcases prime_rep_unique k hP hp1 x y u1 u2 hxy hu with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
  · rw [a, b]; exact Or.inl rfl
  · exfalso
    have eu : ((u1, u2) : Int × Int) = neg (x, y) := by rw [a, b]; rfl
    rw [eu] at hun
    exact nrm_sign e h1 hp hn hpm _ (x, y) hπ hun
  · rw [a, b]; exact Or.inr rfl
  · exfalso
    have eu : ((u1, u2) : Int × Int) = neg (cj (x, y)) := by
      rw [a, b]; exact pair_eq rfl (by show y = -(-y); lib_int)
    rw [eu] at hun
    exact nrm_sign e h1 hp hn hpm _ (cj (x, y)) (nrm_cj _ hK (x, y) hπ) hun

/-- π ≠ π̄ for p ∤ d. -/
theorem split_ne {p : Nat} (hP : ∀ d, d ∣ p → d = 1 ∨ d = p) (hp1 : 1 < p) (K x y : Int)
    (hd : ¬ IDv (p : Int) (4 * K - 1)) (h : N K x y = (p : Int)) : ((x, y) : Int × Int) ≠ cj (x, y) := fun e =>
  (four_distinct hP hp1 K x y hd h).2.1 ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩

/-- **a(p) = tr π.** -/
theorem split_trace (x y : Int) : add (x, y) (cj (x, y)) = (2 * x + y, 0) := by
  show ((x + (x + y), y + -y) : Int × Int) = (2 * x + y, 0)
  exact pair_eq (by lib_int) (by lib_int)

/-- p ∤ d for primes p ≠ d. -/
theorem p_ndvd_d {p d : Nat} (hD : ∀ e, e ∣ d → e = 1 ∨ e = d) (hp1 : 1 < p) (hpd : p ≠ d) :
    ¬ IDv (p : Int) (d : Int) := fun h => by
  cases hD p (idv_natAbs h) with
  | inl e1 => rw [e1] at hp1; exact Nat.lt_irrefl 1 hp1
  | inr e2 => exact hpd e2

/-- **A split prime p ≠ d has a normalized element of norm p.** -/
theorem split_exists (e : Nat) (h1 : 1 < e + 1) (hp : primeT (e + 1) = true) (hn : negT (e + 1) = true)
    (hpm : pmT (e + 1) = true) (K : Int) (hK : 4 * K - 1 = ((e + 1 : Nat) : Int))
    {p : Nat} (hP : ∀ d, d ∣ p → d = 1 ∨ d = p) (hpd : p ≠ e + 1)
    (π : Int × Int) (hπ : Nm K π = (p : Int)) :
    ∃ π' : Int × Int, Nm K π' = (p : Int) ∧ Nrm (e + 1) K π' ∧ (π' = π ∨ π' = neg π) := by
  have hr := res_split h1 hP hpd K hK π hπ
  cases (nrm_one_of e h1 hp hn hpm K π hr).1 with
  | inl h => exact ⟨π, hπ, h, Or.inl rfl⟩
  | inr h =>
    refine ⟨neg π, ?_, h, Or.inr rfl⟩
    obtain ⟨x, y⟩ := π
    show N K (-x) (-y) = _
    rw [← hπ]; show N K (-x) (-y) = N K x y; unfold N; lib_int

/-- **(q, 0) is normalized iff d ∤ q and q is a square mod d.** -/
theorem inert_nrm (d : Nat) (K q : Int) : Nrm d K (q, 0) ↔ (¬ IDv (d : Int) q ∧ Sq d q) := by
  have e : rho K ((q, 0) : Int × Int) = q := by show q + 2 * K * 0 = q; lib_int
  exact ⟨fun h => by rw [Nrm, e] at h; exact h, fun h => by rw [Nrm, e]; exact h⟩

end LibNormSplit

#print axioms LibNormSplit.res_cj
#print axioms LibNormSplit.nrm_cj
#print axioms LibNormSplit.split_two
#print axioms LibNormSplit.split_ne
#print axioms LibNormSplit.split_trace
#print axioms LibNormSplit.p_ndvd_d
#print axioms LibNormSplit.split_exists
#print axioms LibNormSplit.inert_nrm
