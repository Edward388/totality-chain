/-
  lib/PrimeRepCount.lean — T46 shared library (G2352–G2354, for agent1 T48 (aₚ = tr π) and agent2):
  consequences of lib/PrimeRepUnique for N(x, y) = x² + xy + Ky² (K ≥ 2).
    trace_unique   p = N(x, y) = N(u, v) prime ⇒ (2u + v)² = (2x + y)² and v² = y²   (|aₚ| = |tr π| is well defined)
    not_half       p = N(x, y) prime, p ∤ 4K − 1 ⇒ y ≠ −2x
    four_distinct  p ∤ 4K − 1 ⇒ ±(x, y), ±(x + y, −y) are pairwise distinct (exactly four representations)
    sqrt_of_prim   n = N(x, y), xv − yu = 1 ⇒ n ∣ s² + (4K − 1), s = 2(xu + yu + Kyv) + 1   (no primality)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.PrimeRepUnique
import lib.RootOfRep
import lib.SqrtOfRep

namespace LibPrimeRepCount
open LibInt LibGcd LibNormPiA LibNormCS LibPrimeRepUnique LibSqrtOfRep

/-- **The trace is unique up to sign.** -/
theorem trace_unique (k : Nat) {p : Nat} (hP : ∀ d, d ∣ p → d = 1 ∨ d = p) (h1 : 1 < p) (x y u v : Int)
    (hxy : N ((k + 2 : Nat) : Int) x y = (p : Int)) (huv : N ((k + 2 : Nat) : Int) u v = (p : Int)) :
    (2 * u + v) * (2 * u + v) = (2 * x + y) * (2 * x + y) ∧ v * v = y * y := by
  rcases prime_rep_unique k hP h1 x y u v hxy huv with ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩ <;>
    (rw [hu, hv]; exact ⟨by lib_int, by lib_int⟩)

theorem two_ne_zero' : (2 : Int) ≠ 0 := fun h => Nat.noConfusion (Int.ofNat.inj h)

/-- 2z = 0 ⇒ z = 0. -/
theorem half_zero {z : Int} (h : z = -z) : z = 0 := by
  have h2 : 2 * z = 0 := by
    calc 2 * z = z - (-z) + 0 * z := by lib_int
      _ = (-z) - (-z) + 0 * z := by rw [← h]
      _ = 0 := by lib_int
  exact (int_mul_zero h2).elim (fun h' => absurd h' two_ne_zero') id

/-- y ≠ 0 for a prime value. -/
theorem y_ne_zero {p : Nat} (hP : ∀ d, d ∣ p → d = 1 ∨ d = p) (h1 : 1 < p) (K x y : Int)
    (h : N K x y = (p : Int)) : y ≠ 0 := fun hy =>
  not_dvd_y hP h1 K x y h ⟨0, by rw [hy]; lib_int⟩

/-- **y ≠ −2x** unless p ∣ 4K − 1 (then N(x, −2x) = (4K − 1)x²). -/
theorem not_half {p : Nat} (hP : ∀ d, d ∣ p → d = 1 ∨ d = p) (h1 : 1 < p) (K x y : Int)
    (hd : ¬ IDv (p : Int) (4 * K - 1)) (h : N K x y = (p : Int)) : y ≠ -2 * x := fun hy => by
  have e : (4 * K - 1) * (x * x) = (p : Int) := by rw [← h, hy]; unfold N; lib_int
  have hdx : IDv (p : Int) ((4 * K - 1) * (x * x)) := ⟨1, by rw [e]; lib_int⟩
  cases euclid_int hP hdx with
  | inl h' => exact hd h'
  | inr hxx =>
    obtain ⟨m, hm⟩ := (euclid_int hP hxx).elim id id
    have e3 : (4 * K - 1) * (x * x) = (p : Int) * ((p : Int) * ((4 * K - 1) * (m * m))) := by
      rw [hm]; lib_int
    have e2 : (p : Int) * ((p : Int) * ((4 * K - 1) * (m * m))) = (p : Int) := e3.symm.trans e
    have en := congrArg Int.natAbs e2
    rw [natAbs_mul, natAbs_mul] at en
    exact no_sq_dvd h1 _ en

/-- **Exactly four representations** when p ∤ 4K − 1: ±(x, y), ±(x + y, −y) pairwise distinct. -/
theorem four_distinct {p : Nat} (hP : ∀ d, d ∣ p → d = 1 ∨ d = p) (h1 : 1 < p) (K x y : Int)
    (hd : ¬ IDv (p : Int) (4 * K - 1)) (h : N K x y = (p : Int)) :
    ¬ (x = -x ∧ y = -y) ∧ ¬ (x = x + y ∧ y = -y) ∧ ¬ (x = -(x + y) ∧ y = y) ∧
    ¬ (-x = x + y ∧ -y = -y) ∧ ¬ (-x = -(x + y) ∧ -y = y) ∧ ¬ (x + y = -(x + y) ∧ -y = y) := by
  have hy0 := y_ne_zero hP h1 K x y h
  have hy2 := not_half hP h1 K x y hd h
  refine ⟨fun ⟨_, e⟩ => hy0 (half_zero e), fun ⟨_, e⟩ => hy0 (half_zero e), fun ⟨e, _⟩ => hy2 ?_,
    fun ⟨e, _⟩ => hy2 ?_, fun ⟨_, e⟩ => hy0 (half_zero e.symm),
    fun ⟨_, e⟩ => hy0 (half_zero e.symm)⟩
  · calc y = (x + y) - x := by lib_int
      _ = -x - x := by rw [show x + y = -x by rw [show x + y = -(-(x + y)) by lib_int, ← e]]
      _ = -2 * x := by lib_int
  · calc y = (x + y) - x := by lib_int
      _ = -x - x := by rw [← e]
      _ = -2 * x := by lib_int

/-- **Primitive representation ⇒ square root of −(4K − 1)** modulo n (any n). -/
theorem sqrt_of_prim (K x y u v : Int) (h : x * v - y * u = 1) :
    IDv (N K x y) ((2 * (x * u + y * u + K * (y * v)) + 1) * (2 * (x * u + y * u + K * (y * v)) + 1) + (4 * K - 1)) := by
  obtain ⟨c, hc⟩ := LibRootOfRep.dvd_of_rep K x y u v h
  refine ⟨4 * c, ?_⟩
  have e : (2 * (x * u + y * u + K * (y * v)) + 1) * (2 * (x * u + y * u + K * (y * v)) + 1) + (4 * K - 1)
      = 4 * ((x * u + y * u + K * (y * v)) * (x * u + y * u + K * (y * v)) + (x * u + y * u + K * (y * v)) + K) := by
    lib_int
  rw [e, hc]; lib_int

end LibPrimeRepCount

#print axioms LibPrimeRepCount.trace_unique
#print axioms LibPrimeRepCount.half_zero
#print axioms LibPrimeRepCount.y_ne_zero
#print axioms LibPrimeRepCount.not_half
#print axioms LibPrimeRepCount.four_distinct
#print axioms LibPrimeRepCount.sqrt_of_prim

#print axioms LibPrimeRepCount.two_ne_zero'
