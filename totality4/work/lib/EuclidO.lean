/-
  lib/EuclidO.lean — T46 shared library (G2404–G2408, for agent1 T48 (uniqueness of factorization)):
  Euclid's lemma for prime elements of O = ℤ[θ] (θ² = θ − K).  For π = (x, y) the cross term
  c_π(β) = x·b₂ − y·b₁ is (up to the unit −y) the reduction map O → 𝔽_p, θ ↦ −x/y.
    mul_cross     y·c(αβ) + c(α)c(β) = a₂b₂·N(π)
    norm_cross    y²·N(β) = b₂²·N(π) − c(β)(2x + y)b₂ + c(β)²
    dvd_iff_cross p = N(π) prime:  π ∣ β ↔ p ∣ c_π(β)
    euclid_pi     π ∣ αβ ⇒ π ∣ α ∨ π ∣ β
    euclid_inert  q inert, (q, 0) ∣ αβ ⇒ (q, 0) ∣ α ∨ (q, 0) ∣ β
    cancel_mul    N(π) = p > 1, πγ = πγ′ ⇒ γ = γ′
    unit_of_norm1 K ≥ 2, N(γ) = 1 ⇒ γ = ±1;  pi_in_list: π ∣ prodL L (atoms) ⇒ some g ∈ L is ±π
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.FactorStrict

namespace LibEuclidO
open LibInt LibGcd LibNormPiA LibNormCS LibPrimeRepUnique LibNormClassify LibPiDvd LibPowCover LibInertDvd
  LibSqrtOfRep LibPeel LibFactorO LibFactorStrict

def cr (π β : Int × Int) : Int := π.1 * β.2 - π.2 * β.1

/-- divisibility in O -/
def Dv (K : Int) (π β : Int × Int) : Prop := ∃ γ : Int × Int, β = mul K π γ

theorem mul_cross (K : Int) : ∀ π α β : Int × Int,
    π.2 * cr π (mul K α β) + cr π α * cr π β = α.2 * β.2 * Nm K π
  | (x, y), (a1, a2), (b1, b2) => by
    show y * (x * mulB K a1 a2 b1 b2 - y * mulA K a1 a2 b1 b2) + (x * a2 - y * a1) * (x * b2 - y * b1) = a2 * b2 * N K x y
    unfold mulA mulB N; lib_int

theorem norm_cross (K : Int) : ∀ π β : Int × Int,
    π.2 * π.2 * Nm K β = β.2 * β.2 * Nm K π - cr π β * ((2 * π.1 + π.2) * β.2) + cr π β * cr π β
  | (x, y), (b1, b2) => by
    show y * y * N K b1 b2 = b2 * b2 * N K x y - (x * b2 - y * b1) * ((2 * x + y) * b2) + (x * b2 - y * b1) * (x * b2 - y * b1)
    unfold N; lib_int

/-- **π ∣ β ↔ p ∣ c_π(β).** -/
theorem dvd_iff_cross {p : Nat} (hP : ∀ d, d ∣ p → d = 1 ∨ d = p) (h1 : 1 < p) (K : Int) (π : Int × Int)
    (hπ : Nm K π = (p : Int)) (β : Int × Int) : Dv K π β ↔ IDv (p : Int) (cr π β) := by
  obtain ⟨x, y⟩ := π
  have hy : ¬ IDv (p : Int) y := not_dvd_y hP h1 K x y hπ
  constructor
  · intro ⟨γ, hγ⟩
    have e := mul_cross K (x, y) (x, y) γ
    have e0 : cr (x, y) (x, y) = 0 := by show x * y - y * x = 0; lib_int
    rw [e0, ← hγ, hπ] at e
    -- y · c(β) = y · (γ₂ p)
    have e2 : y * (cr (x, y) β - γ.2 * (p : Int)) = 0 := by
      have : y * (cr (x, y) β - γ.2 * (p : Int)) = (y * cr (x, y) β + 0 * cr (x, y) γ) - y * γ.2 * (p : Int) := by lib_int
      rw [this, show (x, y).2 = y from rfl] at *
      rw [this, e]; lib_int
    cases int_mul_zero e2 with
    | inl h0 => exact absurd ⟨0, by rw [h0]; lib_int⟩ hy
    | inr h0 => exact ⟨γ.2, by
        calc cr (x, y) β = (cr (x, y) β - γ.2 * (p : Int)) + γ.2 * (p : Int) := by lib_int
          _ = 0 + γ.2 * (p : Int) := by rw [h0]
          _ = (p : Int) * γ.2 := by lib_int⟩
  · intro hc
    obtain ⟨b1, b2⟩ := β
    -- p ∣ y² N(β) ⇒ p ∣ N(β)
    have hN : IDv (p : Int) (y * (y * N K b1 b2)) := by
      obtain ⟨c, hc'⟩ := hc
      have hxy : N K x y = (p : Int) := hπ
      have e' : y * y * N K b1 b2 = b2 * b2 * N K x y - cr (x, y) (b1, b2) * ((2 * x + y) * b2)
          + cr (x, y) (b1, b2) * cr (x, y) (b1, b2) := norm_cross K (x, y) (b1, b2)
      refine ⟨b2 * b2 - c * ((2 * x + y) * b2) + c * ((p : Int) * c), ?_⟩
      calc y * (y * N K b1 b2) = y * y * N K b1 b2 := by lib_int
        _ = _ := e'
        _ = _ := by rw [hxy, hc']; lib_int
    have hN' : IDv (p : Int) (N K b1 b2) :=
      (euclid_int hP hN).elim (fun h => absurd h hy) (fun h => (euclid_int hP h).elim (fun h' => absurd h' hy) id)
    obtain ⟨n, m, hu, hv⟩ := pi_dvd hP h1 K x y b1 b2 hπ hN' hc
    exact ⟨(n, m), pair_eq hu hv⟩

/-- **Euclid's lemma for π.** -/
theorem euclid_pi {p : Nat} (hP : ∀ d, d ∣ p → d = 1 ∨ d = p) (h1 : 1 < p) (K : Int) (π : Int × Int)
    (hπ : Nm K π = (p : Int)) (α β : Int × Int) (h : Dv K π (mul K α β)) : Dv K π α ∨ Dv K π β := by
  have hc := (dvd_iff_cross hP h1 K π hπ (mul K α β)).1 h
  have hprod : IDv (p : Int) (cr π α * cr π β) := by
    obtain ⟨c, hc'⟩ := hc
    refine ⟨α.2 * β.2 - π.2 * c, ?_⟩
    have e := mul_cross K π α β
    have e' : cr π α * cr π β = α.2 * β.2 * Nm K π - π.2 * cr π (mul K α β) := by rw [← e]; lib_int
    rw [e', hπ, hc']; lib_int
  cases euclid_int hP hprod with
  | inl h' => exact Or.inl ((dvd_iff_cross hP h1 K π hπ α).2 h')
  | inr h' => exact Or.inr ((dvd_iff_cross hP h1 K π hπ β).2 h')

/-- (q, 0) ∣ β ↔ q ∣ both coordinates. -/
theorem dv_scal (K : Int) (q : Int) (u v : Int) (hu : IDv q u) (hv : IDv q v) : Dv K (q, 0) (u, v) := by
  obtain ⟨a, ha⟩ := hu
  obtain ⟨b, hb⟩ := hv
  exact ⟨(a, b), by rw [ha, hb]; exact scal_eq K q a b⟩

/-- **Euclid's lemma for an inert rational prime.** -/
theorem euclid_inert {q : Nat} (hQ : ∀ d, d ∣ q → d = 1 ∨ d = q) (K : Int) (hin : Inert K q) (α β : Int × Int)
    (h : Dv K ((q : Int), 0) (mul K α β)) : Dv K ((q : Int), 0) α ∨ Dv K ((q : Int), 0) β := by
  obtain ⟨⟨g1, g2⟩, hg⟩ := h
  have hN : IDv (q : Int) (Nm K α * Nm K β) := by
    refine ⟨(q : Int) * N K g1 g2, ?_⟩
    rw [← norm_mul', hg]
    show N K (mulA K (q : Int) 0 g1 g2) (mulB K (q : Int) 0 g1 g2) = _
    unfold mulA mulB N; lib_int
  cases euclid_int hQ hN with
  | inl h' =>
    obtain ⟨a1, a2⟩ := α
    obtain ⟨hu, hv⟩ := hin a1 a2 h'
    exact Or.inl (dv_scal K _ a1 a2 hu hv)
  | inr h' =>
    obtain ⟨b1, b2⟩ := β
    obtain ⟨hu, hv⟩ := hin b1 b2 h'
    exact Or.inr (dv_scal K _ b1 b2 hu hv)

/-- **Cancellation.** -/
theorem cancel_mul {p : Nat} (h1 : 1 < p) (K : Int) (π : Int × Int) (hπ : Nm K π = (p : Int)) (γ γ' : Int × Int)
    (h : mul K π γ = mul K π γ') : γ = γ' := by
  have key : ∀ g : Int × Int, mul K (cj π) (mul K π g) = ((p : Int) * g.1, (p : Int) * g.2) := fun g => by
    obtain ⟨x, y⟩ := π
    obtain ⟨g1, g2⟩ := g
    have hxy : N K x y = (p : Int) := hπ
    rw [← hxy]
    show ((mulA K (x + y) (-y) (mulA K x y g1 g2) (mulB K x y g1 g2), mulB K (x + y) (-y) (mulA K x y g1 g2) (mulB K x y g1 g2)) : Int × Int)
      = (N K x y * g1, N K x y * g2)
    unfold mulA mulB N; exact pair_eq (by lib_int) (by lib_int)
  have e := congrArg (mul K (cj π)) h
  rw [key, key] at e
  obtain ⟨g1, g2⟩ := γ
  obtain ⟨g1', g2'⟩ := γ'
  have e1 : (p : Int) * g1 = (p : Int) * g1' := congrArg Prod.fst e
  have e2 : (p : Int) * g2 = (p : Int) * g2' := congrArg Prod.snd e
  rw [cancel_p h1 e1, cancel_p h1 e2]

theorem unit_of_norm1 (k : Nat) : ∀ γ : Int × Int, Nm ((k + 2 : Nat) : Int) γ = 1 → γ = (1, 0) ∨ γ = (-1, 0)
  | (g1, g2), h => by
    obtain ⟨hv, hu⟩ := LibUnitGen.unit_gen k g1 g2 h
    cases hu with
    | inl e => exact Or.inl (by rw [e, hv])
    | inr e => exact Or.inr (by rw [e, hv])

/-- an atom divisible by π (N π = p prime) is ±π. -/
theorem atom_of_dvd (k : Nat) {p : Nat} (hP : ∀ d, d ∣ p → d = 1 ∨ d = p) (h1 : 1 < p) (π : Int × Int)
    (hπ : Nm ((k + 2 : Nat) : Int) π = (p : Int)) (g : Int × Int) (hg : AtomS ((k + 2 : Nat) : Int) g)
    (h : Dv ((k + 2 : Nat) : Int) π g) : g = π ∨ g = neg π := by
  obtain ⟨γ, hγ⟩ := h
  obtain ⟨q, ⟨hq1, hqP⟩, hq⟩ := hg
  have hNg : Nm ((k + 2 : Nat) : Int) g = (p : Int) * Nm ((k + 2 : Nat) : Int) γ := by
    rw [hγ, norm_mul', hπ]
  obtain ⟨c, hc⟩ := nonneg_N k γ.1 γ.2
  have hc' : Nm ((k + 2 : Nat) : Int) γ = (c : Int) := hc
  cases hq with
  | inl hgq =>
    rw [hgq, hc'] at hNg
    have hn : q = p * c := Int.ofNat.inj hNg
    -- p ∣ q ⇒ p = q ⇒ c = 1
    cases hqP p ⟨c, hn⟩ with
    | inl hp1 => rw [hp1] at h1; exact absurd h1 (by decide)
    | inr hpq =>
      have hc1 : c = 1 := by
        rw [hpq] at hn
        cases c with
        | zero => rw [Nat.mul_zero] at hn; rw [hn] at hq1; exact absurd hq1 (by decide)
        | succ c' =>
          cases c' with
          | zero => rfl
          | succ c'' =>
            have : q * 2 ≤ q * (c'' + 1 + 1) := Nat.mul_le_mul_left q (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le c'')))
            rw [← hn] at this
            have h3 : q * 2 = q + q := by lib_nat
            rw [h3] at this
            have h4 : q + 1 ≤ q + q := Nat.add_le_add_left (Nat.le_of_lt hq1) q
            exact absurd (Nat.le_trans h4 this) (Nat.not_succ_le_self q)
      rw [hc1] at hc'
      cases unit_of_norm1 k γ hc' with
      | inl e => exact Or.inl (by rw [hγ, e, mul_one])
      | inr e =>
        refine Or.inr ?_
        have en : ((-1, 0) : Int × Int) = neg (1, 0) := by
          show ((-1, 0) : Int × Int) = (-1, -0); exact pair_eq rfl (by lib_int)
        rw [hγ, e, en, mul_neg, mul_one]
  | inr hgq =>
    obtain ⟨eg, hin⟩ := hgq
    -- π ∣ (q, 0): q ∣ N π ⇒ q ∣ π coordinates ⇒ q² ∣ p — impossible unless p = q, then q ∣ π.1, π.2 gives q² ∣ q
    exfalso
    rw [eg] at hNg
    have hqq : N ((k + 2 : Nat) : Int) (q : Int) 0 = (q : Int) * (q : Int) := by unfold N; lib_int
    have hpd : IDv (p : Int) ((q : Int) * (q : Int)) := ⟨Nm _ γ, by rw [← hqq]; exact hNg⟩
    have hpq : IDv (p : Int) (q : Int) := (euclid_int hP hpd).elim id id
    have hpq' : p = q := by
      have := idv_natAbs hpq
      cases hqP p this with
      | inl e => rw [e] at h1; exact absurd h1 (by decide)
      | inr e => exact e
    obtain ⟨x, y⟩ := π
    have hxy : N ((k + 2 : Nat) : Int) x y = (q : Int) := by rw [← hpq']; exact hπ
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := hin x y ⟨1, by rw [hxy]; lib_int⟩
    have e1 : (q : Int) * ((q : Int) * N ((k + 2 : Nat) : Int) a b) = N ((k + 2 : Nat) : Int) x y := by
      rw [ha, hb]; unfold N; lib_int
    have e := e1.trans hxy
    have en := congrArg Int.natAbs e
    rw [natAbs_mul, natAbs_mul] at en
    exact no_sq_dvd hq1 _ en

/-- **π dividing a product of atoms is ± one of them.** -/
theorem pi_in_list (k : Nat) {p : Nat} (hP : ∀ d, d ∣ p → d = 1 ∨ d = p) (h1 : 1 < p) (π : Int × Int)
    (hπ : Nm ((k + 2 : Nat) : Int) π = (p : Int)) :
    ∀ L : List (Int × Int), (∀ g, g ∈ L → AtomS ((k + 2 : Nat) : Int) g) →
      Dv ((k + 2 : Nat) : Int) π (prodL ((k + 2 : Nat) : Int) L) → ∃ g, g ∈ L ∧ (g = π ∨ g = neg π)
  | [], _, ⟨γ, hγ⟩ => by
    exfalso
    have e := congrArg (Nm ((k + 2 : Nat) : Int)) hγ
    rw [norm_mul', hπ] at e
    have e1 : Nm ((k + 2 : Nat) : Int) (prodL ((k + 2 : Nat) : Int) []) = 1 := by
      show N _ 1 0 = 1; unfold N; lib_int
    rw [e1] at e
    exact not_idv_one h1 ⟨_, e⟩
  | a :: L, hL, h => by
    cases euclid_pi hP h1 _ π hπ a (prodL _ L) h with
    | inl ha => exact ⟨a, List.Mem.head L, atom_of_dvd k hP h1 π hπ a (hL a (List.Mem.head L)) ha⟩
    | inr hr =>
      obtain ⟨g, hg, he⟩ := pi_in_list k hP h1 π hπ L (fun g hg => hL g (List.Mem.tail a hg)) hr
      exact ⟨g, List.Mem.tail a hg, he⟩

end LibEuclidO

#print axioms LibEuclidO.mul_cross
#print axioms LibEuclidO.norm_cross
#print axioms LibEuclidO.dvd_iff_cross
#print axioms LibEuclidO.euclid_pi
#print axioms LibEuclidO.euclid_inert
#print axioms LibEuclidO.cancel_mul
#print axioms LibEuclidO.unit_of_norm1
#print axioms LibEuclidO.atom_of_dvd
#print axioms LibEuclidO.pi_in_list

#print axioms LibEuclidO.dv_scal
