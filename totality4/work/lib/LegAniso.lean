/-
  lib/LegAniso.lean — T46 shared library (G2138, for agent2 G289f-4h-8 at large primes): anisotropy of a binary form
  a x² + b y² modulo a prime p, from a certificate of size p (residue table) or of size log p (Euler's criterion
  with fast modular exponentiation), instead of a p² table.
    root_or_dvd   p prime, p ∤ a, ab ≡ c, p ∣ a x² + b y²  ⇒  (p ∣ x ∧ p ∣ y) ∨ ∃ t < p, p ∣ t² + c
                  (if p ∤ y: i = y⁻¹ mod p by Bezout, T = a x i, and T² + ab = a i²(a x² + b y²) + ab(1 − y i)(1 + y i))
    tabL, aniso_tab   table "t² + c ≢ 0 (mod p) for all t < p"  ⇒  p ∣ x ∧ p ∣ y
    aniso_pm          p = 2m + 3 prime, c + c' ≡ 0, 0 < c' < p, pm c' (m + 1) p ≠ 1 (computed)  ⇒  p ∣ x ∧ p ∣ y
                      (LibLegC.nqr_of_pm: −ab is not a square mod p)
    ex7, ex_big       x² + y² at p = 7 by the table, at p = 1000003 by Euler's criterion (with PrimeTest)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.LocalTern
import lib.LegCompute
import lib.PrimeTest

namespace LibLegAniso
open LibGcd LibMod LibNatMod LibNormPiA LibLocalTern

/-- a residue 0 < ρ < p is invertible mod a prime p -/
theorem inv_of_rem {p ρ : Nat} (hP : ∀ d, d ∣ p → d = 1 ∨ d = p) (h0 : 0 < ρ) (hρ : ρ < p) :
    ∃ i j : Int, i * (ρ : Int) + j * (p : Int) = 1 := by
  obtain ⟨g, hg1, hg2, _, i, j, hij⟩ := bezout ρ p
  cases hP g hg2 with
  | inl h1 =>
    refine ⟨i, j, ?_⟩
    have : Int.ofNat g = 1 := by rw [h1]; rfl
    rw [← this]; exact hij
  | inr hp =>
    obtain ⟨c, hc⟩ := hg1
    rw [hp] at hc
    cases c with
    | zero => rw [hc] at h0; exact absurd h0 (Nat.lt_irrefl 0)
    | succ c =>
      have : p ≤ ρ := by rw [hc]; exact Nat.le_mul_of_pos_right p (Nat.succ_pos c)
      exact absurd (Nat.lt_of_lt_of_le hρ this) (Nat.lt_irrefl ρ)

/-- **Either both divisible, or −ab has a square root mod p.** -/
theorem root_or_dvd {p c : Nat} (hP : ∀ d, d ∣ p → d = 1 ∨ d = p) (hp : 0 < p) {a b x y : Int}
    (hc : Cg p (a * b) c) (ha : ¬ IDv (p : Int) a) (e : IDv (p : Int) (a * (x * x) + b * (y * y))) :
    (IDv (p : Int) x ∧ IDv (p : Int) y) ∨ ∃ t, t < p ∧ (t * t + c) % p = 0 := by
  obtain ⟨k, ρ, hρ, hy⟩ := int_rem hp y
  cases ρ with
  | zero =>
    have hyp : IDv (p : Int) y := ⟨k, by rw [hy]; show (p : Int) * k + 0 = _; lib_int⟩
    obtain ⟨c0, hc0⟩ := e
    obtain ⟨d0, hd0⟩ := hyp
    have hax : IDv (p : Int) (a * (x * x)) := ⟨c0 - b * d0 * y, by
      have e2 : a * (x * x) = (a * (x * x) + b * (y * y)) - b * y * y := by lib_int
      rw [e2, hc0, hd0]; lib_int⟩
    cases euclid_int hP hax with
    | inl h => exact absurd h ha
    | inr h =>
      cases euclid_int hP h with
      | inl h' => exact Or.inl ⟨h', ⟨k, by rw [hy]; show (p : Int) * k + 0 = _; lib_int⟩⟩
      | inr h' => exact Or.inl ⟨h', ⟨k, by rw [hy]; show (p : Int) * k + 0 = _; lib_int⟩⟩
  | succ r =>
    obtain ⟨i, j, hij⟩ := inv_of_rem hP (Nat.succ_pos r) hρ
    obtain ⟨c0, hc0⟩ := e
    -- 1 − y i = p (j − k i)
    have h1 : 1 - y * i = (p : Int) * (j - k * i) := by
      generalize ((r + 1 : Nat) : Int) = R at hy hij
      rw [hy, ← hij]; lib_int
    have hT : IDv (p : Int) ((a * x * i) * (a * x * i) + a * b) := by
      refine ⟨a * i * i * c0 + a * b * (j - k * i) * (1 + y * i), ?_⟩
      have e4 : (a * x * i) * (a * x * i) + a * b
          = a * i * i * (a * (x * x) + b * (y * y)) + a * b * (1 - y * i) * (1 + y * i) := by lib_int
      rw [e4, hc0, h1]; lib_int
    obtain ⟨kT, t, ht, eT⟩ := int_rem hp (a * x * i)
    have hred : Cg p ((a * x * i) * (a * x * i) + a * b) (((t * t + c : Nat) : Int)) := by
      show Cg p _ ((t : Int) * (t : Int) + (c : Int))
      exact cg_add (cg_mul (cg_of_rem eT) (cg_of_rem eT)) hc
    exact Or.inr ⟨t, ht, mod_zero hp (idv_sub_cg' hred hT)⟩
where
  idv_sub_cg' {m : Nat} {F : Int} {N : Nat} (hc : Cg m F N) (hF : IDv (m : Int) F) : IDv (m : Int) (N : Int) := by
    obtain ⟨c1, hc1⟩ := hc; obtain ⟨c0, hc0⟩ := hF
    refine ⟨c0 - c1, ?_⟩
    generalize ((N : Nat) : Int) = M at hc1
    have e2 : M = F - (F - M) := by lib_int
    rw [e2, hc1, hc0]; lib_int

def rowL (p c t : Nat) : Bool := !(Nat.beq ((t * t + c) % p) 0)

def tabL (p c : Nat) : Bool := allT (rowL p c) p

/-- **Anisotropy from a table of size p.** -/
theorem aniso_tab {p c : Nat} (hP : ∀ d, d ∣ p → d = 1 ∨ d = p) (hp : 0 < p) (ht : tabL p c = true) {a b x y : Int}
    (hc : Cg p (a * b) c) (ha : ¬ IDv (p : Int) a) (e : IDv (p : Int) (a * (x * x) + b * (y * y))) :
    IDv (p : Int) x ∧ IDv (p : Int) y := by
  cases root_or_dvd hP hp hc ha e with
  | inl h => exact h
  | inr h =>
    obtain ⟨t, htp, h0⟩ := h
    have hr := allT_spec _ p ht t htp
    unfold rowL at hr
    rw [LibLocalTern.beq_of_eq h0] at hr
    exact Bool.noConfusion hr

/-- **Anisotropy from Euler's criterion (computed power, size log p).** -/
theorem aniso_pm (m : Nat) (hp : LibZp.Prime1 (LibEulerCrit.k m)) {c c' : Nat}
    (hcc : (c + c') % (LibEulerCrit.k m + 1) = 0) (hc0 : 0 < c') (hc1 : c' < LibEulerCrit.k m + 1)
    (hpm : LibFPM.pm c' (m + 1) (LibEulerCrit.k m + 1) ≠ 1) {a b x y : Int}
    (hc : Cg (LibEulerCrit.k m + 1) (a * b) c) (ha : ¬ IDv ((LibEulerCrit.k m + 1 : Nat) : Int) a)
    (e : IDv ((LibEulerCrit.k m + 1 : Nat) : Int) (a * (x * x) + b * (y * y))) :
    IDv ((LibEulerCrit.k m + 1 : Nat) : Int) x ∧ IDv ((LibEulerCrit.k m + 1 : Nat) : Int) y := by
  have hpos : 0 < LibEulerCrit.k m + 1 := Nat.succ_pos _
  cases root_or_dvd hp hpos hc ha e with
  | inl h => exact h
  | inr h =>
    obtain ⟨t, _, h0⟩ := h
    exfalso
    have hne : mk (LibEulerCrit.k m) c' ≠ (znR (LibEulerCrit.k m)).zero := by
      intro hz
      have hv := congrArg Subtype.val hz
      have e1 : (mk (LibEulerCrit.k m) c').val = c' := md_of_lt hpos hc1
      rw [e1] at hv
      rw [show ((znR (LibEulerCrit.k m)).zero).val = 0 from md_of_lt hpos hpos] at hv
      rw [hv] at hc0; exact Nat.lt_irrefl 0 hc0
    apply LibLegC.nqr_of_pm m hp c' hne hpm
    refine ⟨mk (LibEulerCrit.k m) t, LibMod.ext _ ?_⟩
    -- md p (t t) = md p c'
    rw [mod_eq_md hpos] at h0 hcc
    obtain ⟨u, hu⟩ := dvd_of_md_zero h0
    obtain ⟨w, hw⟩ := dvd_of_md_zero hcc
    have key : t * t + (LibEulerCrit.k m + 1) * w = c' + (LibEulerCrit.k m + 1) * u := by
      rw [← hw, ← hu]; lib_nat
    have k2 := congrArg (md (LibEulerCrit.k m + 1)) key
    rw [md_add_mul hpos, md_add_mul hpos] at k2
    show md (LibEulerCrit.k m + 1) ((mk (LibEulerCrit.k m) t).val * (mk (LibEulerCrit.k m) t).val) = md (LibEulerCrit.k m + 1) c'
    show md (LibEulerCrit.k m + 1) (md (LibEulerCrit.k m + 1) t * md (LibEulerCrit.k m + 1) t) = _
    rw [← md_mul hpos]; exact k2

/-- x² + y² ≡ 0 (mod 7) ⇒ 7 ∣ x, y (table of size 7) -/
theorem ex7 {x y : Int} (e : IDv (7 : Int) (1 * (x * x) + 1 * (y * y))) : IDv (7 : Int) x ∧ IDv (7 : Int) y :=
  aniso_tab (p := 7) (c := 1) (LibPrimeTest.isPrimeB_sound (by decide)) (by decide) (by decide)
    (cg_refl 7 1) (fun ⟨q, hq⟩ => by
      have := congrArg Int.natAbs hq
      rw [natAbs_mul] at this
      have h1 : 7 ∣ 1 := ⟨q.natAbs, this⟩
      exact absurd (dvd_one' h1) (by decide)) e

/-- x² + y² ≡ 0 (mod 1000003) ⇒ 1000003 ∣ x, y (Euler's criterion: (−1)^500001 ≡ −1; m = 500000) -/
theorem ex_big {x y : Int} (e : IDv ((LibEulerCrit.k 500000 + 1 : Nat) : Int) (1 * (x * x) + 1 * (y * y))) :
    IDv ((LibEulerCrit.k 500000 + 1 : Nat) : Int) x ∧ IDv ((LibEulerCrit.k 500000 + 1 : Nat) : Int) y :=
  aniso_pm 500000 (LibPrimeTest.prime1_of (k := 1000002) (by decide +kernel)) (c := 1) (c' := 1000002)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (cg_refl _ 1) (fun ⟨q, hq⟩ => by
      have := congrArg Int.natAbs hq
      rw [natAbs_mul] at this
      have h1 : LibEulerCrit.k 500000 + 1 ∣ 1 := ⟨q.natAbs, this⟩
      exact absurd (dvd_one' h1) (by decide)) e

end LibLegAniso

#print axioms LibLegAniso.inv_of_rem
#print axioms LibLegAniso.root_or_dvd
#print axioms LibLegAniso.aniso_tab
#print axioms LibLegAniso.aniso_pm
#print axioms LibLegAniso.ex7
#print axioms LibLegAniso.ex_big
