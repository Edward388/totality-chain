/-
  lib/Lind17QR.lean — T46 shared library (G2148): the curve 2w² = u⁴ − 17v⁴, second step: an odd prime p ∣ w
  is a square mod 17.
    cg_md          (N : Int) ≡ (M : Int) (mod p) for naturals N, M  ⇒  md p N = md p M
    not_dvd_v      p ∣ w, gcd(u, v) = 1 ⇒ p ∤ v
    sq17_mod_p     p ∣ w ⇒ 17 ≡ y² (mod p) for some y   (y = residue of u²·i², i = v⁻¹ mod p)
    p_res17        p = 2g + 1 prime, p ≠ 17, p ∣ w ⇒ p ≡ x² (mod 17)   (QRSym.sym_of_even: 17 ≡ 1 (mod 4))
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.Lind17
import lib.QRSym
import lib.FTABridge

namespace LibLind17QR
open LibGcd LibMod LibNatMod LibNormPiA LibLocalTern LibLegTern LibLegAniso LibLind17

/-- small multiples of p vanish -/
theorem small_zero {p rN rM : Nat} (hN : rN < p) (hM : rM < p) {c : Int}
    (h : (rN : Int) - (rM : Int) = (p : Int) * c) : rN = rM := by
  cases c with
  | ofNat n =>
    cases n with
    | zero =>
      have : (rN : Int) = (rM : Int) := by
        have e : (rN : Int) = ((rN : Int) - (rM : Int)) + (rM : Int) := by lib_int
        rw [e, h]; show (p : Int) * 0 + (rM : Int) = (rM : Int); lib_int
      exact Int.ofNat.inj this
    | succ n =>
      have e : (rN : Int) = (rM : Int) + (p : Int) * ((n + 1 : Nat) : Int) := by
        have e2 : (rN : Int) = ((rN : Int) - (rM : Int)) + (rM : Int) := by lib_int
        rw [e2, h]; show (p : Int) * ((n + 1 : Nat) : Int) + (rM : Int) = _; lib_int
      have e3 : rN = rM + p * (n + 1) := Int.ofNat.inj e
      have : p ≤ rN := by rw [e3]; exact Nat.le_trans (Nat.le_mul_of_pos_right p (Nat.succ_pos n)) (LibMod.le_add_l _ rM)
      exact absurd (Nat.lt_of_lt_of_le hN this) (Nat.lt_irrefl rN)
  | negSucc n =>
    have e : (rM : Int) = (rN : Int) + (p : Int) * ((n + 1 : Nat) : Int) := by
      have e2 : (rM : Int) = (rN : Int) - ((rN : Int) - (rM : Int)) := by lib_int
      rw [e2, h]; show (rN : Int) - (p : Int) * Int.negSucc n = _
      rw [← LibIntBox.negSucc_eq]; show (rN : Int) - (p : Int) * -((n : Int) + 1) = (rN : Int) + (p : Int) * ((n : Int) + 1); lib_int
    have e3 : rM = rN + p * (n + 1) := Int.ofNat.inj e
    have : p ≤ rM := by rw [e3]; exact Nat.le_trans (Nat.le_mul_of_pos_right p (Nat.succ_pos n)) (LibMod.le_add_l _ rN)
    exact absurd (Nat.lt_of_lt_of_le hM this) (Nat.lt_irrefl rM)

/-- **Congruent naturals have the same remainder.** -/
theorem cg_md {p N M : Nat} (hp : 0 < p) (h : Cg p (N : Int) (M : Int)) : md p N = md p M := by
  obtain ⟨c, hc⟩ := h
  have sN := spec p N
  have sM := spec p M
  apply small_zero (md_lt hp N) (md_lt hp M) (c := c - ((dv p N : Nat) : Int) + ((dv p M : Nat) : Int))
  have eN : (N : Int) = (p : Int) * ((dv p N : Nat) : Int) + ((md p N : Nat) : Int) := by
    have := congrArg (fun x : Nat => (x : Int)) sN; exact this
  have eM : (M : Int) = (p : Int) * ((dv p M : Nat) : Int) + ((md p M : Nat) : Int) := by
    have := congrArg (fun x : Nat => (x : Int)) sM; exact this
  have e : ((md p N : Nat) : Int) - ((md p M : Nat) : Int)
      = ((N : Int) - (M : Int)) - (p : Int) * (((dv p N : Nat) : Int) - ((dv p M : Nat) : Int)) := by
    rw [eN, eM]; lib_int
  rw [e, hc]; lib_int

/-- p ∣ w and gcd(u, v) = 1 ⇒ p ∤ v -/
theorem not_dvd_v {p : Nat} (hP : ∀ d, d ∣ p → d = 1 ∨ d = p) (hp2 : 2 ≤ p) {u v w s r : Int}
    (huv : s * u + r * v = 1) (e : 2 * (w * w) = u * u * (u * u) - 17 * (v * v * (v * v)))
    (hw : IDv (p : Int) w) : ¬ IDv (p : Int) v := fun ⟨v1, hv⟩ => by
  obtain ⟨w1, hw1⟩ := hw
  have hu4 : IDv (p : Int) (u * u * (u * u)) := ⟨2 * (p : Int) * (w1 * w1) + 17 * ((p : Int) * (p : Int) * (p : Int)) * (v1 * v1 * (v1 * v1)), by
    have e2 : u * u * (u * u) = 2 * (w * w) + 17 * (v * v * (v * v)) := by rw [e]; lib_int
    rw [e2, hw1, hv]; lib_int⟩
  exact prim_contra hp2 (S := u) (R := v) (u := s) (v := r) huv (dvd_pow4P hP hu4) ⟨v1, hv⟩

/-- **17 is a square mod p.** -/
theorem sq17_mod_p {p : Nat} (hP : ∀ d, d ∣ p → d = 1 ∨ d = p) (hp2 : 2 ≤ p) {u v w s r : Int}
    (huv : s * u + r * v = 1) (e : 2 * (w * w) = u * u * (u * u) - 17 * (v * v * (v * v)))
    (hw : IDv (p : Int) w) : ∃ y : Nat, md p (y * y) = md p 17 := by
  have hp : 0 < p := Nat.lt_of_lt_of_le (by decide) hp2
  have hnv := not_dvd_v hP hp2 huv e hw
  obtain ⟨k, ρ, hρ, hv⟩ := int_rem hp v
  cases ρ with
  | zero => exact absurd ⟨k, by rw [hv]; show (p : Int) * k + 0 = _; lib_int⟩ hnv
  | succ ρ =>
    obtain ⟨i, j, hij⟩ := inv_of_rem hP (Nat.succ_pos ρ) hρ
    -- i v − 1 = p (i k − j)
    have h1 : i * v - 1 = (p : Int) * (i * k - j) := by
      generalize ((ρ + 1 : Nat) : Int) = R at hv hij
      rw [hv, ← hij]; lib_int
    obtain ⟨w1, hw1⟩ := hw
    have hT : IDv (p : Int) ((u * u * (i * i)) * (u * u * (i * i)) - 17) := by
      refine ⟨i * i * (i * i) * 2 * (p : Int) * (w1 * w1) + 17 * (i * k - j) * (i * v + 1) * (i * v * (i * v) + 1), ?_⟩
      have e4 : (u * u * (i * i)) * (u * u * (i * i)) - 17
          = i * i * (i * i) * (u * u * (u * u) - 17 * (v * v * (v * v))) + 17 * (i * v - 1) * (i * v + 1) * (i * v * (i * v) + 1) := by lib_int
      rw [e4, ← e, h1, hw1]; lib_int
    obtain ⟨kT, y, _, eT⟩ := int_rem hp (u * u * (i * i))
    refine ⟨y, cg_md hp ?_⟩
    show Cg p ((y : Int) * (y : Int)) 17
    have g1 : Cg p ((y : Int) * (y : Int)) ((u * u * (i * i)) * (u * u * (i * i))) := by
      obtain ⟨c, hc⟩ := cg_mul (cg_of_rem eT) (cg_of_rem eT)
      exact ⟨-c, by
        have e5 : (y : Int) * (y : Int) - (u * u * (i * i)) * (u * u * (i * i))
            = -((u * u * (i * i)) * (u * u * (i * i)) - (y : Int) * (y : Int)) := by lib_int
        rw [e5, hc]; lib_int⟩
    obtain ⟨c1, hc1⟩ := g1
    obtain ⟨c2, hc2⟩ := hT
    exact ⟨c1 + c2, by
      have e6 : (y : Int) * (y : Int) - 17 = ((y : Int) * (y : Int) - (u * u * (i * i)) * (u * u * (i * i)))
          + ((u * u * (i * i)) * (u * u * (i * i)) - 17) := by lib_int
      rw [e6, hc1, hc2]; lib_int⟩

theorem pr17 : FTAChain.Pr (4 + 4 + (4 + 4) + 1) := LibFTAB.pr_of_isPrimeB (by decide)

/-- **An odd prime p ≠ 17 dividing w is a square mod 17.** -/
theorem p_res17 {g : Nat} (hP : ∀ d, d ∣ g + g + 1 → d = 1 ∨ d = g + g + 1) (hg : 1 ≤ g) (hne : 8 ≠ g)
    {u v w s r : Int} (huv : s * u + r * v = 1) (e : 2 * (w * w) = u * u * (u * u) - 17 * (v * v * (v * v)))
    (hw : IDv ((g + g + 1 : Nat) : Int) w) : ∃ x : Nat, md 17 (x * x) = md 17 (g + g + 1) := by
  have hp2 : 2 ≤ g + g + 1 := Nat.succ_le_succ (Nat.le_trans hg (LibMod.le_add_l g g))
  obtain ⟨y, hy⟩ := sq17_mod_p hP hp2 huv e hw
  have hPr : FTAChain.Pr (g + g + 1) := by
    obtain ⟨j, hj⟩ := LibNatSub.le_ex hg
    refine ⟨⟨g + j, by rw [hj]; lib_nat⟩, fun d ⟨q, hq⟩ => hP d ⟨q, by rw [hq]; lib_nat⟩⟩
  have hq : ∃ y, FTAChain.rem (g + g + 1) (y * y) = FTAChain.rem (g + g + 1) (4 + 4 + (4 + 4) + 1) := by
    refine ⟨y, ?_⟩
    rw [show g + g + 1 = (g + g) + 1 from rfl, LibFTAB.rem_eq_md, LibFTAB.rem_eq_md]
    exact hy
  obtain ⟨x, hx⟩ := (LibQRSym.sym_of_even 4 g pr17 hPr hne).2 hq
  refine ⟨x, ?_⟩
  have e1 := hx
  rw [show 4 + 4 + (4 + 4) + 1 = 16 + 1 from rfl, LibFTAB.rem_eq_md, LibFTAB.rem_eq_md] at e1
  exact e1

end LibLind17QR

#print axioms LibLind17QR.small_zero
#print axioms LibLind17QR.cg_md
#print axioms LibLind17QR.not_dvd_v
#print axioms LibLind17QR.sq17_mod_p
#print axioms LibLind17QR.p_res17

#print axioms LibLind17QR.pr17
