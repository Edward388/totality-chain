/-
  lib/PhiMul.lean — T46 shared library, cycle 207: multiplicativity of φ, φ(mn) = φ(m) φ(n)   (gcd(m, n) = 1).

    dvd_cancel_add   c ∣ x + y, c ∣ x ⇒ c ∣ y
    gcd_shift        gcd(a + m j, m) = gcd(a, m)
    gcd_md           gcd(x mod n, n) = gcd(x, n)
    ind_mul          [gcd(k, mn) = 1] = [gcd(k, m) = 1] · [gcd(k, n) = 1]
    phi_sR           n > 0 ⇒ φ(n) = Σ_{k<n} [gcd(k, n) = 1]
    phi_mul          m, n > 0, gcd(m, n) = 1 ⇒ φ(mn) = φ(m) φ(n)
    test: φ(36) = φ(4) φ(9)
  Lean 4 core only, no axioms.
-/
import lib.DoubleSum
import lib.GenCount
import lib.CRT

namespace LibPhiMul
open LibTern2 LibBlock LibMod LibFastGcd LibPhi LibGcd LibGcdMul LibBoolNat LibDSum

abbrev I (k N : Nat) : Nat := cond (Nat.beq (fgcd k N) 1) 1 0

theorem dvd_cancel_add {c x y : Nat} (h1 : c ∣ x + y) (h2 : c ∣ x) : c ∣ y := by
  have := idv_lin (idv_of_nat h1) (idv_of_nat h2) 1 (-1)
  rw [show (1 : Int) * Int.ofNat (x + y) + -1 * Int.ofNat x = Int.ofNat y by
    show (1 : Int) * (Int.ofNat x + Int.ofNat y) + -1 * Int.ofNat x = Int.ofNat y; lib_int] at this
  exact idv_nat this

theorem gcd_shift {m : Nat} (hm : 0 < m) (a j : Nat) : fgcd (a + m * j) m = fgcd a m :=
  gcd_eq_of hm (dvd_add' (fgcd_dvd_left a m) (dvd_mul_right' (fgcd_dvd_right a m) j)) (fgcd_dvd_right a m)
    (fun e h1 h2 => dvd_fgcd (dvd_cancel_add (x := m * j) (by rw [Nat.add_comm]; exact h1) (dvd_mul_right' h2 j)) h2)

theorem gcd_md {n : Nat} (hn : 0 < n) (x : Nat) : fgcd (md n x) n = fgcd x n := by
  have hs := spec n x
  rw [← gcd_shift hn (md n x) (dv n x), show md n x + n * dv n x = n * dv n x + md n x by lib_nat, ← hs]

theorem cop_left {k m n : Nat} (h : fgcd k (m * n) = 1) : fgcd k m = 1 := by
  have : fgcd k m ∣ fgcd k (m * n) := dvd_fgcd (fgcd_dvd_left k m) (dvd_mul_right' (fgcd_dvd_right k m) n)
  rw [h] at this; exact dvd_one' this

theorem cop_both {k m n : Nat} (h1 : fgcd k m = 1) (h2 : fgcd k n = 1) : fgcd k (m * n) = 1 := by
  have hk := fgcd_dvd_left k (m * n)
  have hmn := fgcd_dvd_right k (m * n)
  generalize fgcd k (m * n) = d at hk hmn ⊢
  have hc : ∀ c, c ∣ d → c ∣ m → c = 1 := fun c hcd hcm => by
    have := dvd_fgcd (dvd_trans' hcd hk) hcm; rw [h1] at this; exact dvd_one' this
  have hdn : d ∣ n := gauss hc (by rw [show n * m = m * n by lib_nat]; exact hmn)
  have := dvd_fgcd hk hdn; rw [h2] at this; exact dvd_one' this

theorem ind_mul (k m n : Nat) : I k (m * n) = I k m * I k n := by
  show cond (Nat.beq (fgcd k (m * n)) 1) 1 0 = cond (Nat.beq (fgcd k m) 1) 1 0 * cond (Nat.beq (fgcd k n) 1) 1 0
  cases h3 : Nat.beq (fgcd k (m * n)) 1
  · cases h1 : Nat.beq (fgcd k m) 1 <;> cases h2 : Nat.beq (fgcd k n) 1
    · rfl
    · rfl
    · rfl
    · exact absurd (cop_both (beq_eq h1) (beq_eq h2)) (beq_ne h3)
  · have e := beq_eq h3
    have e1 := cop_left e
    have e2 := cop_left (show fgcd k (n * m) = 1 by rw [show n * m = m * n by lib_nat]; exact e)
    rw [e1, e2]; rfl

theorem phi_sR {n : Nat} (hn : 0 < n) : phi n = sR n (fun k => I k n) := by
  cases n with
  | zero => exact absurd hn (Nat.lt_irrefl 0)
  | succ k =>
    cases k with
    | zero => decide
    | succ k => exact (LibGenCount.gen_count (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le k)))).symm

theorem sR_mulC (c : Nat) (f : Nat → Nat) : ∀ n, sR n (fun j => c * f j) = c * sR n f
  | 0 => by show 0 = c * 0; lib_nat
  | n + 1 => by
    show sR n (fun j => c * f j) + c * f n = c * (sR n f + f n)
    rw [sR_mulC c f n]; lib_nat

/-- Inner sum: Σ_{j<n} [gcd(a + m j, n) = 1] = φ(n). -/
theorem inner {m n : Nat} (hn : 2 ≤ n) (hc : fgcd m n = 1) (a : Nat) :
    sR n (fun j => I (a + m * j) n) = phi n := by
  have hn0 : 0 < n := Nat.lt_of_lt_of_le (by decide) hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, (LibNatSub.sub_add (show 1 ≤ n from hn0)).symm⟩
  have hcop : ∀ d, d ∣ m → d ∣ k + 1 → d = 1 := fun d h1 h2 => by
    have := dvd_fgcd h1 h2; rw [hc] at this; exact dvd_one' this
  obtain ⟨s, hs⟩ := LibCRT.inv_mod hn0 hcop
  have h1 : md (k + 1) 1 = 1 := md_of_lt hn0 hn
  rw [h1] at hs
  rw [phi_sR hn0]
  rw [← affine_sum k a m s hs (fun j => I j (k + 1))]
  apply sR_ext; intro j
  show cond (Nat.beq (fgcd (a + m * j) (k + 1)) 1) 1 0 = cond (Nat.beq (fgcd (md (k + 1) (a + m * j)) (k + 1)) 1) 1 0
  rw [gcd_md hn0]

/-- **φ(mn) = φ(m) φ(n).** -/
theorem phi_mul {m n : Nat} (hm : 0 < m) (hn : 0 < n) (hc : fgcd m n = 1) : phi (m * n) = phi m * phi n := by
  cases n with
  | zero => exact absurd hn (Nat.lt_irrefl 0)
  | succ k =>
  cases k with
  | zero => rw [show m * (0 + 1) = m by lib_nat, show phi (0 + 1) = 1 by decide]; lib_nat
  | succ k =>
  have hn2 : 2 ≤ k + 1 + 1 := Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le k))
  generalize hN : k + 1 + 1 = n at hn2 hc hn ⊢
  have hmn : 0 < m * n := Nat.mul_le_mul hm hn
  rw [phi_sR hmn, LibDSum.sR_mul m _ n, sR_swap m (fun j a => I (m * j + a) (m * n)) n, phi_sR hm]
  rw [show sR m (fun k => I k m) * phi n = phi n * sR m (fun k => I k m) by lib_nat, ← sR_mulC]
  apply sR_ext; intro a
  show sR n (fun j => I (m * j + a) (m * n)) = phi n * I a m
  rw [sR_ext _ (fun j => I a m * I (a + m * j) n) (fun j => by
    rw [ind_mul, show m * j + a = a + m * j by lib_nat]
    show cond (Nat.beq (fgcd (a + m * j) m) 1) 1 0 * _ = _
    rw [gcd_shift hm]) n]
  rw [sR_mulC, inner hn2 hc a]; lib_nat

example : phi 36 = phi 4 * phi 9 := by decide

end LibPhiMul

#print axioms LibPhiMul.ind_mul
#print axioms LibPhiMul.phi_mul

#print axioms LibPhiMul.dvd_cancel_add
#print axioms LibPhiMul.gcd_shift
#print axioms LibPhiMul.gcd_md
#print axioms LibPhiMul.cop_left
#print axioms LibPhiMul.cop_both
#print axioms LibPhiMul.phi_sR
#print axioms LibPhiMul.sR_mulC
#print axioms LibPhiMul.inner
