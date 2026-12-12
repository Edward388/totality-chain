/-
  lib/ASigmaHecke.lean — T46 shared library (for agent1/agent2 (Hecke algebra on Eisenstein series; σ_k)):
    ck           c(d) = d^k
    ck_mult      c is completely multiplicative, c(1) = 1
    geo_rec      geo(P, b+2) + P·geo(P, b) = (1 + P)·geo(P, b+1)
    sigk_eig     every prime q, every n:  σ_k(q n) + q^k [q | n] σ_k(n/q) = σ_k(q) σ_k(n)       (T_q eigenvector)
    sigk_hecke   0 < m, 0 < n:  σ_k(m) σ_k(n) = Σ_{d ∣ gcd(m,n)} d^k σ_k((m/d)(n/d))
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.AFusionSigmaK
import lib.HeckeRel

namespace LibASigmaHecke
open DetChain LibInt LibAFusionCount LibAFusionSigma LibAFusionSigmaK LibHeckeOp LibMod

def ck (k : Nat) (d : Nat) : Int := ((d ^ k : Nat) : Int)

theorem mul_pow_nat (x y : Nat) : ∀ k, (x * y) ^ k = x ^ k * y ^ k
  | 0 => rfl
  | k + 1 => by
    show (x * y) ^ k * (x * y) = x ^ k * x * (y ^ k * y)
    rw [mul_pow_nat x y k]; generalize x ^ k = A; generalize y ^ k = B; lib_nat

theorem ck_one (k : Nat) : ck k 1 = 1 := by
  unfold ck; rw [Nat.one_pow]; rfl

theorem ck_mult (k x y : Nat) : ck k (x * y) = ck k x * ck k y := by
  unfold ck; rw [mul_pow_nat]; rfl

theorem geo_rec (P : Int) (b : Nat) : geo P (b + 2) + P * geo P b = (1 + P * 1) * geo P (b + 1) := by
  show 1 + P * (1 + P * geo P b) + P * geo P b = (1 + P * 1) * (1 + P * geo P b)
  generalize geo P b = G; generalize P = Q; lib_int

theorem sig_zero (k : Nat) : LibDivFun.sig intR k 0 = 0 := rfl

theorem sig_mul_cop (k : Nat) {a b : Nat} (ha : 0 < a) (hb : 0 < b) (hc : ∀ d, d ∣ a → d ∣ b → d = 1) :
    LibDivFun.sig intR k (a * b) = LibDivFun.sig intR k a * LibDivFun.sig intR k b :=
  LibDivFun.sig_mult intR k a b ha hb hc

/-- **σ_k is an eigenvector of every T_q.** -/
theorem sigk_eig (k : Nat) (q : Nat) (hq : LibPrimePow.Prime q) (n : Nat) :
    hk intR q (ck k q) (LibDivFun.sig intR k) n = LibDivFun.sig intR k q * LibDivFun.sig intR k n := by
  have hq0 : 0 < q := Nat.lt_trans Nat.zero_lt_one hq.1
  have hq1 : LibDivFun.sig intR k q = 1 + ((q ^ k : Nat) : Int) * 1 := by
    have h := sigk_geo hq k 1; rw [LibASym2Prime.pow_one'] at h; rw [h]; rfl
  cases n with
  | zero =>
    have h := hk_mul intR hq0 (ck k q) (LibDivFun.sig intR k) 0
    rw [Nat.mul_zero, Nat.mul_zero] at h
    rw [h, sig_zero]
    show (0 : Int) + ck k q * 0 = LibDivFun.sig intR k q * 0
    generalize ck k q = A; generalize LibDivFun.sig intR k q = B; lib_int
  | succ n =>
    obtain ⟨a, m, hnm, hd⟩ := LibPrimePow.split_q hq (n + 1) (n + 1) (Nat.le_refl _) (Nat.succ_pos n)
    have hm : 0 < m := by
      cases m with
      | zero => rw [Nat.mul_zero] at hnm; exact Nat.noConfusion hnm
      | succ m => exact Nat.succ_pos m
    have hcop : ∀ j, ∀ d, d ∣ q ^ j → d ∣ m → d = 1 := fun j => LibPrimePow.cop_pow hq hd j
    have hpos : ∀ j, 0 < q ^ j := fun j => LibMobiusPow.pw_pos hq0 j
    have hs : ∀ j, LibDivFun.sig intR k (q ^ j * m) = geo ((q ^ k : Nat) : Int) j * LibDivFun.sig intR k m := fun j => by
      rw [sig_mul_cop k (hpos j) hm (hcop j), sigk_geo hq]
    rw [hnm]
    cases a with
    | zero =>
      have hmd : ¬ q ∣ q ^ 0 * m := by rw [Nat.pow_zero, Nat.one_mul]; exact hd
      obtain ⟨r, hr⟩ : ∃ r, md q (q ^ 0 * m) = r + 1 := by
        cases h : md q (q ^ 0 * m) with
        | zero => exact absurd (dvd_of_md_zero h) hmd
        | succ r => exact ⟨r, rfl⟩
      rw [hk_nd intR hr, show q * (q ^ 0 * m) = q ^ 1 * m by
        show q * (1 * m) = 1 * q * m; generalize m = M; generalize q = Q; lib_nat, hs 1, hs 0, hq1]
      show (geo ((q ^ k : Nat) : Int) 1 * LibDivFun.sig intR k m) + 0 =
        (1 + ((q ^ k : Nat) : Int) * 1) * (1 * LibDivFun.sig intR k m)
      show ((1 + ((q ^ k : Nat) : Int) * 1) * LibDivFun.sig intR k m) + 0 =
        (1 + ((q ^ k : Nat) : Int) * 1) * (1 * LibDivFun.sig intR k m)
      generalize ((q ^ k : Nat) : Int) = P; generalize LibDivFun.sig intR k m = S; lib_int
    | succ b =>
      rw [show q ^ (b + 1) * m = q * (q ^ b * m) by
        show q ^ b * q * m = q * (q ^ b * m); generalize q ^ b = A; generalize m = M; generalize q = Q; lib_nat,
        hk_mul intR hq0,
        show q * (q * (q ^ b * m)) = q ^ (b + 2) * m by
          show q * (q * (q ^ b * m)) = q ^ b * q * q * m; generalize q ^ b = A; generalize m = M; generalize q = Q; lib_nat,
        show q * (q ^ b * m) = q ^ (b + 1) * m by
          show q * (q ^ b * m) = q ^ b * q * m; generalize q ^ b = A; generalize m = M; generalize q = Q; lib_nat,
        hs (b + 2), hs b, hs (b + 1), hq1]
      have hg := geo_rec ((q ^ k : Nat) : Int) b
      show geo ((q ^ k : Nat) : Int) (b + 2) * LibDivFun.sig intR k m + ((q ^ k : Nat) : Int) * (geo ((q ^ k : Nat) : Int) b * LibDivFun.sig intR k m) = _
      generalize LibDivFun.sig intR k m = S at *
      generalize geo ((q ^ k : Nat) : Int) (b + 2) = G2 at hg ⊢
      generalize geo ((q ^ k : Nat) : Int) (b + 1) = G1 at hg ⊢
      generalize geo ((q ^ k : Nat) : Int) b = G0 at hg ⊢
      generalize ((q ^ k : Nat) : Int) = P at hg ⊢
      rw [show G2 * S + P * (G0 * S) = (G2 + P * G0) * S by lib_int, hg]; lib_int

/-- **Hecke relation for σ_k at all m, n.** -/
theorem sigk_hecke (k : Nat) {m n : Nat} (hm : 0 < m) (hn : 0 < n) :
    LibDivFun.sig intR k m * LibDivFun.sig intR k n =
      LibSum.sum (LibSum.toSemi intR) (fun d => ck k d * LibDivFun.sig intR k (LibDivSum.cof m d * LibDivSum.cof n d))
        (LibDivs.divs (LibFastGcd.fgcd m n)) :=
  LibHeckeRel.hecke_rel intR (ck k) (LibDivFun.sig intR k) (fun q hq n => sigk_eig k q hq n)
    (by have h := sigk_geo LibMultUnique.prime2 k 0; rw [Nat.pow_zero] at h; rw [h]; rfl)
    (ck_one k) (ck_mult k) hm hn

end LibASigmaHecke

#print axioms LibASigmaHecke.mul_pow_nat
#print axioms LibASigmaHecke.ck_one
#print axioms LibASigmaHecke.ck_mult
#print axioms LibASigmaHecke.geo_rec
#print axioms LibASigmaHecke.sig_zero
#print axioms LibASigmaHecke.sig_mul_cop
#print axioms LibASigmaHecke.sigk_eig
#print axioms LibASigmaHecke.sigk_hecke
