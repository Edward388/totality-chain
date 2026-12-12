/-
  lang/QdEuler — Euler's dichotomy for an integer d prime to an odd prime p = 2h + 1 (P1g3):
  p | d^h − 1 or p | d^h + 1. From Fermat a^(p−1) = 1 + p q for p ∤ a (FrobChain.fermat, QRChain.rem_cancel_mul):
  with a^h = u + 1, u (u + 2) = p q, so p | u or p | u + 2 (QRChain.euclid).
    fermat_nat        p ∤ a ⇒ a^(p−1) = 1 + p q
    pow_succ_ex       (a + 1)^h = u + 1
    euler_nat         a^h = u + 1 with p | u or p | u + 2
    ipw, ipw_nat      powers of integers by recursion; ofNat (a^h) = ofNat a ^ h
    ipw_cong          x ≡ y (mod p) ⇒ x^h ≡ y^h
    euler_int         p ∤ d ⇒ p | d^h − 1 ∨ p | d^h + 1
  Lean 4 core plus QRChain, lang/SplitI, lang/IrrEx; proofs by hand, no axioms.
-/
import QRChain
import lang.SplitI
import lang.IrrEx

namespace QdEuler

open FTAChain FrobChain QRChain NumField

/-- **Fermat**: p ∤ a ⇒ a^(p−1) = 1 + p q. -/
theorem fermat_nat (j : Nat) (hp : PrimeN (j + 1 + 1)) (a : Nat) (hn : ¬ Dv (j + 1 + 1) a) :
    Exists fun q : Nat => a ^ (j + 1) = 1 + (j + 1 + 1) * q := by
  have hP : Pr (j + 1 + 1) := ⟨⟨j, rfl⟩, SplitI.hpr_of _ hp⟩
  have f := fermat (j + 1 + 1) hP a
  have f' : rem (j + 1 + 1) (a * a ^ (j + 1)) = rem (j + 1 + 1) (a * 1) := by
    rw [nmul_comm a (a ^ (j + 1)), nmul_one a]
    exact f
  have h1 : rem (j + 1 + 1) (a ^ (j + 1)) = 1 :=
    (rem_cancel_mul (j + 1) a _ 1 hP hn f').trans (rem_one (j + 1) (Nat.succ_pos j))
  match rem_spec (j + 1) (a ^ (j + 1)) with
  | ⟨q, r, _, hq, _, hr⟩ =>
    have hr1 : r = 1 := hr.symm.trans h1
    exact ⟨q, by rw [hq, hr1]; lib_nat⟩

theorem pow_succ_ex (a : Nat) : ∀ h : Nat, Exists fun u : Nat => (a + 1) ^ h = u + 1
  | 0 => ⟨0, rfl⟩
  | h + 1 => match pow_succ_ex a h with
    | ⟨u, hu⟩ => ⟨u * (a + 1) + a, by
        show (a + 1) ^ h * (a + 1) = _
        rw [hu]
        lib_nat⟩

/-- **Euler, in ℕ**: a^h = u + 1 with p | u or p | u + 2 (p = 2h + 1 ∤ a). -/
theorem euler_nat (j h : Nat) (hp : PrimeN (j + 1 + 1)) (hodd : j + 1 + 1 = h + h + 1) (a : Nat)
    (hn : ¬ Dv (j + 1 + 1) a) :
    Exists fun u : Nat => a ^ h = u + 1 ∧ (Dv (j + 1 + 1) u ∨ Dv (j + 1 + 1) (u + 2)) :=
  match a, hn with
  | 0, hn => (hn ⟨0, (nzero_mul _).symm⟩).elim
  | a' + 1, hn =>
    match pow_succ_ex a' h, fermat_nat j hp (a' + 1) hn with
    | ⟨u, hu⟩, ⟨q, hq⟩ =>
      have hj : j + 1 = h + h := Nat.succ.inj hodd
      have e : (a' + 1) ^ (h + h) = (a' + 1) ^ h * (a' + 1) ^ h := pow2 (a' + 1) h h
      have e2 : u * (u + 2) = q * (j + 1 + 1) := by
        have e3 : (u + 1) * (u + 1) = 1 + (j + 1 + 1) * q := by
          rw [← hu, ← e, ← hj]
          exact hq
        have e4 : u * (u + 2) + 1 = q * (j + 1 + 1) + 1 :=
          (by lib_nat : u * (u + 2) + 1 = (u + 1) * (u + 1)).trans (e3.trans (by lib_nat))
        exact Nat.succ.inj e4
      have hP : Pr (j + 1 + 1) := ⟨⟨j, rfl⟩, SplitI.hpr_of _ hp⟩
      ⟨u, hu, euclid (j + 1 + 1) u (u + 2) hP ⟨q, e2⟩⟩
where
  pow2 (b : Nat) (x : Nat) : ∀ y : Nat, b ^ (x + y) = b ^ x * b ^ y
    | 0 => (by lib_nat : b ^ x = b ^ x * 1)
    | y + 1 => by
      show b ^ (x + y) * b = b ^ x * (b ^ y * b)
      rw [pow2 b x y]
      lib_nat

/-- x^n for integers, by recursion. -/
def ipw (x : Int) : Nat → Int
  | 0 => 1
  | n + 1 => ipw x n * x

theorem ipw_nat (a : Nat) : ∀ n : Nat, Int.ofNat (a ^ n) = ipw (Int.ofNat a) n
  | 0 => rfl
  | n + 1 => by
    show Int.ofNat (a ^ n) * Int.ofNat a = ipw (Int.ofNat a) n * Int.ofNat a
    rw [ipw_nat a n]

/-- x ≡ y (mod M) ⇒ x^n ≡ y^n. -/
theorem ipw_cong (M x y t : Int) (h : x - y = M * t) :
    ∀ n : Nat, Exists fun s : Int => ipw x n - ipw y n = M * s
  | 0 => ⟨0, by show (1 : Int) - 1 = M * 0; lib_int⟩
  | n + 1 => match ipw_cong M x y t h n with
    | ⟨s, hs⟩ => ⟨ipw x n * t + y * s, by
        show ipw x n * x - ipw y n * y = _
        rw [(by lib_int : ipw x n * x - ipw y n * y = ipw x n * (x - y) + y * (ipw x n - ipw y n)), h, hs]
        lib_int⟩

/-- **Euler's dichotomy**: p ∤ d ⇒ p | d^h − 1 or p | d^h + 1 (p = 2h + 1 = m + 2). -/
theorem euler_int (m h : Nat) (hp : PrimeN (m + 1 + 1)) (hodd : m + 1 + 1 = h + h + 1) (d : Int)
    (hn : ∀ t : Int, d = Int.ofNat (m + 1 + 1) * t → False) :
    (Exists fun t : Int => ipw d h - 1 = Int.ofNat (m + 1 + 1) * t) ∨
      (Exists fun t : Int => ipw d h + 1 = Int.ofNat (m + 1 + 1) * t) :=
  match IrrEx.redI_spec m d with
  | ⟨t0, ht0⟩ =>
    have hna : ¬ Dv (m + 1 + 1) (IrrEx.redI m d) := fun ⟨k, hk⟩ => hn (t0 + Int.ofNat k) (by
      rw [(by lib_int : d = (d - Int.ofNat (IrrEx.redI m d)) + Int.ofNat (IrrEx.redI m d)), ht0, hk]
      show Int.ofNat (m + 1 + 1) * t0 + Int.ofNat k * Int.ofNat (m + 1 + 1) = _
      lib_int)
    match euler_nat m h hp hodd (IrrEx.redI m d) hna, ipw_cong (Int.ofNat (m + 1 + 1)) d _ t0 ht0 h with
    | ⟨u, hu, hdv⟩, ⟨s, hs⟩ =>
      have ea : ipw (Int.ofNat (IrrEx.redI m d)) h = Int.ofNat u + 1 := by
        (rw [← ipw_nat, hu]) <;> rfl
      match hdv with
      | Or.inl ⟨k, hk⟩ => Or.inl ⟨s + Int.ofNat k, by
          rw [(by lib_int : ipw d h - 1 = (ipw d h - ipw (Int.ofNat (IrrEx.redI m d)) h)
              + (ipw (Int.ofNat (IrrEx.redI m d)) h - 1)), hs, ea, hk]
          show Int.ofNat (m + 1 + 1) * s + (Int.ofNat k * Int.ofNat (m + 1 + 1) + 1 - 1) = _
          lib_int⟩
      | Or.inr ⟨k, hk⟩ => Or.inr ⟨s + Int.ofNat k, by
          rw [(by lib_int : ipw d h + 1 = (ipw d h - ipw (Int.ofNat (IrrEx.redI m d)) h)
              + (ipw (Int.ofNat (IrrEx.redI m d)) h + 1)), hs, ea]
          show Int.ofNat (m + 1 + 1) * s + Int.ofNat (u + 2) = _
          rw [hk]
          show Int.ofNat (m + 1 + 1) * s + Int.ofNat k * Int.ofNat (m + 1 + 1) = _
          lib_int⟩

end QdEuler

#print axioms QdEuler.fermat_nat
#print axioms QdEuler.pow_succ_ex
#print axioms QdEuler.euler_nat
#print axioms QdEuler.euler_nat.pow2
#print axioms QdEuler.ipw
#print axioms QdEuler.ipw_nat
#print axioms QdEuler.ipw_cong
#print axioms QdEuler.euler_int
