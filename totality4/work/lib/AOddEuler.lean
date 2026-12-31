/-
  lib/AOddEuler.lean — T46 shared library (Euler's form of an odd perfect number, list version):
    L = [(P_1, a_1), ...] with p_i = P_i + 1 distinct odd primes, n = prod p_i^(a_i)   (AOddPerfectList).
    odd_left, odd_right, even_odd_split     parity of products (x y = 2N + 1, x y = 2N with N odd)
    sig_pow_odd_exp     p odd prime, a = 2j + 1, σ(p^a) = 2M with M odd  ⇒  p = 4R + 1 and a = 4t + 1
    all_even_of_odd     σ(n) odd  ⇒  every exponent a_i is even
    euler_form          σ(n) = 2n  ⇒  exactly one entry has odd exponent, and for that entry p ≡ a ≡ 1 (mod 4)
                        (eulerP: the list is (even exponents) ++ [special] ++ (even exponents))
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.AOddPerfectList
import lib.AOddPerfect357
import lib.ASigmaMod4
import lib.ASigmaParity
import lib.ASigmaOddSq
import lib.HeckeSigmaRel

namespace LibAOddEuler
open DetChain LibInt LibAOddPerfectList LibAOddPerfect357

def OddN (x : Nat) : Prop := ∃ c, x = 2 * c + 1

def evenE (y : Nat × Nat) : Prop := ∃ j, y.2 = 2 * j

def special (y : Nat × Nat) : Prop := (∃ R, y.1 + 1 = 4 * R + 1) ∧ ∃ t, y.2 = 4 * t + 1

/-- The Euler shape: even exponents, one special entry, even exponents. -/
def eulerP : List (Nat × Nat) → Prop
  | [] => False
  | x :: L => (special x ∧ allL evenE L) ∨ (evenE x ∧ eulerP L)

theorem two_ne_odd (a b : Nat) : 2 * a ≠ 2 * b + 1 := fun h =>
  mod_ne 2 (r := 0) (s := 1) (by decide) (by decide) (by decide) a b h

theorem odd_left {x y N : Nat} (h : x * y = 2 * N + 1) : OddN x := by
  cases LibASigmaOddSq.parity x with
  | inr hx => exact hx
  | inl hx =>
    obtain ⟨c, hc⟩ := hx
    exact absurd (show 2 * (c * y) = 2 * N + 1 by rw [← h, hc]; lib_nat) (two_ne_odd _ _)

theorem odd_right {x y N : Nat} (h : x * y = 2 * N + 1) : OddN y :=
  odd_left (show y * x = 2 * N + 1 by rw [Nat.mul_comm]; exact h)

theorem cancel2 {a b : Nat} (h : 2 * a = 2 * b) : a = b :=
  Nat.eq_of_mul_eq_mul_left (by decide) h

/-- x odd, x y = 2N, N odd  ⇒  y = 2M with M odd. -/
theorem even_odd_split {x y N : Nat} (hx : OddN x) (hN : OddN N) (h : x * y = 2 * N) : ∃ M, y = 2 * M ∧ OddN M := by
  cases LibASigmaOddSq.parity y with
  | inr hy =>
    obtain ⟨s, hs⟩ := odd_mul' hx hy
    exact absurd (h.symm.trans hs) (two_ne_odd _ _)
  | inl hy =>
    obtain ⟨M, hM⟩ := hy
    refine ⟨M, hM, ?_⟩
    obtain ⟨c, hc⟩ := hN
    have e : 2 * (x * M) = 2 * N := by rw [← h, hM]; lib_nat
    have e2 : x * M = 2 * c + 1 := (cancel2 e).trans hc
    exact odd_right e2

theorem sig_nat (n : Nat) : ∃ S : Nat, LibDivFun.sig intR 1 n = (S : Int) := LibASigmaSub.sig_nn 1 n

/-- σ(p^a) for an odd prime p and even a is odd; for odd a it is even. -/
theorem sig_par {p : Nat} (hp : LibPrimePow.Prime p) (hodd : ¬ 2 ∣ p) (a S : Nat)
    (hS : LibDivFun.sig intR 1 (p ^ a) = (S : Int)) : (∃ j, a = 2 * j) ∧ OddN S ∨ (∃ j, a = 2 * j + 1) ∧ ∃ c, S = 2 * c := by
  obtain ⟨Z, ⟨z, hz⟩, e⟩ := LibASigmaParity.sig_odd_pp hp hodd 1 a
  rw [hS, hz] at e
  have e' : S = (a + 1) + 2 * z := Int.ofNat.inj e
  cases LibASigmaOddSq.parity a with
  | inl ha =>
    obtain ⟨j, hj⟩ := ha
    exact Or.inl ⟨⟨j, hj⟩, ⟨j + z, by rw [e', hj]; lib_nat⟩⟩
  | inr ha =>
    obtain ⟨j, hj⟩ := ha
    exact Or.inr ⟨⟨j, hj⟩, ⟨j + 1 + z, by rw [e', hj]; lib_nat⟩⟩

/-- **The special factor.** -/
theorem sig_pow_odd_exp {P : Nat} (hp : LibPrimePow.Prime (P + 1)) (hP : ∃ c, P = 2 * c) (j S M : Nat)
    (hS : LibDivFun.sig intR 1 ((P + 1) ^ (2 * j + 1)) = (S : Int)) (hSM : S = 2 * M) (hM : OddN M) :
    (∃ R, P + 1 = 4 * R + 1) ∧ ∃ t, 2 * j + 1 = 4 * t + 1 := by
  obtain ⟨c, hc⟩ := hP
  obtain ⟨m, hm⟩ := hM
  cases LibASigmaOddSq.parity c with
  | inr hc' =>
    obtain ⟨R, hR⟩ := hc'
    obtain ⟨Z, ⟨z, hz⟩, e⟩ := LibASigmaMod4.sig_m43_odd (R := R) hp (by rw [hc, hR]; lib_nat) j
    rw [hS, hz] at e
    have e' : S = 4 * z := Int.ofNat.inj e
    rw [hSM, hm] at e'
    have e2 : 2 * (2 * m + 1) = 2 * (2 * z) := by rw [e']; lib_nat
    exact absurd (cancel2 e2).symm (two_ne_odd z m)
  | inl hc' =>
    obtain ⟨R, hR⟩ := hc'
    have hp4 : P + 1 = 4 * R + 1 := by rw [hc, hR]; lib_nat
    refine ⟨⟨R, hp4⟩, ?_⟩
    obtain ⟨Z, ⟨z, hz⟩, e⟩ := LibASigmaMod4.sig_m41 (R := R) hp hp4 (2 * j + 1)
    rw [hS, hz] at e
    have e' : S = (2 * j + 1 + 1) + 4 * z := Int.ofNat.inj e
    cases LibASigmaOddSq.parity j with
    | inl hj =>
      obtain ⟨t, ht⟩ := hj
      exact ⟨t, by rw [ht]; lib_nat⟩
    | inr hj =>
      obtain ⟨t, ht⟩ := hj
      rw [hSM, hm, ht] at e'
      exact absurd (cancel2 (show 2 * (2 * m + 1) = 2 * (2 * (t + 1 + z)) by rw [e']; lib_nat)).symm
        (two_ne_odd _ _)

/-! ### Lists of odd prime powers -/

def oddsP (L : List (Nat × Nat)) : Prop := allL (fun y => ∃ c, y.1 = 2 * c) L

theorem not2 {P : Nat} (h : ∃ c, P = 2 * c) : ¬ 2 ∣ P + 1 :=
  not_dvd_of_mod 2 (r := 1) (by decide) (by decide) (by decide) (by obtain ⟨c, hc⟩ := h; exact ⟨c, congrArg (· + 1) hc⟩)

theorem nval_odd : ∀ L : List (Nat × Nat), oddsP L → OddN (nval L)
  | [], _ => ⟨0, rfl⟩
  | x :: L, h => by
    obtain ⟨c, hc⟩ := h.1
    have hx : ∃ S, (x.1 + 1) ^ x.2 = 2 * S + 1 := by rw [hc]; exact odd_pow' c x.2
    exact odd_mul' hx (nval_odd L h.2)

theorem sig_cons (x : Nat × Nat) (L : List (Nat × Nat)) (hp : primesP (x :: L)) (hd : distinctP (x :: L)) :
    LibDivFun.sig intR 1 (nval (x :: L)) = LibDivFun.sig intR 1 ((x.1 + 1) ^ x.2) * LibDivFun.sig intR 1 (nval L) :=
  LibASigmaHecke.sig_mul_cop 1 (LibMobiusPow.pw_pos (Nat.succ_pos x.1) x.2) (nval_pos L)
    (cop_list hp.1 x.2 L hp.2 hd.1)

theorem sig_split (x : Nat × Nat) (L : List (Nat × Nat)) (hp : primesP (x :: L)) (hd : distinctP (x :: L)) (S : Nat)
    (hS : LibDivFun.sig intR 1 (nval (x :: L)) = (S : Int)) :
    ∃ Sx SL : Nat, LibDivFun.sig intR 1 ((x.1 + 1) ^ x.2) = (Sx : Int) ∧ LibDivFun.sig intR 1 (nval L) = (SL : Int) ∧
      S = Sx * SL := by
  obtain ⟨Sx, hx⟩ := sig_nat ((x.1 + 1) ^ x.2)
  obtain ⟨SL, hL⟩ := sig_nat (nval L)
  refine ⟨Sx, SL, hx, hL, ?_⟩
  rw [sig_cons x L hp hd, hx, hL] at hS
  exact (Int.ofNat.inj hS).symm

/-- **σ(n) odd ⇒ every exponent is even.** -/
theorem all_even_of_odd : ∀ L : List (Nat × Nat), primesP L → distinctP L → oddsP L → ∀ S : Nat,
    LibDivFun.sig intR 1 (nval L) = (S : Int) → OddN S → allL evenE L
  | [], _, _, _, _, _, _ => trivial
  | x :: L, hp, hd, ho, S, hS, hSo => by
    obtain ⟨Sx, SL, hx, hL, e⟩ := sig_split x L hp hd S hS
    obtain ⟨s, hs⟩ := hSo
    rw [e] at hs
    refine ⟨?_, all_even_of_odd L hp.2 hd.2 ho.2 SL hL (odd_right hs)⟩
    cases sig_par hp.1 (not2 ho.1) x.2 Sx hx with
    | inl h => exact h.1
    | inr h =>
      obtain ⟨c, hc⟩ := h.2
      obtain ⟨u, hu⟩ := odd_left hs
      exact absurd (hc.symm.trans hu) (two_ne_odd _ _)

theorem euler_aux : ∀ L : List (Nat × Nat), primesP L → distinctP L → oddsP L → ∀ S N : Nat,
    LibDivFun.sig intR 1 (nval L) = (S : Int) → S = 2 * N → OddN N → eulerP L
  | [], _, _, _, S, N, hS, hSN, _ => by
    have h1 : LibDivFun.sig intR 1 (nval []) = 1 := LibHeckeSigmaRel.sig_one intR
    rw [hS] at h1
    have h1' : S = 1 := Int.ofNat.inj h1
    exact absurd (hSN.symm.trans h1') (two_ne_odd N 0)
  | x :: L, hp, hd, ho, S, N, hS, hSN, hN => by
    obtain ⟨Sx, SL, hx, hL, e⟩ := sig_split x L hp hd S hS
    cases sig_par hp.1 (not2 ho.1) x.2 Sx hx with
    | inl h =>
      obtain ⟨M, hM, hMo⟩ := even_odd_split h.2 hN (e.symm.trans hSN)
      exact Or.inr ⟨h.1, euler_aux L hp.2 hd.2 ho.2 SL M hL hM hMo⟩
    | inr h =>
      obtain ⟨j, hj⟩ := h.1
      obtain ⟨c, hc⟩ := h.2
      obtain ⟨n, hn⟩ := hN
      have e2 : 2 * (c * SL) = 2 * N := by rw [← hSN, e, hc]; lib_nat
      have e3 : c * SL = 2 * n + 1 := (cancel2 e2).trans hn
      have hx' : LibDivFun.sig intR 1 ((x.1 + 1) ^ (2 * j + 1)) = (Sx : Int) := by rw [← hj]; exact hx
      obtain ⟨hR, t, ht⟩ := sig_pow_odd_exp hp.1 ho.1 j Sx c hx' hc (odd_left e3)
      exact Or.inl ⟨⟨hR, t, hj.trans ht⟩, all_even_of_odd L hp.2 hd.2 ho.2 SL hL (odd_right e3)⟩

/-- **Euler's form of an odd perfect number**: n = p^a m² with p ≡ a ≡ 1 (mod 4) —
    exactly one prime has odd exponent, and that prime and exponent are 1 mod 4. -/
theorem euler_form (L : List (Nat × Nat)) (hp : primesP L) (hd : distinctP L) (ho : oddsP L)
    (h : LibDivFun.sig intR 1 (nval L) = 2 * ((nval L : Nat) : Int)) : eulerP L := by
  obtain ⟨S, hS⟩ := sig_nat (nval L)
  have hS2 : S = 2 * nval L := by rw [hS] at h; exact Int.ofNat.inj h
  exact euler_aux L hp hd ho S (nval L) hS hS2 (nval_odd L ho)

end LibAOddEuler

#print axioms LibAOddEuler.even_odd_split
#print axioms LibAOddEuler.sig_pow_odd_exp
#print axioms LibAOddEuler.all_even_of_odd
#print axioms LibAOddEuler.euler_form

#print axioms LibAOddEuler.two_ne_odd
#print axioms LibAOddEuler.odd_left
#print axioms LibAOddEuler.odd_right
#print axioms LibAOddEuler.cancel2
#print axioms LibAOddEuler.sig_nat
#print axioms LibAOddEuler.sig_par
#print axioms LibAOddEuler.not2
#print axioms LibAOddEuler.nval_odd
#print axioms LibAOddEuler.sig_cons
#print axioms LibAOddEuler.sig_split
#print axioms LibAOddEuler.euler_aux
