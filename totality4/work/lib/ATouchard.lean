/-
  lib/ATouchard.lean — T46 shared library (Touchard's theorem):
    n = 3^b · prod p_i^(a_i) with distinct odd primes p_i ≠ 3, σ(n) = 2n  ⇒  n ≡ 1 (mod 12) or n ≡ 9 (mod 36)
    (b = 0: n ≡ 1 mod 4 (AOddMod4) and n ≡ 1 mod 3 (AOddMod3);
     b > 0: 3 ≡ 3 mod 4 is not Euler's special prime, so b is even and 9 ∣ n, and n = 9 X with n ≡ 1 mod 4 forces X ≡ 1 mod 4)
    nine_one4      9 X = 4 S + 1  ⇒  X = 4 t + 1
    touchard       the statement above
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.AOddMod4
import lib.AOddMod3

namespace LibATouchard
open DetChain LibInt LibMod LibAOddPerfectList LibAOddEuler LibAOddMod4 LibAOddMod3 LibAPowCycle

theorem nine_one4 {X S : Nat} (h : 9 * X = 4 * S + 1) : ∃ t, X = 4 * t + 1 := by
  have s := spec 4 X
  have hl := md_lt (n := 4) (by decide) X
  have h1 : md 4 (9 * X) = 1 := (md_unique (by decide) h).1
  have h2 : md 4 (9 * X) = md 4 X :=
    (md_unique hl (show 9 * X = 4 * (9 * dv 4 X + 2 * md 4 X) + md 4 X by
      conv => lhs; rw [s]
      generalize dv 4 X = D; generalize md 4 X = M; lib_nat)).1
  exact ⟨dv 4 X, s.trans (by rw [← h2, h1])⟩

theorem ne_list {L : List (Nat × Nat)} : no3 L → allL (fun y => y.1 ≠ 2) L := by
  induction L with
  | nil => intro _; trivial
  | cons y L ih => intro h; exact ⟨fun e => h.1 (by rw [e]), ih h.2⟩

theorem p3 : LibPrimePow.Prime 3 := LibPrimeB.prime_of_isPrimeB (by decide)

/-- **Touchard's theorem**: an odd perfect number is 1 mod 12 or 9 mod 36. -/
theorem touchard (b : Nat) (L : List (Nat × Nat)) (hp : primesP L) (hd : distinctP L) (ho : oddsP L) (h3 : no3 L)
    (h : LibDivFun.sig intR 1 (3 ^ b * nval L) = 2 * ((3 ^ b * nval L : Nat) : Int)) :
    (∃ k, 3 ^ b * nval L = 12 * k + 1) ∨ (∃ k, 3 ^ b * nval L = 36 * k + 9) := by
  have hp' : primesP ((2, b) :: L) := ⟨p3, hp⟩
  have hd' : distinctP ((2, b) :: L) := ⟨ne_list h3, hd⟩
  have ho' : oddsP ((2, b) :: L) := ⟨⟨1, rfl⟩, ho⟩
  have h' : LibDivFun.sig intR 1 (nval ((2, b) :: L)) = 2 * ((nval ((2, b) :: L) : Nat) : Int) := h
  obtain ⟨S, hS⟩ := perfect_one4 ((2, b) :: L) hp' hd' ho' h'
  have hS' : 3 ^ b * nval L = 4 * S + 1 := hS
  cases b with
  | zero =>
    have e : 3 ^ 0 * nval L = nval L := Nat.one_mul _
    rw [e] at h hS'
    obtain ⟨T, hT⟩ := perfect_one3 L hp hd ho h3 h
    -- n = 4S + 1 = 3T + 1  ⇒  n = 12k + 1
    have hT4 : ∃ t, T = 4 * t := by
      have s := spec 4 T
      have hl := md_lt (n := 4) (by decide) T
      have e1 : 3 * T = 4 * S := by
        have := hT.symm.trans hS'
        exact LibAOddPerfect357.add_cancel_r 1 _ _ this
      -- md 4 (3T) = 0 and md 4 (3T) = md 4 (3 * md 4 T)
      have h0 : md 4 (3 * T) = 0 := (md_unique (by decide) (show 3 * T = 4 * S + 0 from e1)).1
      have hm : md 4 (3 * T) = md 4 (3 * md 4 T) :=
        (md_unique (md_lt (by decide) _) (show 3 * T = 4 * (3 * dv 4 T + dv 4 (3 * md 4 T)) + md 4 (3 * md 4 T) by
          have s2 := spec 4 (3 * md 4 T)
          conv => lhs; rw [s]
          rw [show 3 * (4 * dv 4 T + md 4 T) = 4 * (3 * dv 4 T) + 3 * md 4 T by lib_nat]
          conv => lhs; rw [s2]
          generalize dv 4 T = D; generalize dv 4 (3 * md 4 T) = E; generalize md 4 (3 * md 4 (T)) = F; lib_nat)).1
      refine ⟨dv 4 T, s.trans ?_⟩
      have hz : md 4 T = 0 := by
        rw [hm] at h0
        cases hc : md 4 T with
        | zero => rfl
        | succ r =>
          rw [hc] at h0 hl
          cases r with
          | zero => exact absurd h0 (by decide)
          | succ r => cases r with
            | zero => exact absurd h0 (by decide)
            | succ r => cases r with
              | zero => exact absurd h0 (by decide)
              | succ r => exact absurd (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ
                  (Nat.lt_of_succ_lt_succ hl)))) (Nat.not_lt_zero r)
      rw [hz]; rfl
    obtain ⟨t, ht⟩ := hT4
    exact Or.inl ⟨t, by rw [e, hT, ht]; lib_nat⟩
  | succ b =>
    have he := euler_form ((2, b + 1) :: L) hp' hd' ho' h'
    cases he with
    | inl hs =>
      obtain ⟨R, hR⟩ := hs.1.1
      exact absurd (show 4 * 0 + 3 = 4 * R + 1 from hR) (LibAOddPerfect357.mod_ne 4 (r := 3) (s := 1) (by decide)
        (by decide) (by decide) 0 R)
    | inr hs =>
      obtain ⟨j, hj⟩ := hs.1
      have hj' : b + 1 = 2 * j := hj
      cases j with
      | zero => exact Nat.noConfusion (hj'.trans (rfl : 2 * 0 = 0))
      | succ j =>
        have e9 : 3 ^ (b + 1) * nval L = 9 * (3 ^ (2 * j) * nval L) := by
          rw [hj', show 2 * (j + 1) = 2 * j + 2 by lib_nat, pow_add_n]
          generalize 3 ^ (2 * j) = X; generalize nval L = Y; show X * (1 * 3 * 3) * Y = _; lib_nat
        rw [e9] at hS'
        obtain ⟨t, ht⟩ := nine_one4 hS'
        exact Or.inr ⟨t, by rw [e9, ht]; lib_nat⟩

end LibATouchard

#print axioms LibATouchard.nine_one4
#print axioms LibATouchard.ne_list
#print axioms LibATouchard.touchard

#print axioms LibATouchard.p3
