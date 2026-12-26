/-
  lib/acc/AccLucasCoef.lean — T46 shared library, P vs NP cell 5' (round 721). **A gate that hits the pairs also hits
  degree 3..6.** For h : Z_6 -> F_2 (coded as a 6-bit number m), let a(d) = xor over i with (i and d) = i of h (i mod 6)
  (the F_2 coefficient of a size-d monomial of x -> h (|x and S| mod 6), by Lucas). For every h with a(2) = 1 there is
  d in {3, 4, 5, 6} with a(d) = 1 (pair_forces_high), checked over all 64 functions.
  Lean 4 core only, proofs by hand, no axioms.
-/
namespace LibAccLucasCoef
set_option autoImplicit false

/-- Bit r of m. -/
def hb (m r : Nat) : Bool := Nat.beq ((m / 2 ^ r) % 2) 1

/-- i is a binary sub-mask of d (checked on 3 bits, enough for d <= 7). -/
def sub3 (i d : Nat) : Bool :=
  (Nat.ble ((i / 1) % 2) ((d / 1) % 2)) && (Nat.ble ((i / 2) % 2) ((d / 2) % 2)) && (Nat.ble ((i / 4) % 2) ((d / 4) % 2))

/-- a(d) = xor over i <= d sub-mask of d of h (i mod 6). -/
def acoef (m d : Nat) : Bool := aux m d (d + 1)
where
  aux (m d : Nat) : Nat → Bool
    | 0 => false
    | i + 1 => xor (sub3 i d && hb m (i % 6)) (aux m d i)

def good (m : Nat) : Bool :=
  !(acoef m 2) || acoef m 3 || acoef m 4 || acoef m 5 || acoef m 6

def allGood : Nat → Bool
  | 0 => true
  | k + 1 => good k && allGood k

theorem allGood_64 : allGood 64 = true := rfl

theorem and_l {a b : Bool} (h : (a && b) = true) : a = true := by
  cases a with
  | true => rfl
  | false => exact Bool.noConfusion h

theorem and_r {a b : Bool} (h : (a && b) = true) : b = true := by
  cases a with
  | true => exact h
  | false => exact Bool.noConfusion h

theorem allGood_spec : ∀ k, allGood k = true → ∀ m, m < k → good m = true
  | 0, _, m, hm => absurd hm (Nat.not_lt_zero m)
  | k + 1, h, m, hm => by
    cases Nat.lt_or_ge m k with
    | inl hl => exact allGood_spec k (and_r h) m hl
    | inr hg =>
      have e : m = k := Nat.le_antisymm (Nat.le_of_lt_succ hm) hg
      rw [e]; exact and_l h

/-- **A pair coefficient forces a coefficient in degree 3..6.** -/
theorem pair_forces_high (m : Nat) (hm : m < 64) (h2 : acoef m 2 = true) :
    (acoef m 3 || acoef m 4 || acoef m 5 || acoef m 6) = true := by
  have hg := allGood_spec 64 allGood_64 m hm
  revert hg
  show (!(acoef m 2) || acoef m 3 || acoef m 4 || acoef m 5 || acoef m 6) = true → _
  rw [h2]
  generalize acoef m 3 = a; generalize acoef m 4 = b; generalize acoef m 5 = c; generalize acoef m 6 = d
  intro hg
  cases a <;> cases b <;> cases c <;> cases d <;> first | rfl | exact hg

end LibAccLucasCoef

#print axioms LibAccLucasCoef.hb
#print axioms LibAccLucasCoef.sub3
#print axioms LibAccLucasCoef.acoef
#print axioms LibAccLucasCoef.good
#print axioms LibAccLucasCoef.allGood
#print axioms LibAccLucasCoef.allGood_64
#print axioms LibAccLucasCoef.and_l
#print axioms LibAccLucasCoef.and_r
#print axioms LibAccLucasCoef.allGood_spec
#print axioms LibAccLucasCoef.pair_forces_high
