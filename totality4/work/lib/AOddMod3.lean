/-
  lib/AOddMod3.lean — T46 shared library (an odd perfect number prime to 3 is 1 mod 3; half of Touchard's theorem):
    geo_m32          P = 3R + 2:  geo(P, 2j) = 1 + 3Z,  geo(P, 2j + 1) = 3Z
    sig_m32_odd      p = 3R + 2 prime:  3 ∣ σ(p^(2j+1))
    tri, unit3       residues mod 3; a prime p ≠ 3 is 1 or 2 mod 3
    res_mul, res_pow_even, one3_pow       products and powers of residues
    two3_sig         Euler shape, primes ≠ 3, n ≡ 2 (mod 3)  ⇒  3 ∣ σ(n)
    perfect_one3     σ(n) = 2n, n odd, 3 ∤ n  ⇒  n ≡ 1 (mod 3)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.AOddEuler
import lib.APowCycle

namespace LibAOddMod3
open DetChain LibInt LibARSPos LibADconvGe LibAFusionCount LibAFusionSigmaK LibAOddPerfectList LibAOddEuler
  LibAOddPerfect357 LibAPowCycle

theorem geo_m32 (R : Int) (hR : NN R) : ∀ j,
    (∃ Z, NN Z ∧ geo (3 * R + 2) (2 * j) = 1 + 3 * Z) ∧ (∃ Z, NN Z ∧ geo (3 * R + 2) (2 * j + 1) = 3 * Z)
  | 0 => ⟨⟨0, ⟨0, rfl⟩, rfl⟩, ⟨R + 1, nn_add hR ⟨1, rfl⟩, by
      show 1 + (3 * R + 2) * 1 = 3 * (R + 1); generalize R = X; lib_int⟩⟩
  | j + 1 => by
    obtain ⟨_, ⟨Z, hZ, h⟩⟩ := geo_m32 R hR j
    have hE : ∃ Z, NN Z ∧ geo (3 * R + 2) (2 * (j + 1)) = 1 + 3 * Z :=
      ⟨(3 * R + 2) * Z, LibASym2PosAll.nn_mul (nn_add (LibASym2PosAll.nn_mul ⟨3, rfl⟩ hR) ⟨2, rfl⟩) hZ, by
        show 1 + (3 * R + 2) * geo (3 * R + 2) (2 * j + 1) = _
        rw [h]; generalize R = X; generalize Z = Y; lib_int⟩
    obtain ⟨W, hW, hw⟩ := hE
    refine ⟨⟨W, hW, hw⟩, ⟨R + 1 + (3 * R + 2) * W,
      nn_add (nn_add hR ⟨1, rfl⟩) (LibASym2PosAll.nn_mul (nn_add (LibASym2PosAll.nn_mul ⟨3, rfl⟩ hR) ⟨2, rfl⟩) hW), ?_⟩⟩
    show 1 + (3 * R + 2) * geo (3 * R + 2) (2 * (j + 1)) = _
    rw [hw]; generalize R = X; generalize W = Y; lib_int

theorem sig_m32_odd {p R : Nat} (hp : LibPrimePow.Prime p) (hR : p = 3 * R + 2) (j : Nat) :
    ∃ Z, NN Z ∧ LibDivFun.sig intR 1 (p ^ (2 * j + 1)) = 3 * Z := by
  rw [sigk_geo hp, LibASym2Prime.pow_one', hR]
  exact (geo_m32 (R : Int) ⟨R, rfl⟩ j).2

/-! ### Residues mod 3 -/

def Zer3 (x : Nat) : Prop := ∃ k, x = 3 * k
def One3 (x : Nat) : Prop := ∃ k, x = 3 * k + 1
def Two3 (x : Nat) : Prop := ∃ k, x = 3 * k + 2
def Unit3 (x : Nat) : Prop := One3 x ∨ Two3 x

theorem tri (x : Nat) : Zer3 x ∨ One3 x ∨ Two3 x := by
  have s := LibMod.spec 3 x
  have hl := LibMod.md_lt (n := 3) (by decide) x
  cases h : LibMod.md 3 x with
  | zero => exact Or.inl ⟨LibMod.dv 3 x, s.trans (by rw [h]; rfl)⟩
  | succ r => cases r with
    | zero => exact Or.inr (Or.inl ⟨LibMod.dv 3 x, s.trans (by rw [h])⟩)
    | succ r => cases r with
      | zero => exact Or.inr (Or.inr ⟨LibMod.dv 3 x, s.trans (by rw [h])⟩)
      | succ r =>
        rw [h] at hl
        exact absurd (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hl))) (Nat.not_lt_zero r)

theorem ne01 (a b : Nat) : 3 * a ≠ 3 * b + 1 := mod_ne 3 (r := 0) (s := 1) (by decide) (by decide) (by decide) a b
theorem ne02 (a b : Nat) : 3 * a ≠ 3 * b + 2 := mod_ne 3 (r := 0) (s := 2) (by decide) (by decide) (by decide) a b
theorem ne12 (a b : Nat) : 3 * a + 1 ≠ 3 * b + 2 := mod_ne 3 (r := 1) (s := 2) (by decide) (by decide) (by decide) a b

theorem unit_of_prime {p : Nat} (hp : LibPrimePow.Prime p) (h3 : p ≠ 3) : Unit3 p := by
  cases tri p with
  | inr h => exact h
  | inl h =>
    obtain ⟨k, hk⟩ := h
    cases hp.2 3 ⟨k, hk⟩ with
    | inl e => exact absurd e (by decide)
    | inr e => exact absurd e.symm h3

theorem one_one {x y : Nat} (hx : One3 x) (hy : One3 y) : One3 (x * y) := by
  obtain ⟨a, ha⟩ := hx; obtain ⟨b, hb⟩ := hy
  exact ⟨3 * a * b + a + b, by rw [ha, hb]; lib_nat⟩

theorem one_two {x y : Nat} (hx : One3 x) (hy : Two3 y) : Two3 (x * y) := by
  obtain ⟨a, ha⟩ := hx; obtain ⟨b, hb⟩ := hy
  exact ⟨3 * a * b + 2 * a + b, by rw [ha, hb]; lib_nat⟩

theorem two_two {x y : Nat} (hx : Two3 x) (hy : Two3 y) : One3 (x * y) := by
  obtain ⟨a, ha⟩ := hx; obtain ⟨b, hb⟩ := hy
  exact ⟨3 * a * b + 2 * a + 2 * b + 1, by rw [ha, hb]; lib_nat⟩

theorem two_one {x y : Nat} (hx : Two3 x) (hy : One3 y) : Two3 (x * y) := by
  rw [Nat.mul_comm]; exact one_two hy hx

theorem unit_mul {x y : Nat} (hx : Unit3 x) (hy : Unit3 y) : Unit3 (x * y) := by
  cases hx with
  | inl hx => cases hy with
    | inl hy => exact Or.inl (one_one hx hy)
    | inr hy => exact Or.inr (one_two hx hy)
  | inr hx => cases hy with
    | inl hy => exact Or.inr (two_one hx hy)
    | inr hy => exact Or.inl (two_two hx hy)

theorem one3_pow {x : Nat} (hx : One3 x) : ∀ k, One3 (x ^ k)
  | 0 => ⟨0, rfl⟩
  | k + 1 => one_one (one3_pow hx k) hx

theorem unit_pow {x : Nat} (hx : Unit3 x) : ∀ k, Unit3 (x ^ k)
  | 0 => Or.inl ⟨0, rfl⟩
  | k + 1 => unit_mul (unit_pow hx k) hx

theorem unit_sq {x : Nat} (hx : Unit3 x) : One3 (x * x) := by
  cases hx with
  | inl h => exact one_one h h
  | inr h => exact two_two h h

theorem res_pow_even {x : Nat} (hx : Unit3 x) (j : Nat) : One3 (x ^ (2 * j)) := by
  rw [pow_mul_n]
  exact one3_pow (show One3 (x ^ 2) from by show One3 (1 * x * x); rw [Nat.one_mul]; exact unit_sq hx) j

def no3 (L : List (Nat × Nat)) : Prop := allL (fun y => y.1 + 1 ≠ 3) L

theorem nval_even_one3 : ∀ L : List (Nat × Nat), primesP L → no3 L → allL evenE L → One3 (nval L)
  | [], _, _, _ => ⟨0, rfl⟩
  | x :: L, hp, h3, he => by
    obtain ⟨j, hj⟩ := he.1
    have hx : One3 ((x.1 + 1) ^ x.2) := by rw [hj]; exact res_pow_even (unit_of_prime hp.1 h3.1) j
    exact one_one hx (nval_even_one3 L hp.2 h3.2 he.2)

theorem nval_unit : ∀ L : List (Nat × Nat), primesP L → no3 L → Unit3 (nval L)
  | [], _, _ => Or.inl ⟨0, rfl⟩
  | x :: L, hp, h3 => unit_mul (unit_pow (unit_of_prime hp.1 h3.1) x.2) (nval_unit L hp.2 h3.2)

theorem dvd3_mul_l {a b : Nat} (h : 3 ∣ a) : 3 ∣ a * b := by
  obtain ⟨k, hk⟩ := h; exact ⟨k * b, by rw [hk]; lib_nat⟩

theorem dvd3_mul_r {a b : Nat} (h : 3 ∣ b) : 3 ∣ a * b := by
  obtain ⟨k, hk⟩ := h; exact ⟨a * k, by rw [hk]; lib_nat⟩

/-- **Euler shape and n ≡ 2 (mod 3) force 3 ∣ σ(n).** -/
theorem two3_sig : ∀ L : List (Nat × Nat), primesP L → distinctP L → no3 L → eulerP L → Two3 (nval L) →
    ∀ S : Nat, LibDivFun.sig intR 1 (nval L) = (S : Int) → 3 ∣ S
  | [], _, _, _, h, _, _, _ => h.elim
  | x :: L, hp, hd, h3, he, h2, S, hS => by
    obtain ⟨Sx, SL, hx, hL, e⟩ := sig_split x L hp hd S hS
    rw [e]
    have h2' : Two3 ((x.1 + 1) ^ x.2 * nval L) := h2
    cases he with
    | inl h =>
      have hLo := nval_even_one3 L hp.2 h3.2 h.2
      obtain ⟨t, ht⟩ := h.1.2
      cases unit_of_prime hp.1 h3.1 with
      | inl hp1 =>
        obtain ⟨a, ha⟩ := one_one (one3_pow hp1 x.2) hLo
        obtain ⟨b, hb⟩ := h2'
        exact absurd (ha.symm.trans hb) (ne12 a b)
      | inr hp2 =>
        obtain ⟨R, hR⟩ := hp2
        obtain ⟨Z, ⟨z, hz⟩, ez⟩ := sig_m32_odd hp.1 hR (2 * t)
        rw [show 2 * (2 * t) + 1 = x.2 by rw [ht]; lib_nat, hx, hz] at ez
        exact dvd3_mul_l ⟨z, Int.ofNat.inj ez⟩
    | inr h =>
      obtain ⟨j, hj⟩ := h.1
      have hxo : One3 ((x.1 + 1) ^ x.2) := by rw [hj]; exact res_pow_even (unit_of_prime hp.1 h3.1) j
      have hL2 : Two3 (nval L) := by
        cases tri (nval L) with
        | inl h0 =>
          obtain ⟨a, ha⟩ := hxo; obtain ⟨b, hb⟩ := h0; obtain ⟨c, hc⟩ := h2'
          rw [ha, hb] at hc
          exact absurd ((by lib_nat : 3 * (3 * a * b + b) = (3 * a + 1) * (3 * b)).trans hc) (ne02 _ _)
        | inr h12 => cases h12 with
          | inl h1 =>
            obtain ⟨a, ha⟩ := one_one hxo h1; obtain ⟨b, hb⟩ := h2'
            exact absurd (ha.symm.trans hb) (ne12 a b)
          | inr h2 => exact h2
      exact dvd3_mul_r (two3_sig L hp.2 hd.2 h3.2 h.2 hL2 SL hL)

/-- **An odd perfect number prime to 3 is congruent to 1 modulo 3.** -/
theorem perfect_one3 (L : List (Nat × Nat)) (hp : primesP L) (hd : distinctP L) (ho : oddsP L) (h3 : no3 L)
    (h : LibDivFun.sig intR 1 (nval L) = 2 * ((nval L : Nat) : Int)) : One3 (nval L) := by
  cases nval_unit L hp h3 with
  | inl h1 => exact h1
  | inr h2 =>
    obtain ⟨S, hS⟩ := sig_nat (nval L)
    have hS2 : S = 2 * nval L := by rw [hS] at h; exact Int.ofNat.inj h
    obtain ⟨m, hm⟩ := two3_sig L hp hd h3 (euler_form L hp hd ho h) h2 S hS
    obtain ⟨k, hk⟩ := h2
    rw [hS2, hk] at hm
    exact absurd ((by lib_nat : 3 * (2 * k + 1) + 1 = 2 * (3 * k + 2)).trans hm).symm (ne01 m (2 * k + 1))

end LibAOddMod3

#print axioms LibAOddMod3.geo_m32
#print axioms LibAOddMod3.sig_m32_odd
#print axioms LibAOddMod3.two3_sig
#print axioms LibAOddMod3.perfect_one3

#print axioms LibAOddMod3.tri
#print axioms LibAOddMod3.ne01
#print axioms LibAOddMod3.ne02
#print axioms LibAOddMod3.ne12
#print axioms LibAOddMod3.unit_of_prime
#print axioms LibAOddMod3.one_one
#print axioms LibAOddMod3.one_two
#print axioms LibAOddMod3.two_two
#print axioms LibAOddMod3.two_one
#print axioms LibAOddMod3.unit_mul
#print axioms LibAOddMod3.one3_pow
#print axioms LibAOddMod3.unit_pow
#print axioms LibAOddMod3.unit_sq
#print axioms LibAOddMod3.res_pow_even
#print axioms LibAOddMod3.nval_even_one3
#print axioms LibAOddMod3.nval_unit
#print axioms LibAOddMod3.dvd3_mul_l
#print axioms LibAOddMod3.dvd3_mul_r
