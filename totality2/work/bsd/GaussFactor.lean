/-
  bsd/GaussFactor.lean — T39 goal BB-1q-4d (existence of the factorization in Z[i]): every Gaussian integer a of
  norm n > 0 is a unit times a product of irreducibles (factor). By descent on n: norm 1 is a unit
  (u = a, no factors); for n > 1 an irreducible p divides a (bsd/GaussIrrDiv.irr_div), a = p c with
  N(a) = N(p) N(c) (bsd/GaussNorm.norm_mul), and N(p) > 1 makes N(c) < n.
    gprod                  the product of a list of Gaussian integers
    gm_comm, lt_mul        a b = b a;  m < k m for k > 1, m > 0
    pos_c                  the cofactor has positive norm
    factor_fuel, factor    the statement
  Lean 4 core plus bsd/GaussIrrDiv. Proofs by hand.
-/
import bsd.GaussIrrDiv

namespace GaussFactor
open LibInt EulerMatch GaussEuclid GaussNorm GaussPrime GaussBox

/-- The product of a list of Gaussian integers. -/
def gprod : List (Int × Int) → Int × Int
  | [] => (1, 0)
  | p :: l => gmul p (gprod l)

theorem gm_comm (a b : Int × Int) : gmul a b = gmul b a := by
  obtain ⟨a1, a2⟩ := a
  obtain ⟨b1, b2⟩ := b
  show ((a1 * b1 - a2 * b2), (a1 * b2 + a2 * b1)) = ((b1 * a1 - b2 * a2), (b1 * a2 + b2 * a1))
  exact pe _ _ _ _ (by lib_int) (by lib_int)

/-- m < k m when k > 1 and m > 0. -/
theorem lt_mul (k m : Nat) (hk : 1 < k) (hm : 0 < m) : m < k * m := by
  cases k with
  | zero => exact absurd hk (Nat.not_lt_zero 1)
  | succ k1 =>
    cases k1 with
    | zero => exact absurd hk (Nat.lt_irrefl 1)
    | succ j =>
      show m < Nat.succ (Nat.succ j) * m
      rw [Nat.succ_mul, Nat.succ_mul]
      exact Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right hm) (Nat.add_le_add_right (Nat.le_add_left m (j * m)) m)

/-- The cofactor of a positive norm has positive norm. -/
theorem pos_c (n x y : Nat) (hn : 0 < n) (e : n = x * y) : 0 < y := by
  cases y with
  | zero =>
    rw [e] at hn
    exact absurd hn (Nat.lt_irrefl 0)
  | succ k => exact Nat.succ_pos k

theorem factor_fuel : ∀ (F n : Nat) (a : Int × Int), n < F → 0 < n → gnormI a = Int.ofNat n →
    ∃ u ps, gnormI u = 1 ∧ (∀ p, p ∈ ps → GIrr p) ∧ a = gmul u (gprod ps)
  | 0, n, _, h, _, _ => absurd h (Nat.not_lt_zero n)
  | F + 1, n, a, hF, hn, ha => by
    cases Nat.lt_or_ge 1 n with
    | inr h1 =>
      have e : n = 1 := Nat.le_antisymm h1 hn
      refine ⟨a, [], ?_, (fun p hp => by cases hp), (GaussIrr.g_mul_one a).symm⟩
      rw [ha, e]
      rfl
    | inl h1 =>
      obtain ⟨p, hp, ⟨c, hc⟩, hpn⟩ := GaussIrrDiv.irr_div a n h1 ha
      have nm := norm_mul p c
      rw [← hc, ha, norm_eq p, norm_eq c] at nm
      have e2 : n = normN p * normN c := Int.ofNat.inj nm
      have hm : 0 < normN c := pos_c n (normN p) (normN c) hn e2
      have hlt : normN c < n := by
        rw [e2]
        exact lt_mul _ _ hpn hm
      obtain ⟨u, ps, hu, hps, hcu⟩ :=
        factor_fuel F (normN c) c (Nat.lt_of_lt_of_le hlt (Nat.le_of_lt_succ hF)) hm (norm_eq c)
      refine ⟨u, p :: ps, hu, fun q hq => ?_, ?_⟩
      · cases hq with
        | head => exact hp
        | tail _ h => exact hps q h
      · rw [hc, hcu]
        show gmul p (gmul u (gprod ps)) = gmul u (gmul p (gprod ps))
        rw [← id4, gm_comm p u, id4]

/-- **Every Gaussian integer of positive norm is a unit times a product of irreducibles.** -/
theorem factor (a : Int × Int) (n : Nat) (hn : 0 < n) (ha : gnormI a = Int.ofNat n) :
    ∃ u ps, gnormI u = 1 ∧ (∀ p, p ∈ ps → GIrr p) ∧ a = gmul u (gprod ps) :=
  factor_fuel (n + 1) n a (Nat.lt_succ_self n) hn ha

end GaussFactor

#print axioms GaussFactor.gprod
#print axioms GaussFactor.gm_comm
#print axioms GaussFactor.lt_mul
#print axioms GaussFactor.pos_c
#print axioms GaussFactor.factor_fuel
#print axioms GaussFactor.factor
