/-
  lib/HeckePowT.lean — T46 shared library (G1482c, agent1 T51): the divisor-sum T_(p^r) equals the recursion S_r.

    T_pow    p prime, c completely multiplicative with c 1 = 1, 0 < x:
               (T_(p^r) a)(x) = Σ_{d ∣ gcd(x, p^r)} c(d)·a((x/d)(p^r/d)) = S_r(x) = hkr p (c p) r a x
  so the divisor-sum operator T_(p^r) of HeckeOpMul is the recursively defined T_(p^r) of HeckePowOp.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.HeckeOpMul
import lib.HeckePowS
import lib.GcdMul
import lib.MobiusPow

namespace LibHeckePowT
open DetChain LibRing LibMod LibSum LibDivs LibDivSum LibFastGcd LibCRTList LibHeckeOp LibHeckeRelSplit LibHeckePowS

variable {R : Type} (K : CRing R)

theorem hs_one_right (c a : Nat → R) (hc1 : c 1 = K.one) {x : Nat} (hg : fgcd x 1 = 1) :
    HS K c a x 1 = a x := by
  unfold HS
  rw [hg, show divs 1 = [1] by decide]
  show K.add (K.mul (c 1) (a (cof x 1 * cof 1 1))) K.zero = a x
  rw [LibHeckeRelPP.cof_one, LibHeckeRelPP.cof_one, Nat.mul_one, hc1]
  generalize a x = X
  lib_ring

theorem T_pow {p : Nat} (hp : LibPrimePow.Prime p) (c a : Nat → R) (hc1 : c 1 = K.one)
    (hcm : ∀ x y, c (x * y) = K.mul (c x) (c y)) :
    ∀ r x, 0 < x → HS K c a x (p ^ r) = S K p (c p) a r x
  | 0, x, _ => hs_one_right K c a hc1
      (LibCopDiv.fgcd_eq_bez (Nat.zero_lt_succ 0) ⟨x, (Nat.one_mul x).symm⟩ ⟨1, rfl⟩ (fun _ _ h => h)).symm
  | r + 1, x, hx => by
    have hp0 : 0 < p := Nat.lt_trans (Nat.zero_lt_succ 0) hp.1
    cases LibPrimePow.dvd_dec p x hp0 with
    | inr hnd =>
      have hg : fgcd x (p ^ (r + 1)) = 1 := by
        have h := LibPrimePow.cop_pow hp hnd (r + 1) _ (fgcd_dvd_right x (p ^ (r + 1))) (fgcd_dvd_left x (p ^ (r + 1)))
        exact h
      obtain ⟨s, hs⟩ := LibHeckeOp.md_ne_of_not_dvd hp0 hnd
      unfold HS
      rw [hg, show divs 1 = [1] by decide]
      show K.add (K.mul (c 1) (a (cof x 1 * cof (p ^ (r + 1)) 1))) K.zero
        = K.add (a (x * p ^ (r + 1))) (cond (Nat.beq (md p x) 0) (K.mul (c p) (S K p (c p) a r (dv p x))) K.zero)
      rw [hs, LibHeckeRelPP.cof_one, LibHeckeRelPP.cof_one, hc1]
      show K.add (K.mul K.one (a (x * p ^ (r + 1)))) K.zero = K.add (a (x * p ^ (r + 1))) K.zero
      generalize a (x * p ^ (r + 1)) = X
      lib_ring
    | inl hd =>
      obtain ⟨y, hy⟩ := hd
      subst hy
      have hy0 : 0 < y := Nat.pos_of_ne_zero (fun h => by rw [h, Nat.mul_zero] at hx; exact Nat.lt_irrefl 0 hx)
      have hpr : 0 < p ^ r := LibPrimePow.pow_pos hp0 r
      have h := md_unique (n := p) (a := p * y) (q := y) (r := 0) hp0 (by lib_nat)
      have ih := T_pow hp c a hc1 hcm r y hy0
      obtain ⟨w, _, hw⟩ := LibMobiusPow.dvd_prime_pow hp r _ (fgcd_dvd_right y (p ^ r))
      have hg : fgcd (p * y) (p ^ (r + 1)) = p ^ (w + 1) := by
        rw [show p ^ (r + 1) = p * p ^ r by show p ^ r * p = p * p ^ r; lib_nat,
          LibGcdMul.gcd_mul_left hp0 hpr, hw]
        show p * p ^ w = p ^ w * p
        lib_nat
      show HS K c a (p * y) (p ^ (r + 1))
        = K.add (a (p * y * p ^ (r + 1))) (cond (Nat.beq (md p (p * y)) 0) (K.mul (c p) (S K p (c p) a r (dv p (p * y)))) K.zero)
      rw [h.1, h.2, ← ih]
      show _ = K.add (a (p * y * p ^ (r + 1))) (K.mul (c p) (HS K c a y (p ^ r)))
      unfold HS
      rw [hg, hw, LibDirConvPow.divs_pow_sum K hp _ (w + 1), LibDirConvPow.divs_pow_sum K hp _ w,
        show w + 1 + 1 = 1 + (w + 1) by lib_nat, sum_rng_add (toSemi K) _ 1 (w + 1)]
      have hA : sum (toSemi K) (fun j => K.mul (c (p ^ j)) (a (cof (p * y) (p ^ j) * cof (p ^ (r + 1)) (p ^ j)))) (rng 1)
          = a (p * y * p ^ (r + 1)) := by
        show K.add (K.mul (c (p ^ 0)) (a (cof (p * y) (p ^ 0) * cof (p ^ (r + 1)) (p ^ 0)))) K.zero = _
        rw [Nat.pow_zero, LibHeckeRelPP.cof_one, LibHeckeRelPP.cof_one, hc1]
        generalize a (p * y * p ^ (r + 1)) = X
        lib_ring
      have hB : sum (toSemi K) (fun j => K.mul (c (p ^ (1 + j))) (a (cof (p * y) (p ^ (1 + j)) * cof (p ^ (r + 1)) (p ^ (1 + j)))))
            (rng (w + 1))
          = K.mul (c p) (sum (toSemi K) (fun j => K.mul (c (p ^ j)) (a (cof y (p ^ j) * cof (p ^ r) (p ^ j)))) (rng (w + 1))) := by
        refine Eq.trans ?_ (mul_sum (toSemi K) (c p) _ _).symm
        refine sum_ext_mem (toSemi K) _ _ _ (fun j _ => ?_)
        have hpj : 0 < p ^ j := LibPrimePow.pow_pos hp0 j
        show K.mul (c (p ^ (1 + j))) (a (cof (p * y) (p ^ (1 + j)) * cof (p ^ (r + 1)) (p ^ (1 + j))))
          = K.mul (c p) (K.mul (c (p ^ j)) (a (cof y (p ^ j) * cof (p ^ r) (p ^ j))))
        rw [show 1 + j = j + 1 by lib_nat]
        show K.mul (c (p ^ j * p)) (a (cof (p * y) (p ^ j * p) * cof (p ^ r * p) (p ^ j * p))) = _
        rw [Nat.mul_comm p y, LibHeckeRelPP.cof_cancel hpj hp0, LibHeckeRelPP.cof_cancel hpj hp0, hcm]
        generalize c p = C1
        generalize c (p ^ j) = C2
        generalize a (cof y (p ^ j) * cof (p ^ r) (p ^ j)) = A
        lib_ring
      exact (congrArg (fun z => K.add z _) hA).trans (congrArg (K.add _) hB)

theorem T_pow_hkr {p : Nat} (hp : LibPrimePow.Prime p) (c a : Nat → R) (hc1 : c 1 = K.one)
    (hcm : ∀ x y, c (x * y) = K.mul (c x) (c y)) (r : Nat) {x : Nat} (hx : 0 < x) :
    LibHeckeOpMul.T K c (p ^ r) a x = LibHeckePowOp.hkr K p (c p) r a x := by
  show HS K c a x (p ^ r) = _
  rw [T_pow K hp c a hc1 hcm r x hx, S_hkr K (Nat.lt_trans (Nat.zero_lt_succ 0) hp.1)]

end LibHeckePowT

#print axioms LibHeckePowT.hs_one_right
#print axioms LibHeckePowT.T_pow
#print axioms LibHeckePowT.T_pow_hkr
