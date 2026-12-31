/-
  lib/HeckeRelPP.lean — T46 shared library (G1469, agent1 T51): the Hecke relation at prime powers as a divisor sum.

    cof_cancel   cof (X·p) (Y·p) = cof X Y   (0 < Y, 0 < p; floor quotients, no divisibility needed)
    cof_one      cof n 1 = n
    pow_add'     p^(a+b) = p^a·p^b
    sum_G        Σ_{j ≤ t} c(p^j)·a(cof (p^(e+t)) (p^j) · cof (p^t) (p^j)) = hs c(p) (r ↦ a(p^r)) e t
    rel_pp       for a T_p-eigenvector a (a_1 = 1, factor c(p)) and c completely multiplicative (c 1 = 1):
                 a(p^(e+t))·a(p^t) = Σ_{d ∣ gcd(p^(e+t), p^t)} c(d)·a((p^(e+t)/d)·(p^t/d))
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.HeckePowExt
import lib.DirConvPow
import lib.HeckeMult

namespace LibHeckeRelPP
open DetChain LibRing LibMod LibSum LibDivs LibDivSum LibVal LibFastGcd LibHeckeOp LibHeckeEigen LibHeckePowRel LibHeckePowExt

variable {R : Type} (K : CRing R)

theorem cof_cancel {X Y p : Nat} (hY : 0 < Y) (hp : 0 < p) : cof (X * p) (Y * p) = cof X Y := by
  have hYp : 0 < Y * p := Nat.mul_pos hY hp
  unfold cof
  rw [(qr_spec hYp (X * p)).1, (qr_spec hY X).1]
  have hr : md Y X * p < Y * p := Nat.mul_lt_mul_of_pos_right (md_lt hY X) hp
  have hs : X * p = Y * p * dv Y X + md Y X * p := by
    have e := spec Y X
    calc X * p = (Y * dv Y X + md Y X) * p := by rw [← e]
      _ = Y * p * dv Y X + md Y X * p := by lib_nat
  exact (md_unique hr hs).2

theorem cof_one (n : Nat) : cof n 1 = n := by
  unfold cof
  rw [(qr_spec (Nat.zero_lt_succ 0) n).1]
  exact (md_unique (n := 1) (a := n) (q := n) (r := 0) (Nat.zero_lt_succ 0) (by lib_nat)).2

theorem pow_add' (p a : Nat) : ∀ b, p ^ (a + b) = p ^ a * p ^ b
  | 0 => by show p ^ a = p ^ a * 1; lib_nat
  | b + 1 => by
    show p ^ (a + b) * p = p ^ a * (p ^ b * p)
    rw [pow_add' p a b]; lib_nat

def G (c : Nat → R) (a : Nat → R) (p e t j : Nat) : R :=
  K.mul (c (p ^ j)) (a (cof (p ^ (e + t)) (p ^ j) * cof (p ^ t) (p ^ j)))

theorem sum_G {p : Nat} (hp : 0 < p) (c : Nat → R) (a : Nat → R) (hc1 : c 1 = K.one)
    (hcm : ∀ x y, c (x * y) = K.mul (c x) (c y)) (e : Nat) :
    ∀ t, sum (toSemi K) (G K c a p e t) (rng (t + 1)) = hs K (c p) (fun r => a (p ^ r)) e t
  | 0 => by
    show K.add (K.mul (c 1) (a (cof (p ^ e) 1 * cof 1 1))) K.zero = a (p ^ e)
    rw [hc1, cof_one, cof_one, show p ^ e * 1 = p ^ e by lib_nat]
    lib_ring
  | t + 1 => by
    rw [LibDetKernel.sum_split0 K (t + 1)]
    have hstep : ∀ j, G K c a p e (t + 1) (j + 1) = K.mul (c p) (G K c a p e t j) := by
      intro j
      have hpj : 0 < p ^ j := LibPrimePow.pow_pos hp j
      show K.mul (c (p ^ j * p)) (a (cof (p ^ (e + t) * p) (p ^ j * p) * cof (p ^ t * p) (p ^ j * p)))
        = K.mul (c p) (K.mul (c (p ^ j)) (a (cof (p ^ (e + t)) (p ^ j) * cof (p ^ t) (p ^ j))))
      rw [cof_cancel hpj hp, cof_cancel hpj hp, hcm]
      generalize c p = C
      generalize c (p ^ j) = D
      lib_ring
    have hm : sum (toSemi K) (fun j => K.mul (c p) (G K c a p e t j)) (rng (t + 1))
        = K.mul (c p) (sum (toSemi K) (G K c a p e t) (rng (t + 1))) :=
      (mul_sum (toSemi K) (c p) (G K c a p e t) (rng (t + 1))).symm
    rw [sum_ext (toSemi K) _ _ hstep, hm, sum_G hp c a hc1 hcm e t]
    show K.add (K.mul (c 1) (a (cof (p ^ (e + (t + 1))) 1 * cof (p ^ (t + 1)) 1))) _
      = K.add (a (p ^ (e + t + t + 2))) (K.mul (c p) (hs K (c p) (fun r => a (p ^ r)) e t))
    rw [hc1, cof_one, cof_one, ← pow_add', show e + (t + 1) + (t + 1) = e + t + t + 2 by lib_nat]
    generalize hs K (c p) (fun r => a (p ^ r)) e t = H
    lib_ring

theorem fgcd_pow {p : Nat} (hp : 0 < p) (e t : Nat) : fgcd (p ^ (e + t)) (p ^ t) = p ^ t := by
  have hpt : 0 < p ^ t := LibPrimePow.pow_pos hp t
  refine LibCopDiv.dvd_antisymm' (fgcd_dvd_right _ _) (dvd_fgcd ⟨p ^ e, ?_⟩ ⟨1, by lib_nat⟩) hpt
  rw [show e + t = t + e by lib_nat, pow_add']

theorem rel_pp {p : Nat} (hp : LibPrimePow.Prime p) (c : Nat → R) (a : Nat → R)
    (heig : ∀ n, hk K p (c p) a n = K.mul (a p) (a n)) (h1 : a 1 = K.one) (hc1 : c 1 = K.one)
    (hcm : ∀ x y, c (x * y) = K.mul (c x) (c y)) (e t : Nat) :
    K.mul (a (p ^ (e + t))) (a (p ^ t))
      = sum (toSemi K) (fun d => K.mul (c d) (a (cof (p ^ (e + t)) d * cof (p ^ t) d))) (divs (fgcd (p ^ (e + t)) (p ^ t))) := by
  have hp0 : 0 < p := Nat.lt_trans (Nat.zero_lt_succ 0) hp.1
  rw [fgcd_pow hp0, LibDirConvPow.divs_pow_sum K hp _ t]
  show _ = sum (toSemi K) (G K c a p e t) (rng (t + 1))
  rw [sum_G K hp0 c a hc1 hcm e t, ← LibHeckeMult.pp_pow, ← LibHeckeMult.pp_pow,
    hecke_pow_mul K hp.1 (c p) (a p) a heig h1 e t]
  exact hs_ext K (c p) _ _ (fun r => by show a (pp p r) = a (p ^ r); rw [LibHeckeMult.pp_pow]) e t

end LibHeckeRelPP

#print axioms LibHeckeRelPP.cof_cancel
#print axioms LibHeckeRelPP.sum_G
#print axioms LibHeckeRelPP.rel_pp

#print axioms LibHeckeRelPP.cof_one
#print axioms LibHeckeRelPP.pow_add'
#print axioms LibHeckeRelPP.fgcd_pow
