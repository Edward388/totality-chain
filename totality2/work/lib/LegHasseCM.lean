/-
  lib/LegHasseCM.lean — T46 shared library, cycle 234: λ = −1 in the Legendre family (y² = x³ − x).

  Finite field data (LibFFSum), q − 1 = n + 1 = 2h:
    convR_sum       convR f g k = Σ_{i < k+1} f(i) g(k − i)
    hasse_neg_one   H(−1) = Σ_{i ≤ h} C(h,i)² (−1)^i = (−1)^j C(2j, j) (h = 2j),  0 (h = 2j + 1)
    cm_even         h = 2j:     Σ_x (x(x−1)(x+1))^h = −(−1)^j C(2j, j)
    cm_odd          h = 2j + 1: Σ_x (x(x−1)(x+1))^h = 0              (q ≡ 3 mod 4: supersingular)
  (agent1 HasseCM/GaussCong's −(−1)^(k+1) C(2k+2, k+1) via LegHasse + AltConv; for all finite field data, including 𝔽_{p²}.)
  Lean 4 core only, no axioms.
-/
import lib.LegHasse
import lib.AltConv
import lib.Wilson

namespace LibLegHasseCM
open DetChain LibRing LibSum LibSemi LibBinom LibFFSum LibDist LibFFPoly LibPoly LibLegSum LibAltConv LibLegHasse

section
variable {R : Type} (K : CRing R)

theorem convR_sum (f g : Nat → R) : ∀ k, convR K f g k = sum (toSemi K) (fun i => K.mul (f i) (g (k - i))) (rng (k + 1))
  | 0 => by show K.mul (f 0) (g 0) = K.add (K.mul (f 0) (g 0)) K.zero; lib_ring
  | k + 1 => by
    show K.add (K.mul (f 0) (g (k + 1))) (convR K (fun i => f (i + 1)) g k) = _
    rw [convR_sum (fun i => f (i + 1)) g k]
    have e : rng (k + 1 + 1) = rng 1 ++ (rng (k + 1)).map (fun i => 1 + i) := by
      rw [show k + 1 + 1 = 1 + (k + 1) by lib_nat]; exact rng_add 1 (k + 1)
    rw [e, sum_append (toSemi K), sum_map (toSemi K)]
    have e' : ∀ i, K.mul (f (1 + i)) (g (k + 1 - (1 + i))) = K.mul (f (i + 1)) (g (k - i)) := fun i => by
      rw [show 1 + i = i + 1 by lib_nat, Nat.succ_sub_succ]
    rw [sum_ext (toSemi K) (fun i => K.mul (f (1 + i)) (g (k + 1 - (1 + i)))) _ e']
    show _ = K.add (K.add (K.mul (f 0) (g (k + 1 - 0))) K.zero) _
    generalize sum (toSemi K) (fun i => K.mul (f (i + 1)) (g (k - i))) (rng (k + 1)) = S
    show K.add (K.mul (f 0) (g (k + 1))) S = K.add (K.add (K.mul (f 0) (g (k + 1))) K.zero) S
    lib_ring

/-- H(−1) as a convolution. -/
theorem hasse_conv (h : Nat) :
    sum (toSemi K) (fun i => K.mul (K.mul (castN K (C h i)) (castN K (C h i))) (pw K (K.neg K.one) i)) (rng (h + 1))
      = convR K (A K h) (B K h) h := by
  rw [convR_sum]
  apply sum_ext_mem (toSemi K); intro i hi
  show _ = K.mul (K.mul (pw K (K.neg K.one) i) (castN K (C h i))) (castN K (C h (h - i)))
  rw [← LibBinomSym.C_symm h i (Nat.le_of_lt_succ (mem_rng hi))]; lib_ring

theorem hasse_even (j : Nat) :
    sum (toSemi K) (fun i => K.mul (K.mul (castN K (C (2 * j) i)) (castN K (C (2 * j) i))) (pw K (K.neg K.one) i)) (rng (2 * j + 1))
      = K.mul (pw K (K.neg K.one) j) (castN K (C (2 * j) j)) := by
  rw [hasse_conv]; exact alt_conv_even K (2 * j) j

theorem hasse_odd (j : Nat) :
    sum (toSemi K) (fun i => K.mul (K.mul (castN K (C (2 * j + 1) i)) (castN K (C (2 * j + 1) i))) (pw K (K.neg K.one) i)) (rng (2 * j + 1 + 1))
      = K.zero := by
  rw [hasse_conv]; exact alt_conv_odd K (2 * j + 1) j
end

section FF
variable {R : Type} [DecidableEq R] (K : CRing R)
variable (hK : NoZD K) (h10 : K.one ≠ K.zero) (els : List R) (hd : Dist els) (hall : ∀ x, x ∈ els) (n : Nat)
  (hlen : els.length = n + 2) (hfer : ∀ x, x ≠ K.zero → pw K x (n + 1) = K.one) (hq : castN K (n + 2) = K.zero)

include hK h10 hd hall hlen hfer hq in
/-- **h = 2j:** Σ_x (x(x−1)(x+1))^h = −(−1)^j C(2j, j). -/
theorem cm_even (j : Nat) (hn : n + 1 = 2 * (2 * j)) :
    sum (toSemi K) (fun x => pw K (legF K (K.neg K.one) x) (2 * j)) els
      = K.neg (K.mul (pw K (K.neg K.one) j) (castN K (C (2 * j) j))) := by
  rw [leg_hasse K hK h10 els hd hall n hlen hfer hq (2 * j) hn, hasse_even, LibWilson.pw_neg_one_even]
  lib_ring

include hK h10 hd hall hlen hfer hq in
/-- **h = 2j + 1:** Σ_x (x(x−1)(x+1))^h = 0. -/
theorem cm_odd (j : Nat) (hn : n + 1 = 2 * (2 * j + 1)) :
    sum (toSemi K) (fun x => pw K (legF K (K.neg K.one) x) (2 * j + 1)) els = K.zero := by
  rw [leg_hasse K hK h10 els hd hall n hlen hfer hq (2 * j + 1) hn, hasse_odd]
  lib_ring
end FF

end LibLegHasseCM

#print axioms LibLegHasseCM.convR_sum
#print axioms LibLegHasseCM.hasse_conv
#print axioms LibLegHasseCM.hasse_even
#print axioms LibLegHasseCM.hasse_odd
#print axioms LibLegHasseCM.cm_even
#print axioms LibLegHasseCM.cm_odd
