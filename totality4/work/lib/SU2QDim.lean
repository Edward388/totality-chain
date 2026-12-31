/-
  lib/SU2QDim.lean — T46 shared library: quantum dimensions d_n = chi_n(q + q', 1) of SU(2) at level k, for q q' = 1
  in a domain with q^(k+2) = −1 (q a primitive 2(k+2)-th root of unity, q ≠ q').
    weyl_q          (q − q') d_n = q^(n+1) − q'^(n+1)
    cancel          a ≠ 0, a x = a y -> x = y   (domain)
    level_point     chi_(k+1)(q + q', 1) = 0       (the root of unity is a level-k point)
    chi_k_one       d_k = 1
    qdim_symm       i + n = k -> d_i = d_n
    qdim_ne         q^(2n+2) ≠ 1 -> d_n ≠ 0
    qdim_sq         (q − q')^2 Σ_(n ≤ k) d_n^2 = −2(k + 2)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.SU2Verlinde
import lib.SU2SMatrix

namespace LibSU2QDim
open DetChain LibRing LibSU2Char LibSU2SMatrix

variable {R : Type} (K : CRing R) (q q' : R)

/-- **(q − q') d_n = q^(n+1) − q'^(n+1).** -/
theorem weyl_q (hq : K.mul q q' = K.one) (n : Nat) :
    K.mul (K.add q (K.neg q')) (chi K (K.add q q') K.one n) = K.add (pw K q (n + 1)) (K.neg (pw K q' (n + 1))) := by
  have w := (LibSU2Weyl.weyl K q q' n).1
  rw [hq] at w; exact w

theorem cancel (hK : NoZD K) (a x y : R) (ha : a ≠ K.zero) (h : K.mul a x = K.mul a y) : x = y := by
  have z : K.mul a (K.add x (K.neg y)) = K.zero := by
    have e : K.mul a (K.add x (K.neg y)) = K.add (K.mul a x) (K.neg (K.mul a y)) := by lib_ring
    rw [e, h]; lib_ring
  match hK _ _ z with
  | Or.inl h0 => exact absurd h0 ha
  | Or.inr h1 =>
    have e : x = K.add (K.add x (K.neg y)) y := by lib_ring
    rw [e, h1]; lib_ring

theorem inv_neg (hq : K.mul q q' = K.one) (m : Nat) (hk : pw K q m = K.neg K.one) : pw K q' m = K.neg K.one := by
  have e := mul_pw K q q' m
  rw [hq, pw_one', hk] at e
  have f : pw K q' m = K.neg (K.mul (K.neg K.one) (pw K q' m)) := by lib_ring
  rw [f, ← e]

/-- **The root of unity is a level-k point: chi_(k+1)(q + q', 1) = 0.** -/
theorem level_point (hK : NoZD K) (hq : K.mul q q' = K.one) (hne : K.add q (K.neg q') ≠ K.zero) (k : Nat)
    (hk : pw K q (k + 2) = K.neg K.one) : chi K (K.add q q') K.one (k + 1) = K.zero := by
  apply cancel K hK _ _ _ hne
  rw [weyl_q K q q' hq, show k + 1 + 1 = k + 2 from rfl, hk, inv_neg K q q' hq (k + 2) hk]; lib_ring

/-- **d_k = 1.** -/
theorem chi_k_one (hK : NoZD K) (hq : K.mul q q' = K.one) (hne : K.add q (K.neg q') ≠ K.zero) (k : Nat)
    (hk : pw K q (k + 2) = K.neg K.one) : chi K (K.add q q') K.one k = K.one := by
  apply cancel K hK _ _ _ hne
  rw [weyl_q K q q' hq]
  have hk' := inv_neg K q q' hq (k + 2) hk
  have a : pw K q (k + 1) = K.neg q' := by
    have e : pw K q (k + 1) = K.mul (K.mul (pw K q (k + 1)) q) q' := by
      rw [show K.mul (K.mul (pw K q (k + 1)) q) q' = K.mul (pw K q (k + 1)) (K.mul q q') by lib_ring, hq]; lib_ring
    rw [e, show K.mul (pw K q (k + 1)) q = pw K q (k + 2) from rfl, hk]; lib_ring
  have b : pw K q' (k + 1) = K.neg q := by
    have e : pw K q' (k + 1) = K.mul (K.mul (pw K q' (k + 1)) q') q := by
      rw [show K.mul (K.mul (pw K q' (k + 1)) q') q = K.mul (pw K q' (k + 1)) (K.mul q q') by lib_ring, hq]; lib_ring
    rw [e, show K.mul (pw K q' (k + 1)) q' = pw K q' (k + 2) from rfl, hk']; lib_ring
  rw [a, b]; lib_ring

/-- **d_i = d_n when i + n = k.** -/
theorem qdim_symm (hK : NoZD K) (hq : K.mul q q' = K.one) (hne : K.add q (K.neg q') ≠ K.zero) (k : Nat)
    (hk : pw K q (k + 2) = K.neg K.one) (i n : Nat) (h : i + n = k) :
    chi K (K.add q q') K.one i = chi K (K.add q q') K.one n := by
  have s := LibSU2Verlinde.simple_current K (K.add q q') k (level_point K q q' hK hq hne k hk) i n h
  rw [chi_k_one K q q' hK hq hne k hk] at s
  rw [← s]; generalize chi K (K.add q q') K.one n = x; lib_ring

/-- **d_n ≠ 0 when q^(2n+2) ≠ 1.** -/
theorem qdim_ne (hq : K.mul q q' = K.one) (n : Nat) (h : pw K q (n + 1 + (n + 1)) ≠ K.one) :
    chi K (K.add q q') K.one n ≠ K.zero := fun e => by
  apply h
  have w := weyl_q K q q' hq n
  rw [e] at w
  have hx : K.mul (pw K q (n + 1)) (pw K q' (n + 1)) = K.one := by rw [← mul_pw, hq, pw_one']
  rw [pw_add]
  have eq : pw K q (n + 1) = pw K q' (n + 1) := by
    have f : pw K q (n + 1) = K.add (K.add (pw K q (n + 1)) (K.neg (pw K q' (n + 1)))) (pw K q' (n + 1)) := by lib_ring
    rw [f, ← w]; lib_ring
  rw [show K.mul (pw K q (n + 1)) (pw K q (n + 1)) = K.mul (pw K q (n + 1)) (pw K q' (n + 1)) by rw [← eq], hx]

/-- **(q − q')^2 Σ_(n ≤ k) d_n^2 = −2(k + 2).** -/
theorem qdim_sq (hK : NoZD K) (hq : K.mul q q' = K.one) (hne : K.add q (K.neg q') ≠ K.zero) (k : Nat)
    (hk : pw K q (k + 2) = K.neg K.one) :
    K.mul (K.mul (K.add q (K.neg q')) (K.add q (K.neg q'))) (LibSU2Verlinde.sqS K (K.add q q') k)
      = K.neg (castN K (2 * (k + 2))) := by
  rw [← LibSU2Verlinde.global_dim K (K.add q q') k (level_point K q q' hK hq hne k hk),
    show castN K 4 = K.add K.one (K.add K.one (K.add K.one (K.add K.one K.zero))) from rfl]
  generalize LibSU2Verlinde.sqS K (K.add q q') k = S
  have e : K.mul (K.mul (K.add q (K.neg q')) (K.add q (K.neg q'))) S
      = K.add (K.neg (K.mul (K.add (K.add K.one (K.add K.one (K.add K.one (K.add K.one K.zero)))) (K.neg (K.mul (K.add q q') (K.add q q')))) S))
          (K.mul (K.add K.one (K.add K.one (K.add K.one (K.add K.one K.zero)))) (K.mul (K.add K.one (K.neg (K.mul q q'))) S)) := by
    lib_ring
  rw [e, hq]; lib_ring

end LibSU2QDim

#print axioms LibSU2QDim.weyl_q
#print axioms LibSU2QDim.cancel
#print axioms LibSU2QDim.level_point
#print axioms LibSU2QDim.chi_k_one
#print axioms LibSU2QDim.qdim_symm
#print axioms LibSU2QDim.qdim_ne
#print axioms LibSU2QDim.qdim_sq

#print axioms LibSU2QDim.inv_neg
