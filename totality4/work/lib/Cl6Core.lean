/-
  lib/Cl6Core.lean — T46 shared library (G1092c): the classical identity Σ(6t+1)q^{t(3t+1)/2}·(q²;q²) = (q;q)³·φ(−q), sum form.

  q^e = 0 for e > r, r < n:
    zd1_eq        Z'₁ = Z'₀                     zd2_zero   Z'₂ = 0
    thA'_zero     Σ_{|k|≤n} (−1)ᵏ q^{k(k−1)/2} = 0          wB'_zero   Σ_{|m|≤n} 2m(−1)^m q^{m²} = 0
    wA'_eq        Σ_{|k|≤n} k(−1)ᵏ q^{k(k−1)/2} = −Σ_{i<n}(−1)ⁱ(2i+1)q^{i(i+1)/2}
    cl6_core      (Σ_{i<n}(−1)ⁱ(2i+1)q^{i(i+1)/2}) · Σ_{|m|≤n}(−1)^m q^{m²} = Z'₀(2n) · Σ_{|t|≤n}(6t+1) q^{t(3t+1)/2}
  All vanishings exact (halves pairing), no division by 2. Lean 4 core only, proofs by hand, no axioms.
-/
import lib.Cl6Split

namespace LibCl6Core
open DetChain LibRing LibSum LibSemi LibInt LibZPow LibZSum LibZSplit LibQuintTerm LibCl6Term LibCl6Split LibQBinom LibCastZ LibQuintW

variable {R : Type} (K : CRing R) (q : R)

def Zd (B : Int → Nat) (W : Nat) : R := zs K (fun m => K.mul (sg K m) (pw K q (B m))) W

theorem D1_neg (m : Int) : D1 m = D0 (-m) := by
  apply nat_eq; rw [c_D1, c_D0]; lib_int

theorem zd1_eq (W : Nat) : Zd K q D1 W = Zd K q D0 W := by
  unfold Zd
  rw [← zs_neg K (fun m => K.mul (sg K m) (pw K q (D0 m))) W]
  unfold zs
  exact sum_ext (toSemi K) _ _ (fun i => by
    show K.mul (sg K _) (pw K q (D1 _)) = K.mul (sg K (- _)) (pw K q (D0 (- _)))
    rw [sg_neg, D1_neg]) _

theorem D2_neg (i : Nat) : D2 (- Int.ofNat (i + 1)) = D2 (Int.ofNat (i + 2)) := by
  apply nat_eq; rw [c_D2, c_D2]
  show 3 * -(Int.ofNat i + 1) * (-(Int.ofNat i + 1) - 1) = 3 * (Int.ofNat i + 2) * (Int.ofNat i + 2 - 1); lib_int

theorem zd2_zero (V : Nat) (hz : pw K q (D2 (Int.ofNat (V + 2))) = K.zero) : Zd K q D2 (V + 1) = K.zero := by
  let g : Int → R := fun m => K.mul (sg K m) (pw K q (D2 m))
  have hneg : sum (toSemi K) (fun i => g (- Int.ofNat (i + 1))) (rng (V + 1))
      = K.neg (K.add (sum (toSemi K) (fun i => g (Int.ofNat (i + 2))) (rng V)) (g (Int.ofNat (V + 2)))) := by
    rw [sum_ext (toSemi K) (fun i => g (- Int.ofNat (i + 1))) (fun i => K.neg (g (Int.ofNat (i + 2)))) (fun i => by
      show K.mul (sg K (- Int.ofNat (i + 1))) (pw K q (D2 (- Int.ofNat (i + 1)))) = K.neg (K.mul (sg K (Int.ofNat (i + 2))) (pw K q (D2 (Int.ofNat (i + 2)))))
      rw [LibQuintZ.sg_neg_succ, D2_neg]; lib_ring) _, sum_neg K, sum_rng_succ (toSemi K) _ V]
    rfl
  have hpos : sum (toSemi K) (fun i => g (Int.ofNat i)) (rng (V + 1 + 1))
      = K.add (g (Int.ofNat 0)) (K.add (g (Int.ofNat 1)) (sum (toSemi K) (fun i => g (Int.ofNat (i + 2))) (rng V))) := by
    rw [sum_head K _ (V + 1), sum_head K _ V]
  have g0 : g (Int.ofNat 0) = K.one := by show K.mul K.one K.one = K.one; lib_ring
  have g1 : g (Int.ofNat 1) = K.neg K.one := by show K.mul (K.mul K.one (K.neg K.one)) K.one = K.neg K.one; lib_ring
  have gV : g (Int.ofNat (V + 2)) = K.zero := by show K.mul _ (pw K q (D2 (Int.ofNat (V + 2)))) = K.zero; rw [hz]; lib_ring
  unfold Zd
  rw [zs_halves K _ (V + 1)]
  show K.add (sum (toSemi K) (fun i => g (Int.ofNat i)) (rng (V + 1 + 1))) (sum (toSemi K) (fun i => g (- Int.ofNat (i + 1))) (rng (V + 1))) = K.zero
  rw [hpos, hneg, g0, g1, gV]
  lib_ring

def thA' (n : Nat) : R := zs K (fun k => K.mul (sg K k) (pw K q (trN k))) n
def wA' (n : Nat) : R := zs K (fun k => K.mul (castZ K k) (K.mul (sg K k) (pw K q (trN k)))) n
def thB' (n : Nat) : R := zs K (fun m => K.mul (sg K m) (pw K q (sqN m))) n
def wB' (n : Nat) : R := zs K (fun m => K.mul (castZ K (2 * m)) (K.mul (sg K m) (pw K q (sqN m)))) n
def Jn (n : Nat) : R := sum (toSemi K) (fun i => K.mul (pw K (K.neg K.one) i) (K.mul (K.add (castN K i) (castN K (i + 1))) (pw K q (tri (i + 1))))) (rng n)

theorem trN_negS (i : Nat) : trN (- Int.ofNat (i + 1)) = tri (i + 2) := rfl

theorem thA'_zero (V : Nat) (hz : pw K q (tri (V + 2)) = K.zero) : thA' K q (V + 1) = K.zero := by
  let g : Int → R := fun k => K.mul (sg K k) (pw K q (trN k))
  have hneg : sum (toSemi K) (fun i => g (- Int.ofNat (i + 1))) (rng (V + 1))
      = K.neg (K.add (sum (toSemi K) (fun i => g (Int.ofNat (i + 2))) (rng V)) (g (Int.ofNat (V + 2)))) := by
    rw [sum_ext (toSemi K) (fun i => g (- Int.ofNat (i + 1))) (fun i => K.neg (g (Int.ofNat (i + 2)))) (fun i => by
      show K.mul (sg K (- Int.ofNat (i + 1))) (pw K q (trN (- Int.ofNat (i + 1)))) = K.neg (K.mul (sg K (Int.ofNat (i + 2))) (pw K q (trN (Int.ofNat (i + 2)))))
      rw [LibQuintZ.sg_neg_succ, trN_negS]
      show K.mul (K.neg (sg K (Int.ofNat (i + 2)))) (pw K q (tri (i + 2))) = K.neg (K.mul (sg K (Int.ofNat (i + 2))) (pw K q (tri (i + 2))))
      lib_ring) _, sum_neg K, sum_rng_succ (toSemi K) _ V]
    rfl
  have hpos : sum (toSemi K) (fun i => g (Int.ofNat i)) (rng (V + 1 + 1))
      = K.add (g (Int.ofNat 0)) (K.add (g (Int.ofNat 1)) (sum (toSemi K) (fun i => g (Int.ofNat (i + 2))) (rng V))) := by
    rw [sum_head K _ (V + 1), sum_head K _ V]
  have g0 : g (Int.ofNat 0) = K.one := by show K.mul K.one K.one = K.one; lib_ring
  have g1 : g (Int.ofNat 1) = K.neg K.one := by show K.mul (K.mul K.one (K.neg K.one)) K.one = K.neg K.one; lib_ring
  have gV : g (Int.ofNat (V + 2)) = K.zero := by show K.mul _ (pw K q (tri (V + 2))) = K.zero; rw [hz]; lib_ring
  unfold thA'
  rw [zs_halves K _ (V + 1)]
  show K.add (sum (toSemi K) (fun i => g (Int.ofNat i)) (rng (V + 1 + 1))) (sum (toSemi K) (fun i => g (- Int.ofNat (i + 1))) (rng (V + 1))) = K.zero
  rw [hpos, hneg, g0, g1, gV]
  lib_ring

theorem wB'_zero (n : Nat) : wB' K q n = K.zero := by
  let g : Int → R := fun m => K.mul (castZ K (2 * m)) (K.mul (sg K m) (pw K q (sqN m)))
  unfold wB'
  rw [zs_halves K _ n, sum_head K _ n]
  show K.add (K.add (g (Int.ofNat 0)) (sum (toSemi K) (fun i => g (Int.ofNat (i + 1))) (rng n))) (sum (toSemi K) (fun i => g (- Int.ofNat (i + 1))) (rng n)) = K.zero
  have g0 : g (Int.ofNat 0) = K.zero := by show K.mul (castZ K (2 * 0)) _ = K.zero; show K.mul K.zero _ = K.zero; lib_ring
  rw [g0, sum_ext (toSemi K) (fun i => g (- Int.ofNat (i + 1))) (fun i => K.neg (g (Int.ofNat (i + 1)))) (fun i => by
      show K.mul (castZ K (2 * - Int.ofNat (i + 1))) (K.mul (sg K (- Int.ofNat (i + 1))) (pw K q (sqN (- Int.ofNat (i + 1)))))
        = K.neg (K.mul (castZ K (2 * Int.ofNat (i + 1))) (K.mul (sg K (Int.ofNat (i + 1))) (pw K q (sqN (Int.ofNat (i + 1))))))
      rw [show 2 * - Int.ofNat (i + 1) = - (2 * Int.ofNat (i + 1)) by lib_int, castZ_neg, sg_neg, LibQuintW.sqN_negS]; lib_ring) _, sum_neg K]
  lib_ring

theorem wA'_eq (n : Nat) (hz : pw K q (tri (n + 1)) = K.zero) : wA' K q n = K.neg (Jn K q n) := by
  let P : Int → R := fun k => K.mul (castZ K k) (K.mul (sg K k) (pw K q (trN k)))
  have hP0 : P (Int.ofNat 0) = K.zero := by show K.mul K.zero _ = K.zero; lib_ring
  -- Q j = P(−j); Σ_{i<n} Q(i+1) + Q 0 = Σ_{j<n} Q j + Q n
  have hQ : K.add (sum (toSemi K) (fun i => P (- Int.ofNat (i + 1))) (rng n)) (P (- Int.ofNat 0))
      = K.add (sum (toSemi K) (fun j => P (- Int.ofNat j)) (rng n)) (P (- Int.ofNat n)) := by
    have a := sum_head K (fun j => P (- Int.ofNat j)) n
    have b := sum_rng_succ (toSemi K) (fun j => P (- Int.ofNat j)) n
    rw [a] at b
    exact Eq.trans (by lib_ring) b
  have hQn : P (- Int.ofNat n) = K.zero := by
    cases n with
    | zero => exact hP0
    | succ n' =>
      show K.mul _ (K.mul _ (pw K q (trN (- Int.ofNat (n' + 1))))) = K.zero
      rw [trN_negS, hz]; lib_ring
  have hQ0 : P (- Int.ofNat 0) = K.zero := hP0
  rw [hQ0, hQn] at hQ
  unfold wA'
  rw [zs_halves K _ n, sum_head K _ n]
  show K.add (K.add (P (Int.ofNat 0)) (sum (toSemi K) (fun i => P (Int.ofNat (i + 1))) (rng n))) (sum (toSemi K) (fun i => P (- Int.ofNat (i + 1))) (rng n)) = _
  rw [hP0, show sum (toSemi K) (fun i => P (- Int.ofNat (i + 1))) (rng n) = sum (toSemi K) (fun j => P (- Int.ofNat j)) (rng n) by
    have := hQ; rw [show ∀ x : R, K.add x K.zero = x from fun x => by lib_ring, show ∀ x : R, K.add x K.zero = x from fun x => by lib_ring] at this; exact this]
  unfold Jn
  rw [← sum_neg K]
  rw [show K.add K.zero (sum (toSemi K) (fun i => P (Int.ofNat (i + 1))) (rng n)) = sum (toSemi K) (fun i => P (Int.ofNat (i + 1))) (rng n) by lib_ring]
  refine Eq.trans (sum_add (toSemi K) _ _ _).symm (sum_ext (toSemi K) _ _ (fun i => ?_) _)
  show K.add (K.mul (castZ K (Int.ofNat (i + 1))) (K.mul (sg K (Int.ofNat (i + 1))) (pw K q (trN (Int.ofNat (i + 1))))))
      (K.mul (castZ K (- Int.ofNat i)) (K.mul (sg K (- Int.ofNat i)) (pw K q (trN (- Int.ofNat i))))) = _
  cases i with
  | zero =>
    show K.add (K.mul (K.add K.one K.zero) (K.mul (K.mul K.one (K.neg K.one)) (pw K q (tri 1)))) (K.mul (castZ K (- Int.ofNat 0)) (K.mul (sg K (- Int.ofNat 0)) (pw K q (trN (- Int.ofNat 0)))))
      = K.neg (K.mul K.one (K.mul (K.add K.zero (K.add K.one K.zero)) (pw K q (tri 1))))
    show K.add _ (K.mul K.zero _) = _
    lib_ring
  | succ i =>
    rw [castZ_neg, sg_neg, trN_negS]
    show K.add (K.mul (castN K (i + 1 + 1)) (K.mul (K.mul (pw K (K.neg K.one) (i + 1)) (K.neg K.one)) (pw K q (tri (i + 1 + 1)))))
        (K.mul (K.neg (castN K (i + 1))) (K.mul (pw K (K.neg K.one) (i + 1)) (pw K q (tri (i + 2)))))
      = K.neg (K.mul (pw K (K.neg K.one) (i + 1)) (K.mul (K.add (castN K (i + 1)) (castN K (i + 1 + 1))) (pw K q (tri (i + 1 + 1)))))
    show K.add (K.mul (K.add K.one (castN K (i + 1))) (K.mul (K.mul (pw K (K.neg K.one) (i + 1)) (K.neg K.one)) (pw K q (tri (i + 1 + 1)))))
        (K.mul (K.neg (castN K (i + 1))) (K.mul (pw K (K.neg K.one) (i + 1)) (pw K q (tri (i + 1 + 1)))))
      = K.neg (K.mul (pw K (K.neg K.one) (i + 1)) (K.mul (K.add (castN K (i + 1)) (K.add K.one (castN K (i + 1)))) (pw K q (tri (i + 1 + 1)))))
    lib_ring

theorem dbl2 (n : Nat) :
    zs K (fun k => zs K (fun m => G K (castZ K) q k m) n) n = K.add (K.mul (wA' K q n) (thB' K q n)) (K.mul (thA' K q n) (wB' K q n)) := by
  let a : Int → R := fun k => K.mul (castZ K k) (K.mul (sg K k) (pw K q (trN k)))
  let b : Int → R := fun m => K.mul (sg K m) (pw K q (sqN m))
  let c : Int → R := fun k => K.mul (sg K k) (pw K q (trN k))
  let d : Int → R := fun m => K.mul (castZ K (2 * m)) (K.mul (sg K m) (pw K q (sqN m)))
  have pt : ∀ k m, G K (castZ K) q k m = K.add (K.mul (a k) (b m)) (K.mul (c k) (d m)) := fun k m => by
    show K.mul (K.mul (sg K k) (sg K m)) (K.mul (castZ K (k + 2 * m)) (pw K q (trN k + sqN m))) = _
    rw [castZ_add, LibLucasDbl.pw_add' K q (trN k) (sqN m)]
    show _ = K.add (K.mul (K.mul (castZ K k) (K.mul (sg K k) (pw K q (trN k)))) (K.mul (sg K m) (pw K q (sqN m))))
      (K.mul (K.mul (sg K k) (pw K q (trN k))) (K.mul (castZ K (2 * m)) (K.mul (sg K m) (pw K q (sqN m)))))
    lib_ring
  unfold wA' thB' thA' wB' zs
  refine Eq.trans (sum_ext (toSemi K) _ _ (fun i => sum_ext (toSemi K) _ _ (fun j => pt _ _) _) _) ?_
  refine Eq.trans (sum_ext (toSemi K) _ _ (fun i => sum_add (toSemi K) _ _ _) _) ?_
  refine Eq.trans (sum_add (toSemi K) _ _ _) ?_
  exact congr (congrArg K.add (sum_mul_sum (toSemi K) _ _ _ _).symm) (sum_mul_sum (toSemi K) _ _ _ _).symm

theorem C0_neg (t : Int) : C0 (-t) = C1 t := by
  apply nat_eq
  apply cancel2
  rw [c2_C0, c2_C1]; lib_int

def S6 (n : Nat) : R := zs K (fun t => K.mul (castZ K (6 * t + 1)) (pw K q (C1 t))) n

section Core
variable (r : Nat) (hP : ∀ e, r < e → pw K q e = K.zero)

theorem T_diff2 (n : Nat) :
    K.add (zs K (fun t => K.mul (castZ K (3 * t + 0)) (pw K q (C0 t))) n) (K.neg (zs K (fun t => K.mul (castZ K (3 * t + 1)) (pw K q (C1 t))) n))
      = K.neg (S6 K q n) := by
  rw [← zs_neg K (fun t => K.mul (castZ K (3 * t + 0)) (pw K q (C0 t))) n]
  unfold S6 zs
  rw [← sum_neg K, ← sum_neg K]
  refine Eq.trans (sum_add (toSemi K) _ _ _).symm (sum_ext (toSemi K) _ _ (fun i => ?_) _)
  show K.add (K.mul (castZ K (3 * -(Int.ofNat i - Int.ofNat n) + 0)) (pw K q (C0 (-(Int.ofNat i - Int.ofNat n)))))
      (K.neg (K.mul (castZ K (3 * (Int.ofNat i - Int.ofNat n) + 1)) (pw K q (C1 (Int.ofNat i - Int.ofNat n)))))
    = K.neg (K.mul (castZ K (6 * (Int.ofNat i - Int.ofNat n) + 1)) (pw K q (C1 (Int.ofNat i - Int.ofNat n))))
  rw [C0_neg]
  have hc : K.add (castZ K (3 * -(Int.ofNat i - Int.ofNat n) + 0)) (K.neg (castZ K (3 * (Int.ofNat i - Int.ofNat n) + 1)))
      = K.neg (castZ K (6 * (Int.ofNat i - Int.ofNat n) + 1)) := by
    rw [← castZ_neg, ← castZ_neg, ← castZ_add]; exact congrArg (castZ K) (by lib_int)
  lib_lcz K [hc] [pw K q (C1 (Int.ofNat i - Int.ofNat n))]

include hP in
/-- **Classical (6t+1) identity, sum form.** J·φ(−q) = Z'₀·Σ(6t+1)q^{t(3t+1)/2}. -/
theorem cl6_core (n : Nat) (hn : r < n) : K.mul (Jn K q n) (thB' K q n) = K.mul (Zd K q D0 (n + n)) (S6 K q n) := by
  have hz1 : pw K q (tri (n + 1)) = K.zero := hP _ (Nat.lt_of_lt_of_le hn (Nat.le_of_succ_le_succ (LibJacobiDiag.tri_ge (n + 1))))
  have hd := dbl2 K q n
  rw [wB'_zero, wA'_eq K q n hz1] at hd
  have hs := cl6_split K (castZ K) q r hP n hn
  obtain ⟨n0, hn0⟩ : ∃ n0, n = n0 + 1 := match n, hn with | n0 + 1, _ => ⟨n0, rfl⟩
  have hV : n + n = (n0 + n0 + 1) + 1 := by rw [hn0]; lib_nat
  have z2 : zs K (fun m => K.mul (sg K m) (pw K q (D2 m))) (n + n) = K.zero := by
    rw [hV]
    apply zd2_zero K q (n0 + n0 + 1)
    apply hP
    show r < 3 * (n0 + n0 + 1 + 1 + 1) * (n0 + n0 + 1 + 1)
    have : r < n0 + n0 + 1 + 1 := Nat.lt_of_lt_of_le hn (by rw [← hV]; exact Nat.le_add_right n n)
    exact Nat.lt_of_lt_of_le this (Nat.le_mul_of_pos_left _ (Nat.mul_pos (by decide) (Nat.succ_pos _)))
  have z1 : zs K (fun m => K.mul (sg K m) (pw K q (D1 m))) (n + n) = Zd K q D0 (n + n) := zd1_eq K q (n + n)
  have z0 : zs K (fun m => K.mul (sg K m) (pw K q (D0 m))) (n + n) = Zd K q D0 (n + n) := rfl
  rw [z1, z2, z0] at hs
  have hT := T_diff2 K q n
  have e := hd.symm.trans hs
  have s0 : sg K (0 : Int) = (K.one : R) := rfl
  have s1 : sg K (1 : Int) = K.mul K.one (K.neg (K.one : R)) := rfl
  rw [s0, s1] at e
  generalize Jn K q n = J at *
  generalize thB' K q n = tb at *
  generalize thA' K q n = ta at *
  generalize Zd K q D0 (n + n) = Z0 at *
  generalize S6 K q n = S at *
  generalize zs K (fun t => K.mul (castZ K (3 * t + 0)) (pw K q (C0 t))) n = T0 at *
  generalize zs K (fun t => K.mul (castZ K (3 * t + 1)) (pw K q (C1 t))) n = T1 at *
  generalize zs K (fun t => K.mul (castZ K (3 * t + 2)) (pw K q (C2 t))) n = T2 at *
  lib_lcz K [e, hT] [K.neg K.one, K.neg Z0]

end Core

end LibCl6Core

#print axioms LibCl6Core.zd1_eq
#print axioms LibCl6Core.zd2_zero
#print axioms LibCl6Core.thA'_zero
#print axioms LibCl6Core.wB'_zero
#print axioms LibCl6Core.wA'_eq
#print axioms LibCl6Core.dbl2
#print axioms LibCl6Core.T_diff2
#print axioms LibCl6Core.cl6_core

#print axioms LibCl6Core.D1_neg
#print axioms LibCl6Core.D2_neg
#print axioms LibCl6Core.trN_negS
#print axioms LibCl6Core.C0_neg
