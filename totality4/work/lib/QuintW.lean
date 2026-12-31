/-
  lib/QuintW.lean — T46 shared library (G1087l): the weighted single theta sums and the weighted double sum.

  Any commutative ring, P with P^e = 0 for large e:
    thA n = Σ_{|k|≤n} (−1)ᵏ P^{k²},  wA n = Σ_{|k|≤n} k (−1)ᵏ P^{k²},
    thB n = Σ_{|m|≤n} (−1)^m P^{2m(m+1)},  wB n = Σ_{|m|≤n} 2m (−1)^m P^{2m(m+1)},
    Bj n = Σ_{i<n} (−1)ⁱ (i + (i+1)) P^{2i(i+1)}
    wA_zero      wA n = 0                                  (k ↔ −k, through the halves)
    thB_zero     thB n = 0      if P^{2n(n+1)} = 0         (m ↔ −m−1)
    wB_eq        wB n = Bj n + Bj n   if P^{2n(n+1)} = 0
    dbl_eq       Σ_{|k|,|m|≤n} (−1)^{k+m}(k+2m) P^{k²+2m(m+1)} = wA·thB + thA·wB
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.QuintZ
import lib.CastZ

namespace LibQuintW
open DetChain LibRing LibSum LibSemi LibInt LibZPow LibZSum LibZSplit LibQuintTerm LibQBinom LibCastZ

variable {R : Type} (K : CRing R) (P : R)

def thA (n : Nat) : R := zs K (fun k => K.mul (sg K k) (pw K P (sqN k))) n
def wA (n : Nat) : R := zs K (fun k => K.mul (castZ K k) (K.mul (sg K k) (pw K P (sqN k)))) n
def thB (n : Nat) : R := zs K (fun m => K.mul (sg K m) (pw K P (2 * prN m))) n
def wB (n : Nat) : R := zs K (fun m => K.mul (castZ K (2 * m)) (K.mul (sg K m) (pw K P (2 * prN m)))) n
def Bj (n : Nat) : R := sum (toSemi K) (fun i => K.mul (pw K (K.neg K.one) i) (K.mul (K.add (castN K i) (castN K (i + 1))) (pw K P (2 * prN (Int.ofNat i))))) (rng n)

theorem sg_negS (i : Nat) : sg K (- Int.ofNat (i + 1)) = K.neg (sg K (Int.ofNat i) : R) := by
  rw [sg_neg]
  show pw K (K.neg K.one) (i + 1) = K.neg (pw K (K.neg K.one) i)
  show K.mul (pw K (K.neg K.one) i) (K.neg K.one) = _
  lib_ring

theorem sqN_negS (i : Nat) : sqN (- Int.ofNat (i + 1)) = sqN (Int.ofNat (i + 1)) := rfl
theorem prN_negS (i : Nat) : prN (- Int.ofNat (i + 1)) = prN (Int.ofNat i) := by
  show (i + 1) * i = i * (i + 1)
  exact Nat.mul_comm _ _

theorem castZ_negS (i : Nat) : castZ K (- Int.ofNat (i + 1)) = K.neg (castZ K (Int.ofNat (i + 1)) : R) := rfl

theorem wA_zero (n : Nat) : wA K P n = K.zero := by
  let g : Int → R := fun k => K.mul (castZ K k) (K.mul (sg K k) (pw K P (sqN k)))
  have hneg : sum (toSemi K) (fun i => g (- Int.ofNat (i + 1))) (rng n) = K.neg (sum (toSemi K) (fun i => g (Int.ofNat (i + 1))) (rng n)) := by
    rw [← sum_neg K]
    exact sum_ext (toSemi K) _ _ (fun i => by
      show K.mul (castZ K (- Int.ofNat (i + 1))) (K.mul (sg K (- Int.ofNat (i + 1))) (pw K P (sqN (- Int.ofNat (i + 1)))))
        = K.neg (K.mul (castZ K (Int.ofNat (i + 1))) (K.mul (sg K (Int.ofNat (i + 1))) (pw K P (sqN (Int.ofNat (i + 1))))))
      rw [castZ_negS, sg_neg, sqN_negS]; lib_ring) _
  have hpos : sum (toSemi K) (fun i => g (Int.ofNat i)) (rng (n + 1)) = K.add (g (Int.ofNat 0)) (sum (toSemi K) (fun i => g (Int.ofNat (i + 1))) (rng n)) :=
    sum_head K _ n
  have g0 : g (Int.ofNat 0) = K.zero := by show K.mul K.zero _ = K.zero; lib_ring
  unfold wA
  rw [zs_halves K _ n]
  show K.add (sum (toSemi K) (fun i => g (Int.ofNat i)) (rng (n + 1))) (sum (toSemi K) (fun i => g (- Int.ofNat (i + 1))) (rng n)) = K.zero
  rw [hpos, hneg, g0]
  lib_ring

theorem thB_zero (n : Nat) (hz : pw K P (2 * prN (Int.ofNat n)) = K.zero) : thB K P n = K.zero := by
  let g : Int → R := fun m => K.mul (sg K m) (pw K P (2 * prN m))
  have hneg : sum (toSemi K) (fun i => g (- Int.ofNat (i + 1))) (rng n) = K.neg (sum (toSemi K) (fun i => g (Int.ofNat i)) (rng n)) := by
    rw [← sum_neg K]
    exact sum_ext (toSemi K) _ _ (fun i => by
      show K.mul (sg K (- Int.ofNat (i + 1))) (pw K P (2 * prN (- Int.ofNat (i + 1)))) = K.neg (K.mul (sg K (Int.ofNat i)) (pw K P (2 * prN (Int.ofNat i))))
      rw [sg_negS, prN_negS]; lib_ring) _
  have gn : g (Int.ofNat n) = K.zero := by show K.mul _ (pw K P (2 * prN (Int.ofNat n))) = K.zero; rw [hz]; lib_ring
  unfold thB
  rw [zs_halves K _ n]
  show K.add (sum (toSemi K) (fun i => g (Int.ofNat i)) (rng (n + 1))) (sum (toSemi K) (fun i => g (- Int.ofNat (i + 1))) (rng n)) = K.zero
  rw [sum_rng_succ (toSemi K) _ n, hneg]
  show K.add (K.add (sum (toSemi K) (fun i => g (Int.ofNat i)) (rng n)) (g (Int.ofNat n))) _ = _
  rw [gn]
  lib_ring

theorem wB_eq (n : Nat) (hz : pw K P (2 * prN (Int.ofNat n)) = K.zero) : wB K P n = K.add (Bj K P n) (Bj K P n) := by
  let g : Int → R := fun m => K.mul (castZ K (2 * m)) (K.mul (sg K m) (pw K P (2 * prN m)))
  have gn : g (Int.ofNat n) = K.zero := by show K.mul _ (K.mul _ (pw K P (2 * prN (Int.ofNat n)))) = K.zero; rw [hz]; lib_ring
  unfold wB
  rw [zs_halves K _ n]
  show K.add (sum (toSemi K) (fun i => g (Int.ofNat i)) (rng (n + 1))) (sum (toSemi K) (fun i => g (- Int.ofNat (i + 1))) (rng n)) = _
  rw [sum_rng_succ (toSemi K) _ n, gn]
  unfold Bj
  show K.add (K.add (sum (toSemi K) (fun i => g (Int.ofNat i)) (rng n)) K.zero) (sum (toSemi K) (fun i => g (- Int.ofNat (i + 1))) (rng n)) = _
  rw [show K.add (sum (toSemi K) (fun i => g (Int.ofNat i)) (rng n)) K.zero = sum (toSemi K) (fun i => g (Int.ofNat i)) (rng n) by lib_ring]
  refine Eq.trans (sum_add (toSemi K) (fun i => g (Int.ofNat i)) (fun i => g (- Int.ofNat (i + 1))) (rng n)).symm ?_
  refine Eq.trans ?_ (sum_add (toSemi K) _ _ _)
  refine sum_ext (toSemi K) _ _ (fun i => ?_) _
  show K.add (K.mul (castZ K (2 * Int.ofNat i)) (K.mul (sg K (Int.ofNat i)) (pw K P (2 * prN (Int.ofNat i)))))
      (K.mul (castZ K (2 * - Int.ofNat (i + 1))) (K.mul (sg K (- Int.ofNat (i + 1))) (pw K P (2 * prN (- Int.ofNat (i + 1)))))) = _
  rw [castZ_mul, castZ_mul, sg_negS, prN_negS]
  show K.add (K.mul (K.mul (K.add K.one (K.add K.one K.zero)) (castN K i)) (K.mul (pw K (K.neg K.one) i) (pw K P (2 * prN (Int.ofNat i)))))
      (K.mul (K.mul (K.add K.one (K.add K.one K.zero)) (K.neg (K.add K.one (castN K i)))) (K.mul (K.neg (pw K (K.neg K.one) i)) (pw K P (2 * prN (Int.ofNat i)))))
    = K.add (K.mul (pw K (K.neg K.one) i) (K.mul (K.add (castN K i) (K.add K.one (castN K i))) (pw K P (2 * prN (Int.ofNat i)))))
        (K.mul (pw K (K.neg K.one) i) (K.mul (K.add (castN K i) (K.add K.one (castN K i))) (pw K P (2 * prN (Int.ofNat i)))))
  lib_ring

theorem dbl_eq (n : Nat) :
    zs K (fun k => zs K (fun m => F K (castZ K) P k m) n) n = K.add (K.mul (wA K P n) (thB K P n)) (K.mul (thA K P n) (wB K P n)) := by
  let a : Int → R := fun k => K.mul (castZ K k) (K.mul (sg K k) (pw K P (sqN k)))
  let b : Int → R := fun m => K.mul (sg K m) (pw K P (2 * prN m))
  let c : Int → R := fun k => K.mul (sg K k) (pw K P (sqN k))
  let d : Int → R := fun m => K.mul (castZ K (2 * m)) (K.mul (sg K m) (pw K P (2 * prN m)))
  have pt : ∀ k m, F K (castZ K) P k m = K.add (K.mul (a k) (b m)) (K.mul (c k) (d m)) := fun k m => by
    show K.mul (K.mul (sg K k) (sg K m)) (K.mul (castZ K (k + 2 * m)) (pw K P (sqN k + 2 * prN m))) = _
    rw [castZ_add, LibLucasDbl.pw_add' K P (sqN k) (2 * prN m)]
    show _ = K.add (K.mul (K.mul (castZ K k) (K.mul (sg K k) (pw K P (sqN k)))) (K.mul (sg K m) (pw K P (2 * prN m))))
      (K.mul (K.mul (sg K k) (pw K P (sqN k))) (K.mul (castZ K (2 * m)) (K.mul (sg K m) (pw K P (2 * prN m)))))
    lib_ring
  unfold wA thB thA wB zs
  refine Eq.trans (sum_ext (toSemi K) _ _ (fun i => sum_ext (toSemi K) _ _ (fun j => pt _ _) _) _) ?_
  refine Eq.trans (sum_ext (toSemi K) _ _ (fun i => sum_add (toSemi K) _ _ _) _) ?_
  refine Eq.trans (sum_add (toSemi K) _ _ _) ?_
  exact congr (congrArg K.add (sum_mul_sum (toSemi K) _ _ _ _).symm) (sum_mul_sum (toSemi K) _ _ _ _).symm

end LibQuintW

#print axioms LibQuintW.wA_zero
#print axioms LibQuintW.thB_zero
#print axioms LibQuintW.wB_eq
#print axioms LibQuintW.dbl_eq

#print axioms LibQuintW.sg_negS
#print axioms LibQuintW.sqN_negS
#print axioms LibQuintW.prN_negS
#print axioms LibQuintW.castZ_negS
