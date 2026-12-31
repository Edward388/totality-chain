/-
  lib/Cl6Split.lean — T46 shared library (G1092b): the double sum Σ G(k,m) split by residues.

  q^e = 0 for e > r, r < n, ω any weight:
    cl6_split   Σ_{|k|,|m|≤n} (−1)^{k+m} ω(k+2m) q^{k(k−1)/2+m²} = Σ_{s<3} (−1)^s · Z'_s · Σ_{|t|≤n} ω(3t+s) q^{C_s t},
                Z'_s = Σ_{|m|≤2n} (−1)^m q^{D_s m}
  (QuintRegroup.inner_shift, ZSplit.zs_mod3, QuintSplit.shift_t, Cl6Term.gfac_gen.) Lean 4 core only, proofs by hand, no axioms.
-/
import lib.Cl6Term

namespace LibCl6Split
open DetChain LibRing LibSum LibSemi LibInt LibZPow LibZSum LibZSplit LibQuintTerm LibQuintRegroup LibQuintSplit LibCl6Term

variable {R : Type} (K : CRing R) (om : Int → R) (q : R) (r : Nat) (hP : ∀ e, r < e → pw K q e = K.zero)

include hP in
theorem regroup2 (n : Nat) (hn : r < n) :
    zs K (fun k => zs K (fun m => G K om q k m) n) n = zs K (fun j => zs K (fun m => G K om q (j - 2 * m) m) n) (n + (n + n)) := by
  rw [zs_swap K (fun k m => G K om q k m) n n]
  rw [← zs_swap K (fun m j => G K om q (j - 2 * m) m) n (n + (n + n))]
  unfold zs
  exact sum_ext_mem (toSemi K) _ _ _ (fun i hi =>
    inner_shift K (fun k => G K om q k (Int.ofNat i - Int.ofNat n)) n (suppK2 K om q r hP n hn _) i (Nat.le_of_lt_succ (LibBinom.mem_rng hi)))

include hP in
theorem part2 (s : Int) (A B : Int → Nat) (hAB : ∀ t m, trN (t + s - 2 * m) + sqN (m + t) = A t + B m) (n : Nat) (hn : r < n) :
    zs K (fun t => zs K (fun m => G K om q (3 * t + s - 2 * m) m) n) n
      = K.mul (sg K s) (K.mul (zs K (fun m => K.mul (sg K m) (pw K q (B m))) (n + n)) (zs K (fun t => K.mul (om (3 * t + s)) (pw K q (A t))) n)) := by
  have inner : ∀ i, i < n + n + 1 →
      zs K (fun m => G K om q (3 * (Int.ofNat i - Int.ofNat n) + s - 2 * m) m) n
        = K.mul (K.mul (sg K s) (K.mul (om (3 * (Int.ofNat i - Int.ofNat n) + s)) (pw K q (A (Int.ofNat i - Int.ofNat n)))))
            (zs K (fun m => K.mul (sg K m) (pw K q (B m))) (n + n)) := by
    intro i hi
    rw [shift_t K _ n (suppM2 K om q r hP n hn (fun m => 3 * (Int.ofNat i - Int.ofNat n) + s - 2 * m)) i (Nat.le_of_lt_succ hi)]
    unfold zs
    refine Eq.trans (sum_ext (toSemi K) _ _ (fun x => gfac_gen K om q s A B hAB _ _) _) (mul_sum (toSemi K) _ _ _).symm
  unfold zs
  refine Eq.trans (sum_ext_mem (toSemi K) _ _ _ (fun i hi => inner i (LibBinom.mem_rng hi))) ?_
  refine Eq.trans ?_ (congrArg (K.mul (sg K s)) (mul_sum (toSemi K) _ _ _).symm)
  refine Eq.trans ?_ (mul_sum (toSemi K) _ _ _).symm
  exact sum_ext (toSemi K) _ _ (fun i => by
    show K.mul (K.mul (sg K s) (K.mul (om (3 * (Int.ofNat i - Int.ofNat n) + s)) (pw K q (A (Int.ofNat i - Int.ofNat n)))))
        (zs K (fun m => K.mul (sg K m) (pw K q (B m))) (n + n))
      = K.mul (sg K s) (K.mul (zs K (fun m => K.mul (sg K m) (pw K q (B m))) (n + n))
          (K.mul (om (3 * (Int.ofNat i - Int.ofNat n) + s)) (pw K q (A (Int.ofNat i - Int.ofNat n)))))
    generalize zs K (fun m => K.mul (sg K m) (pw K q (B m))) (n + n) = Z
    lib_ring) _

include hP in
/-- **The classical double sum, split by residues.** -/
theorem cl6_split (n : Nat) (hn : r < n) :
    zs K (fun k => zs K (fun m => G K om q k m) n) n
      = K.add (K.add
          (K.mul (sg K 0) (K.mul (zs K (fun m => K.mul (sg K m) (pw K q (D0 m))) (n + n)) (zs K (fun t => K.mul (om (3 * t + 0)) (pw K q (C0 t))) n)))
          (K.mul (sg K 1) (K.mul (zs K (fun m => K.mul (sg K m) (pw K q (D1 m))) (n + n)) (zs K (fun t => K.mul (om (3 * t + 1)) (pw K q (C1 t))) n))))
          (K.mul (sg K 2) (K.mul (zs K (fun m => K.mul (sg K m) (pw K q (D2 m))) (n + n)) (zs K (fun t => K.mul (om (3 * t + 2)) (pw K q (C2 t))) n))) := by
  rw [regroup2 K om q r hP n hn, show n + (n + n) = 3 * n by lib_nat, zs_mod3 K _ n (suppJ2 K om q r hP n hn)]
  rw [← part2 K om q r hP 0 C0 D0 f0 n hn, ← part2 K om q r hP 1 C1 D1 f1 n hn, ← part2 K om q r hP 2 C2 D2 f2 n hn]
  have h0 : zs K (fun t => zs K (fun m => G K om q (3 * t - 2 * m) m) n) n
      = zs K (fun t => zs K (fun m => G K om q (3 * t + 0 - 2 * m) m) n) n := by
    unfold zs
    exact sum_ext (toSemi K) _ _ (fun i => sum_ext (toSemi K) _ _ (fun j => congrArg (fun x => G K om q x _) (by lib_int)) _) _
  rw [← h0]

end LibCl6Split

#print axioms LibCl6Split.regroup2
#print axioms LibCl6Split.cl6_split

#print axioms LibCl6Split.part2
