/-
  lib/Lat27Split.lean — T46 shared library (G1093c): bounds for the 27a lattice regrouping.

    xbig_pos, xbig_neg, ybig_pos, ybig_neg   the boundary rows/columns of the window vanish in R[q]/(q^{r+1}) (r < n)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.Lat27Term
import lib.ZMod2

namespace LibLat27Split
open DetChain LibRing LibSum LibSemi LibInt LibZPow LibZSum LibZSplit LibZMod2 LibQuintTerm LibQuintRegroup LibQuintSplit LibCastZ LibIntLe LibLat27Term

theorem big_sq (r c : Nat) (h : r + 2 ≤ c) : r + 1 + (r + 1) ≤ c * c := by
  obtain ⟨e, he⟩ := LibMacMahon.exists_add h
  rw [he, show (r + 2 + e) * (r + 2 + e) = (r + 1 + (r + 1)) + (r * r + 2 * r + 2 + 2 * r * e + 4 * e + e * e) by lib_nat]
  exact Nat.le_add_right _ _

section B
variable (r : Nat)

theorem xbig_pos (n i : Nat) (hn : r < n) : Int.ofNat (r + 1 + (r + 1)) ≤ (3 * Int.ofNat (n + 1 + i) + 1) * (3 * Int.ofNat (n + 1 + i) + 1) := by
  rw [show (3 * Int.ofNat (n + 1 + i) + 1) * (3 * Int.ofNat (n + 1 + i) + 1) = Int.ofNat ((3 * (n + 1 + i) + 1) * (3 * (n + 1 + i) + 1)) from rfl]
  have h1 : r + 2 ≤ n + 1 := Nat.succ_le_succ hn
  have h2 : n + 1 ≤ 3 * (n + 1 + i) + 1 := by
    rw [show 3 * (n + 1 + i) + 1 = (n + 1) + (n + 1 + i + (n + 1 + i) + i + 1) by lib_nat]; exact Nat.le_add_right _ _
  exact ofNat_le_of (big_sq r _ (Nat.le_trans h1 h2))

theorem xbig_neg (n i : Nat) (hn : r < n) : Int.ofNat (r + 1 + (r + 1)) ≤ (3 * - Int.ofNat (n + 1 + i) + 1) * (3 * - Int.ofNat (n + 1 + i) + 1) := by
  rw [show (3 * - Int.ofNat (n + 1 + i) + 1) * (3 * - Int.ofNat (n + 1 + i) + 1) = Int.ofNat ((3 * (n + i) + 2) * (3 * (n + i) + 2)) by
    show _ = (3 * (Int.ofNat n + Int.ofNat i) + 2) * (3 * (Int.ofNat n + Int.ofNat i) + 2)
    show (3 * -(Int.ofNat n + 1 + Int.ofNat i) + 1) * (3 * -(Int.ofNat n + 1 + Int.ofNat i) + 1) = _; lib_int]
  exact ofNat_le_of (big_sq r _ (by
    show r + 2 ≤ 3 * (n + i) + 2
    exact Nat.add_le_add_right (Nat.le_trans (Nat.le_of_lt hn) (Nat.le_trans (Nat.le_add_right n i) (by
      rw [show 3 * (n + i) = (n + i) + (n + i + (n + i)) by lib_nat]; exact Nat.le_add_right _ _))) 2))

theorem ybig_pos (n i : Nat) (hn : r < n) : Int.ofNat (r + 1 + (r + 1)) ≤ 9 * Int.ofNat (2 * n + 1 + i) * Int.ofNat (2 * n + 1 + i) := by
  rw [show 9 * Int.ofNat (2 * n + 1 + i) * Int.ofNat (2 * n + 1 + i) = Int.ofNat ((3 * (2 * n + 1 + i)) * (3 * (2 * n + 1 + i))) by
    show _ = (3 * Int.ofNat (2 * n + 1 + i)) * (3 * Int.ofNat (2 * n + 1 + i)); lib_int]
  exact ofNat_le_of (big_sq r _ (by
    show r + 2 ≤ 3 * (2 * n + 1 + i)
    rw [show 3 * (2 * n + 1 + i) = (n + 1) + (5 * n + 2 + 3 * i) by lib_nat]
    exact Nat.le_trans (Nat.succ_le_succ hn) (Nat.le_add_right _ _)))

theorem ybig_neg (n i : Nat) (hn : r < n) : Int.ofNat (r + 1 + (r + 1)) ≤ 9 * - Int.ofNat (2 * n + 1 + i) * - Int.ofNat (2 * n + 1 + i) := by
  rw [show 9 * - Int.ofNat (2 * n + 1 + i) * - Int.ofNat (2 * n + 1 + i) = 9 * Int.ofNat (2 * n + 1 + i) * Int.ofNat (2 * n + 1 + i) by lib_int]
  exact ybig_pos r n i hn

end B

section Inner
variable {R : Type} (K : CRing R) (q : R)

theorem even_inner_zero (n : Nat) : zs K (fun v => K.mul (castZ K (3 * v)) (pw K q (27 * sqN v))) n = K.zero := by
  let g : Int → R := fun v => K.mul (castZ K (3 * v)) (pw K q (27 * sqN v))
  rw [zs_halves K _ n, LibQBinom.sum_head K _ n]
  show K.add (K.add (g (Int.ofNat 0)) (sum (toSemi K) (fun i => g (Int.ofNat (i + 1))) (rng n))) (sum (toSemi K) (fun i => g (- Int.ofNat (i + 1))) (rng n)) = K.zero
  have g0 : g (Int.ofNat 0) = K.zero := by show K.mul (castZ K (3 * 0)) _ = K.zero; show K.mul K.zero _ = K.zero; lib_ring
  rw [g0, sum_ext (toSemi K) (fun i => g (- Int.ofNat (i + 1))) (fun i => K.neg (g (Int.ofNat (i + 1)))) (fun i => by
      show K.mul (castZ K (3 * - Int.ofNat (i + 1))) (pw K q (27 * sqN (- Int.ofNat (i + 1))))
        = K.neg (K.mul (castZ K (3 * Int.ofNat (i + 1))) (pw K q (27 * sqN (Int.ofNat (i + 1)))))
      rw [show 3 * - Int.ofNat (i + 1) = - (3 * Int.ofNat (i + 1)) by lib_int, castZ_neg, LibQuintW.sqN_negS]; lib_ring) _, sum_neg K]
  lib_ring

def psi27 (n : Nat) : R := sum (toSemi K) (fun i => pw K q (27 * prN (Int.ofNat i))) (rng n)

theorem odd_inner (n : Nat) (hz : pw K q (27 * prN (Int.ofNat n)) = K.zero) (s : Int) :
    zs K (fun v => K.mul (castZ K (3 * s + 3 * v + 1)) (pw K q (27 * prN v))) n = K.mul (castZ K (6 * s - 1)) (psi27 K q n) := by
  let g : Int → R := fun v => K.mul (castZ K (3 * s + 3 * v + 1)) (pw K q (27 * prN v))
  rw [zs_halves K _ n, sum_rng_succ (toSemi K) _ n]
  show K.add (K.add (sum (toSemi K) (fun i => g (Int.ofNat i)) (rng n)) (g (Int.ofNat n))) (sum (toSemi K) (fun i => g (- Int.ofNat (i + 1))) (rng n)) = _
  have gn : g (Int.ofNat n) = K.zero := by show K.mul _ (pw K q (27 * prN (Int.ofNat n))) = K.zero; rw [hz]; lib_ring
  rw [gn, show ∀ a b : R, K.add (K.add a K.zero) b = K.add a b from fun a b => by lib_ring]
  unfold psi27
  refine Eq.trans (sum_add (toSemi K) _ _ _).symm (Eq.trans (sum_ext (toSemi K) _ _ (fun i => ?_) _) (mul_sum (toSemi K) _ _ _).symm)
  show K.add (K.mul (castZ K (3 * s + 3 * Int.ofNat i + 1)) (pw K q (27 * prN (Int.ofNat i))))
      (K.mul (castZ K (3 * s + 3 * - Int.ofNat (i + 1) + 1)) (pw K q (27 * prN (- Int.ofNat (i + 1)))))
    = K.mul (castZ K (6 * s - 1)) (pw K q (27 * prN (Int.ofNat i)))
  rw [LibQuintW.prN_negS]
  have hc : K.add (castZ K (3 * s + 3 * Int.ofNat i + 1)) (castZ K (3 * s + 3 * - Int.ofNat (i + 1) + 1)) = castZ K (6 * s - 1) := by
    rw [← castZ_add]; exact congrArg (castZ K) (by lib_int)
  lib_lcz K [hc] [pw K q (27 * prN (Int.ofNat i))]

end Inner

section Main
variable {R : Type} (K : CRing R) (q : R) (r : Nat) (hP : ∀ e, r < e → pw K q e = K.zero)

include hP in
theorem suppS (n : Nat) (hn : r < n) (w : Int) : Supp K (fun s => L27 K q s w) n := fun i =>
  ⟨L27_zero_x K q r hP _ _ (xbig_pos r n i hn), L27_zero_x K q r hP _ _ (xbig_neg r n i hn)⟩

include hP in
theorem suppW (n : Nat) (hn : r < n) : Supp K (fun w => zs K (fun s => L27 K q s w) n) (2 * n) := fun i =>
  ⟨by
    show zs K (fun s => L27 K q s (Int.ofNat (2 * n + 1 + i))) n = K.zero
    unfold zs; exact LibZSum.sum_zero_of K _ _ (fun j _ => L27_zero_y K q r hP _ _ (ybig_pos r n i hn)),
   by
    show zs K (fun s => L27 K q s (- Int.ofNat (2 * n + 1 + i))) n = K.zero
    unfold zs; exact LibZSum.sum_zero_of K _ _ (fun j _ => L27_zero_y K q r hP _ _ (ybig_neg r n i hn))⟩

def A1w (n : Nat) : R := zs K (fun s => K.mul (castZ K (3 * s + 1)) (pw K q (sqN (3 * s + 1)))) (n + n)
def th27 (n : Nat) : R := zs K (fun v => pw K q (27 * sqN v)) n
def S6m (n : Nat) : R := zs K (fun s => K.mul (castZ K (6 * s - 1)) (pw K q (od27 s))) (n + n)

include hP in
theorem even_part (n : Nat) (hn : r < n) :
    zs K (fun v => zs K (fun s => L27 K q s (2 * v)) n) n = K.mul (A1w K q n) (th27 K q n) := by
  have inner : ∀ i, i < n + n + 1 → zs K (fun s => L27 K q s (2 * (Int.ofNat i - Int.ofNat n))) n
      = K.add (K.mul (A1w K q n) (pw K q (27 * sqN (Int.ofNat i - Int.ofNat n))))
          (K.mul (zs K (fun s => pw K q (sqN (3 * s + 1))) (n + n)) (K.mul (castZ K (3 * (Int.ofNat i - Int.ofNat n))) (pw K q (27 * sqN (Int.ofNat i - Int.ofNat n))))) := by
    intro i hi
    rw [shift_t K _ n (suppS K q r hP n hn _) i (Nat.le_of_lt_succ hi)]
    unfold A1w zs
    refine Eq.trans (sum_ext (toSemi K) _ _ (fun x => ?_) _)
      (Eq.trans (sum_add (toSemi K) _ _ _) (congr (congrArg K.add (sum_mul (toSemi K) _ _ _).symm) (sum_mul (toSemi K) _ _ _).symm))
    show L27 K q (Int.ofNat x - Int.ofNat (n + n) + (Int.ofNat i - Int.ofNat n)) (2 * (Int.ofNat i - Int.ofNat n)) = _
    rw [L27_even]
    show _ = K.add (K.mul (K.mul (castZ K (3 * (Int.ofNat x - Int.ofNat (n + n)) + 1)) (pw K q (sqN (3 * (Int.ofNat x - Int.ofNat (n + n)) + 1)))) (pw K q (27 * sqN (Int.ofNat i - Int.ofNat n))))
      (K.mul (pw K q (sqN (3 * (Int.ofNat x - Int.ofNat (n + n)) + 1))) (K.mul (castZ K (3 * (Int.ofNat i - Int.ofNat n))) (pw K q (27 * sqN (Int.ofNat i - Int.ofNat n)))))
    lib_ring
  have hz := even_inner_zero K q n
  unfold th27
  unfold zs at inner hz ⊢
  refine Eq.trans (sum_ext_mem (toSemi K) _ _ _ (fun i hi => inner i (LibBinom.mem_rng hi))) ?_
  refine Eq.trans (sum_add (toSemi K) _ _ _) ?_
  rw [show sum (toSemi K) (fun i => K.mul (A1w K q n) (pw K q (27 * sqN (Int.ofNat i - Int.ofNat n)))) (rng (n + n + 1))
      = K.mul (A1w K q n) (sum (toSemi K) (fun i => pw K q (27 * sqN (Int.ofNat i - Int.ofNat n))) (rng (n + n + 1))) from (mul_sum (toSemi K) _ _ _).symm]
  show K.add (K.mul (A1w K q n) (sum (toSemi K) (fun i => pw K q (27 * sqN (Int.ofNat i - Int.ofNat n))) (rng (n + n + 1))))
      (sum (toSemi K) (fun i => K.mul (sum (toSemi K) (fun j => pw K q (sqN (3 * (Int.ofNat j - Int.ofNat (n + n)) + 1))) (rng (n + n + (n + n) + 1)))
        (K.mul (castZ K (3 * (Int.ofNat i - Int.ofNat n))) (pw K q (27 * sqN (Int.ofNat i - Int.ofNat n))))) (rng (n + n + 1)))
    = K.mul (A1w K q n) (sum (toSemi K) (fun i => pw K q (27 * sqN (Int.ofNat i - Int.ofNat n))) (rng (n + n + 1)))
  have h2 : sum (toSemi K) (fun i => K.mul (sum (toSemi K) (fun j => pw K q (sqN (3 * (Int.ofNat j - Int.ofNat (n + n)) + 1))) (rng (n + n + (n + n) + 1)))
        (K.mul (castZ K (3 * (Int.ofNat i - Int.ofNat n))) (pw K q (27 * sqN (Int.ofNat i - Int.ofNat n))))) (rng (n + n + 1)) = K.zero :=
    (mul_sum (toSemi K) _ _ _).symm.trans ((congrArg _ hz).trans (by show K.mul _ K.zero = K.zero; lib_ring))
  rw [h2]
  lib_ring

end Main

end LibLat27Split

#print axioms LibLat27Split.xbig_pos
#print axioms LibLat27Split.xbig_neg
#print axioms LibLat27Split.ybig_neg
#print axioms LibLat27Split.even_inner_zero
#print axioms LibLat27Split.odd_inner
#print axioms LibLat27Split.suppW
#print axioms LibLat27Split.even_part

#print axioms LibLat27Split.big_sq
#print axioms LibLat27Split.ybig_pos
#print axioms LibLat27Split.suppS
