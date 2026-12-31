/-
  lib/QuintSplit.lean — T46 shared library (G1087j): the double theta sum as Σ over residues s of (t-sum)·(m-sum).

  P^e = 0 for e > r, r < n, ω : ℤ → R any weight:
    Σ_{|k|≤n} Σ_{|m|≤n} F k m = Σ_{s<3} (−1)^s · Z_s · Σ_{|t|≤n} ω(3t+s) P^{A_s t},      Z_s = Σ_{|m|≤2n} (−1)^m P^{B_s m}
  (QuintRegroup.regroup_j, ZSplit.zs_mod3, a shift m = m' + t, QuintTerm.fac0–2.) Lean 4 core only, proofs by hand, no axioms.
-/
import lib.QuintRegroup

namespace LibQuintSplit
open DetChain LibRing LibSum LibSemi LibInt LibZPow LibZSum LibZSplit LibQuintTerm LibQuintRegroup

variable {R : Type} (K : CRing R)

theorem sqN_ofNat (c : Nat) : sqN (Int.ofNat c) = c * c := rfl
theorem sqN_negOfNat : ∀ c : Nat, sqN (- Int.ofNat c) = c * c
  | 0 => rfl
  | _ + 1 => rfl

theorem shift_t (H : Int → R) (n : Nat) (hS : Supp K H n) (i : Nat) (hi : i ≤ n + n) :
    zs K H n = zs K (fun m => H (m + (Int.ofNat i - Int.ofNat n))) (n + n) := by
  cases Nat.lt_or_ge i n with
  | inl hlt =>
    obtain ⟨b, hb⟩ := LibMacMahon.exists_add (Nat.le_of_lt hlt)
    have hbn : b ≤ n := by rw [hb]; exact Nat.le_add_left b i
    obtain ⟨e, he⟩ := LibMacMahon.exists_add hbn
    have h := zs_shift_neg K H n b e hS
    rw [show n + (b + e) = n + n by rw [← he]] at h
    rw [← h]
    have hn' : Int.ofNat n = Int.ofNat i + Int.ofNat b := by rw [hb]; rfl
    unfold zs
    exact sum_ext (toSemi K) _ _ (fun x => congrArg H (by
      show Int.ofNat x - Int.ofNat (n + n) - Int.ofNat b = Int.ofNat x - Int.ofNat (n + n) + (Int.ofNat i - Int.ofNat n)
      rw [hn']; lib_int)) _
  | inr hge =>
    obtain ⟨a, ha⟩ := LibMacMahon.exists_add hge
    have han : a ≤ n := le_cancel n (by rw [← ha]; exact hi)
    obtain ⟨e, he⟩ := LibMacMahon.exists_add han
    have h := zs_shift_pos K H n a e hS
    rw [show n + (a + e) = n + n by rw [← he]] at h
    rw [← h]
    have hi' : Int.ofNat i = Int.ofNat n + Int.ofNat a := by rw [ha]; rfl
    unfold zs
    exact sum_ext (toSemi K) _ _ (fun x => congrArg H (by
      show Int.ofNat x - Int.ofNat (n + n) + Int.ofNat a = Int.ofNat x - Int.ofNat (n + n) + (Int.ofNat i - Int.ofNat n)
      rw [hi']; lib_int)) _

section Main
variable (om : Int → R) (P : R) (r : Nat) (hP : ∀ e, r < e → pw K P e = K.zero)

include hP in
theorem suppM' (n : Nat) (hn : r < n) (G : Int → Int) : Supp K (fun m => F K om P (G m) m) n := by
  intro i
  have h := suppM K om P r hP n hn
  constructor
  · apply F_zero K om P r hP
    have := (h (G (Int.ofNat (n + 1 + i))) i).1
    show r < sqN (G (Int.ofNat (n + 1 + i))) + 2 * ((n + 1 + i) * (n + 1 + i + 1))
    have h1 : n + 1 + i ≤ (n + 1 + i) * (n + 1 + i + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    exact Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hn (Nat.le_trans (Nat.le_succ n) (Nat.le_add_right _ i)))
      (Nat.le_trans h1 (Nat.le_trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos 1)) (Nat.le_add_left _ _)))
  · show F K om P (G (- Int.ofNat (n + 1 + i))) (- Int.ofNat (n + 1 + i)) = K.zero
    rw [show - Int.ofNat (n + 1 + i) = Int.negSucc (n + i) by rw [show n + 1 + i = (n + i) + 1 by lib_nat]; rfl]
    apply F_zero K om P r hP
    show r < sqN (G (Int.negSucc (n + i))) + 2 * ((n + i + 1) * (n + i))
    have h1 : n + i ≤ (n + i + 1) * (n + i) := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    exact Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hn (Nat.le_add_right n i))
      (Nat.le_trans h1 (Nat.le_trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos 1)) (Nat.le_add_left _ _)))

include hP in
theorem suppJ (n : Nat) (hn : r < n) : Supp K (fun j => zs K (fun m => F K om P (j - 2 * m) m) n) (3 * n) := by
  intro i
  constructor
  · show zs K (fun m => F K om P (Int.ofNat (3 * n + 1 + i) - 2 * m) m) n = K.zero
    unfold zs
    apply LibZSum.sum_zero_of K _ _
    intro i' hi'
    obtain ⟨e, he⟩ := LibMacMahon.exists_add (Nat.le_of_lt_succ hi')
    apply F_zero K om P r hP
    rw [show Int.ofNat (3 * n + 1 + i) - 2 * (Int.ofNat i' - Int.ofNat n) = Int.ofNat (n + 1 + i + 2 * e) by
      have he' : Int.ofNat (n + n) = Int.ofNat i' + Int.ofNat e := by rw [he]; rfl
      show 3 * Int.ofNat n + 1 + Int.ofNat i - 2 * (Int.ofNat i' - Int.ofNat n) = Int.ofNat n + 1 + Int.ofNat i + 2 * Int.ofNat e
      have : Int.ofNat i' = Int.ofNat n + Int.ofNat n - Int.ofNat e := by
        rw [show Int.ofNat n + Int.ofNat n = Int.ofNat (n + n) from rfl, he']; lib_int
      rw [this]; lib_int, sqN_ofNat]
    have c1 : n + 1 ≤ n + 1 + i + 2 * e := Nat.le_trans (Nat.le_add_right _ i) (Nat.le_add_right _ _)
    exact Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_succ_self r) (Nat.succ_le_succ (Nat.le_of_lt hn)))
      (Nat.le_trans c1 (Nat.le_trans (le_sq' _) (Nat.le_add_right _ _)))
  · show zs K (fun m => F K om P (- Int.ofNat (3 * n + 1 + i) - 2 * m) m) n = K.zero
    unfold zs
    apply LibZSum.sum_zero_of K _ _
    intro i' _
    apply F_zero K om P r hP
    rw [show - Int.ofNat (3 * n + 1 + i) - 2 * (Int.ofNat i' - Int.ofNat n) = - Int.ofNat (n + 1 + i + 2 * i') by
      show -(3 * Int.ofNat n + 1 + Int.ofNat i) - 2 * (Int.ofNat i' - Int.ofNat n) = -(Int.ofNat n + 1 + Int.ofNat i + 2 * Int.ofNat i'); lib_int,
      sqN_negOfNat]
    have c1 : n + 1 ≤ n + 1 + i + 2 * i' := Nat.le_trans (Nat.le_add_right _ i) (Nat.le_add_right _ _)
    exact Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_succ_self r) (Nat.succ_le_succ (Nat.le_of_lt hn)))
      (Nat.le_trans c1 (Nat.le_trans (le_sq' _) (Nat.le_add_right _ _)))


include hP in
/-- one residue class s -/
theorem part (s : Int) (A B : Int → Nat) (hAB : ∀ t m, sqN (t + s - 2 * m) + 2 * prN (m + t) = A t + B m) (n : Nat) (hn : r < n) :
    zs K (fun t => zs K (fun m => F K om P (3 * t + s - 2 * m) m) n) n
      = K.mul (sg K s) (K.mul (zs K (fun m => K.mul (sg K m) (pw K P (B m))) (n + n))
          (zs K (fun t => K.mul (om (3 * t + s)) (pw K P (A t))) n)) := by
  have inner : ∀ i, i < n + n + 1 →
      zs K (fun m => F K om P (3 * (Int.ofNat i - Int.ofNat n) + s - 2 * m) m) n
        = K.mul (K.mul (sg K s) (K.mul (om (3 * (Int.ofNat i - Int.ofNat n) + s)) (pw K P (A (Int.ofNat i - Int.ofNat n)))))
            (zs K (fun m => K.mul (sg K m) (pw K P (B m))) (n + n)) := by
    intro i hi
    rw [shift_t K _ n (suppM' K om P r hP n hn (fun m => 3 * (Int.ofNat i - Int.ofNat n) + s - 2 * m)) i (Nat.le_of_lt_succ hi)]
    unfold zs
    refine Eq.trans (sum_ext (toSemi K) _ _ (fun x => fac_gen K om P s A B hAB _ _) _) (mul_sum (toSemi K) _ _ _).symm
  unfold zs
  refine Eq.trans (sum_ext_mem (toSemi K) _ _ _ (fun i hi => inner i (LibBinom.mem_rng hi))) ?_
  refine Eq.trans ?_ (congrArg (K.mul (sg K s)) (mul_sum (toSemi K) _ _ _).symm)
  refine Eq.trans ?_ (mul_sum (toSemi K) _ _ _).symm
  exact sum_ext (toSemi K) _ _ (fun i => by
    show K.mul (K.mul (sg K s) (K.mul (om (3 * (Int.ofNat i - Int.ofNat n) + s)) (pw K P (A (Int.ofNat i - Int.ofNat n)))))
        (zs K (fun m => K.mul (sg K m) (pw K P (B m))) (n + n))
      = K.mul (sg K s) (K.mul (zs K (fun m => K.mul (sg K m) (pw K P (B m))) (n + n))
          (K.mul (om (3 * (Int.ofNat i - Int.ofNat n) + s)) (pw K P (A (Int.ofNat i - Int.ofNat n)))))
    generalize zs K (fun m => K.mul (sg K m) (pw K P (B m))) (n + n) = Z
    lib_ring) _

include hP in
/-- **The double theta sum, split by residues.** -/
theorem quint_split (n : Nat) (hn : r < n) :
    zs K (fun k => zs K (fun m => F K om P k m) n) n
      = K.add (K.add
          (K.mul (sg K 0) (K.mul (zs K (fun m => K.mul (sg K m) (pw K P (B0 m))) (n + n)) (zs K (fun t => K.mul (om (3 * t + 0)) (pw K P (A0 t))) n)))
          (K.mul (sg K 1) (K.mul (zs K (fun m => K.mul (sg K m) (pw K P (B1 m))) (n + n)) (zs K (fun t => K.mul (om (3 * t + 1)) (pw K P (A1 t))) n))))
          (K.mul (sg K 2) (K.mul (zs K (fun m => K.mul (sg K m) (pw K P (B2 m))) (n + n)) (zs K (fun t => K.mul (om (3 * t + 2)) (pw K P (A2 t))) n))) := by
  rw [regroup_j K om P r hP n hn, show n + (n + n) = 3 * n by lib_nat, zs_mod3 K _ n (suppJ K om P r hP n hn)]
  rw [← part K om P r hP 0 A0 B0 e0 n hn, ← part K om P r hP 1 A1 B1 e1 n hn, ← part K om P r hP 2 A2 B2 e2 n hn]
  have h0 : zs K (fun t => zs K (fun m => F K om P (3 * t - 2 * m) m) n) n
      = zs K (fun t => zs K (fun m => F K om P (3 * t + 0 - 2 * m) m) n) n := by
    unfold zs
    exact sum_ext (toSemi K) _ _ (fun i => sum_ext (toSemi K) _ _ (fun j => congrArg (fun x => F K om P x _) (by lib_int)) _) _
  rw [← h0]

end Main

end LibQuintSplit

#print axioms LibQuintSplit.shift_t
#print axioms LibQuintSplit.suppM'
#print axioms LibQuintSplit.suppJ
#print axioms LibQuintSplit.part
#print axioms LibQuintSplit.quint_split

#print axioms LibQuintSplit.sqN_ofNat
#print axioms LibQuintSplit.sqN_negOfNat
