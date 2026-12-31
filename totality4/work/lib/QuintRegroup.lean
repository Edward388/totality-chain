/-
  lib/QuintRegroup.lean — T46 shared library (G1087i): regrouping the double theta sum along j = k + 2m.

  T any commutative ring, P^e = 0 for e > r, r < n, F from QuintTerm:
    suppK, suppM      F(·, m) and F(k, ·) vanish outside [−n, n]
    inner_shift       Supp H n, |m| ≤ n ⇒ zs H n = zs (j ↦ H(j − 2m)) (3n)
    regroup_j         Σ_{|k|≤n} Σ_{|m|≤n} F k m = Σ_{|j|≤3n} Σ_{|m|≤n} F (j − 2m) m
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.QuintTerm
import lib.ZSplit

namespace LibQuintRegroup
open DetChain LibRing LibSum LibSemi LibInt LibZPow LibZSum LibZSplit LibQuintTerm

variable {R : Type} (K : CRing R)

theorem le_sq' (a : Nat) : a ≤ a * a := by
  cases a with
  | zero => exact Nat.le_refl 0
  | succ a => exact Nat.le_mul_of_pos_left (a + 1) (Nat.succ_pos a)

section Supp
variable (om : Int → R) (P : R) (r : Nat) (hP : ∀ e, r < e → pw K P e = K.zero)

include hP in
theorem F_zero (k m : Int) (h : r < sqN k + 2 * prN m) : F K om P k m = K.zero := by
  unfold F; rw [hP _ h]; lib_ring

include hP in
theorem suppK (n : Nat) (hn : r < n) (m : Int) : Supp K (fun k => F K om P k m) n := by
  intro i
  have big : r < (n + 1 + i) * (n + 1 + i) :=
    Nat.lt_of_lt_of_le hn (Nat.le_trans (Nat.le_trans (Nat.le_succ n) (Nat.le_add_right _ i)) (le_sq' _))
  constructor
  · exact F_zero K om P r hP _ _ (Nat.lt_of_lt_of_le big (Nat.le_add_right _ _))
  · show F K om P (- Int.ofNat (n + 1 + i)) m = K.zero
    rw [show - Int.ofNat (n + 1 + i) = Int.negSucc (n + i) by rw [show n + 1 + i = (n + i) + 1 by lib_nat]; rfl]
    apply F_zero K om P r hP
    show r < (n + i + 1) * (n + i + 1) + 2 * prN m
    rw [show n + i + 1 = n + 1 + i by lib_nat]
    exact Nat.lt_of_lt_of_le big (Nat.le_add_right _ _)

include hP in
theorem suppM (n : Nat) (hn : r < n) (k : Int) : Supp K (fun m => F K om P k m) n := by
  intro i
  constructor
  · apply F_zero K om P r hP
    show r < sqN k + 2 * ((n + 1 + i) * (n + 1 + i + 1))
    have h1 : n + 1 + i ≤ (n + 1 + i) * (n + 1 + i + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    exact Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hn (Nat.le_trans (Nat.le_succ n) (Nat.le_add_right _ i)))
      (Nat.le_trans h1 (Nat.le_trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos 1)) (Nat.le_add_left _ _)))
  · show F K om P k (- Int.ofNat (n + 1 + i)) = K.zero
    rw [show - Int.ofNat (n + 1 + i) = Int.negSucc (n + i) by rw [show n + 1 + i = (n + i) + 1 by lib_nat]; rfl]
    apply F_zero K om P r hP
    show r < sqN k + 2 * ((n + i + 1) * (n + i))
    have h1 : n + i ≤ (n + i + 1) * (n + i) := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    exact Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hn (Nat.le_add_right n i))
      (Nat.le_trans h1 (Nat.le_trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos 1)) (Nat.le_add_left _ _)))

end Supp

theorem le_cancel : ∀ (a : Nat) {x y : Nat}, a + x ≤ a + y → x ≤ y
  | 0, x, y, h => by rw [Nat.zero_add, Nat.zero_add] at h; exact h
  | a + 1, x, y, h => le_cancel a (Nat.le_of_succ_le_succ (by rw [Nat.succ_add, Nat.succ_add] at h; exact h))

theorem inner_shift (H : Int → R) (n : Nat) (hS : Supp K H n) (i : Nat) (hi : i ≤ n + n) :
    zs K H n = zs K (fun j => H (j - 2 * (Int.ofNat i - Int.ofNat n))) (n + (n + n)) := by
  cases Nat.lt_or_ge i n with
  | inl hlt =>
    obtain ⟨b, hb⟩ := LibMacMahon.exists_add (Nat.le_of_lt hlt)
    have hbn : b ≤ n := by rw [hb]; exact Nat.le_add_left b i
    obtain ⟨e, he⟩ := LibMacMahon.exists_add (Nat.add_le_add hbn hbn)
    have h := zs_shift_pos K H n (b + b) e hS
    rw [show n + ((b + b) + e) = n + (n + n) by rw [← he]] at h
    rw [← h]
    unfold zs
    have hn' : Int.ofNat n = Int.ofNat i + Int.ofNat b := by rw [hb]; rfl
    exact sum_ext (toSemi K) _ _ (fun x => congrArg H (by
      show Int.ofNat x - Int.ofNat (n + (n + n)) + (Int.ofNat b + Int.ofNat b) = Int.ofNat x - Int.ofNat (n + (n + n)) - 2 * (Int.ofNat i - Int.ofNat n)
      rw [hn']; lib_int)) _
  | inr hge =>
    obtain ⟨a, ha⟩ := LibMacMahon.exists_add hge
    have han : a ≤ n := by
      have : n + a ≤ n + n := by rw [← ha]; exact hi
      exact le_cancel n this
    obtain ⟨e, he⟩ := LibMacMahon.exists_add (Nat.add_le_add han han)
    have h := zs_shift_neg K H n (a + a) e hS
    rw [show n + ((a + a) + e) = n + (n + n) by rw [← he]] at h
    rw [← h]
    unfold zs
    have hi' : Int.ofNat i = Int.ofNat n + Int.ofNat a := by rw [ha]; rfl
    exact sum_ext (toSemi K) _ _ (fun x => congrArg H (by
      show Int.ofNat x - Int.ofNat (n + (n + n)) - (Int.ofNat a + Int.ofNat a) = Int.ofNat x - Int.ofNat (n + (n + n)) - 2 * (Int.ofNat i - Int.ofNat n)
      rw [hi']; lib_int)) _

section Regroup
variable (om : Int → R) (P : R) (r : Nat) (hP : ∀ e, r < e → pw K P e = K.zero)

include hP in
/-- **Regrouping along j = k + 2m.** -/
theorem regroup_j (n : Nat) (hn : r < n) :
    zs K (fun k => zs K (fun m => F K om P k m) n) n
      = zs K (fun j => zs K (fun m => F K om P (j - 2 * m) m) n) (n + (n + n)) := by
  rw [zs_swap K (fun k m => F K om P k m) n n]
  rw [← zs_swap K (fun m j => F K om P (j - 2 * m) m) n (n + (n + n))]
  unfold zs
  exact sum_ext_mem (toSemi K) _ _ _ (fun i hi =>
    inner_shift K (fun k => F K om P k (Int.ofNat i - Int.ofNat n)) n (suppK K om P r hP n hn _) i
      (Nat.le_of_lt_succ (LibBinom.mem_rng hi)))

end Regroup

end LibQuintRegroup

#print axioms LibQuintRegroup.suppK
#print axioms LibQuintRegroup.suppM
#print axioms LibQuintRegroup.inner_shift
#print axioms LibQuintRegroup.regroup_j

#print axioms LibQuintRegroup.le_sq'
#print axioms LibQuintRegroup.F_zero
#print axioms LibQuintRegroup.le_cancel
