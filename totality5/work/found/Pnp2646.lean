/-
  T330 piece 2646. found/Pnp2646 -- H67 path (i), piece K6d-3: a constant-factor count from threshold answers.
  Let ans m be the answer at threshold 2^m (Pnp2644.thr_word gives such answers): true when 2^m 2^c <= K, false when
  K 2^c <= 2^m (anything in between). With c >= 1 and K 2^c <= 2^M, the number H of true answers below M satisfies
      K < 2^H 2^c   and   (K >= 1)  2^H <= 2 K 2^c   (approx_thr),
  so 2^H is a 2^(c+1)-approximation of K, read off from M answers by counting.
    * cntB, cntB_le, all_true, pre_true, suf_false, pow2_le, approx_lo, approx_hi.
  CIC dependence: none.
-/
import found.Pnp2645
namespace Found.Pnp2646
set_option autoImplicit false
open Found.Pnp9 (pow2)

/-- The number of true answers below M. -/
def cntB (ans : Nat -> Bool) : Nat -> Nat
  | 0 => 0
  | M + 1 => cntB ans M + cond (ans M) 1 0

theorem cntB_le (ans : Nat -> Bool) : forall M, cntB ans M ≤ M
  | 0 => Nat.le_refl 0
  | M + 1 => by
    show cntB ans M + cond (ans M) 1 0 ≤ M + 1
    cases ans M
    · exact Nat.le_succ_of_le (cntB_le ans M)
    · exact Nat.succ_le_succ (cntB_le ans M)

theorem all_true (ans : Nat -> Bool) : forall M, (forall m, m < M -> ans m = true) -> cntB ans M = M
  | 0, _ => rfl
  | M + 1, h => by
    show cntB ans M + cond (ans M) 1 0 = M + 1
    rw [all_true ans M (fun m hm => h m (Nat.lt_succ_of_lt hm)), h M (Nat.lt_succ_self M)]
    rfl

theorem pre_true (ans : Nat -> Bool) (j : Nat) (h : forall m, m ≤ j -> ans m = true) :
    forall M, j < M -> j + 1 ≤ cntB ans M
  | 0, hj => absurd hj (Nat.not_lt_zero j)
  | M + 1, hj => by
    show j + 1 ≤ cntB ans M + cond (ans M) 1 0
    cases Found.Pnp2558.le_cases j M (Nat.le_of_lt_succ hj) with
    | inl e =>
      rw [<- e, h j (Nat.le_refl j), all_true ans j (fun m hm => h m (Nat.le_of_lt hm))]
      exact Nat.le_refl _
    | inr hl => exact Nat.le_trans (pre_true ans j h M hl) (Nat.le_add_right _ _)

theorem suf_false (ans : Nat -> Bool) (j : Nat) (h : forall m, j ≤ m -> ans m = false) :
    forall M, cntB ans M ≤ j
  | 0 => Nat.zero_le j
  | M + 1 => by
    show cntB ans M + cond (ans M) 1 0 ≤ j
    cases Found.Pnp2559.lt_or_ge' M j with
    | inl hl =>
      exact Nat.le_trans (Nat.add_le_add_right (cntB_le ans M) _)
        (by cases ans M; exact Nat.le_of_lt hl; exact hl)
    | inr hg => rw [h M hg]; exact suf_false ans j h M

theorem pow2_le : forall (m j : Nat), m ≤ j -> pow2 m ≤ pow2 j
  | m, 0, h => by cases h; exact Nat.le_refl _
  | m, j + 1, h => by
    cases Found.Pnp2558.le_cases m (j + 1) h with
    | inl e => rw [e]; exact Nat.le_refl _
    | inr hl =>
      show pow2 m ≤ pow2 j + pow2 j
      exact Nat.le_trans (pow2_le m j (Nat.le_of_lt_succ hl)) (Nat.le_add_right _ _)

/-- **K < 2^H 2^c.** -/
theorem approx_lo (ans : Nat -> Bool) (K c M : Nat) (hc : 1 ≤ c)
    (hlo : forall m, pow2 m * pow2 c ≤ K -> ans m = true)
    (hM : K * pow2 c ≤ pow2 M) : K < pow2 (cntB ans M) * pow2 c := by
  cases Found.Pnp2559.lt_or_ge' K (pow2 (cntB ans M) * pow2 c) with
  | inl h => exact h
  | inr h =>
    apply False.elim
    have hall : forall m, m ≤ cntB ans M -> ans m = true := fun m hm =>
      hlo m (Nat.le_trans (Nat.mul_le_mul_right _ (pow2_le m _ hm)) h)
    cases Found.Pnp2559.lt_or_ge' (cntB ans M) M with
    | inl hl => exact Nat.not_succ_le_self _ (pre_true ans _ hall M hl)
    | inr hg =>
      have t1 : pow2 M * pow2 c ≤ K := Nat.le_trans (Nat.mul_le_mul_right _ (pow2_le M _ hg)) h
      exact Found.Pnp2644.excl (pow2 M) K (pow2 c) (Found.Pnp2644.pow2_two c hc) (Found.Owf1.pow2_pos M) t1 hM

/-- **2^H <= 2 K 2^c.** -/
theorem approx_hi (ans : Nat -> Bool) (K c M : Nat) (hK : 1 ≤ K)
    (hhi : forall m, K * pow2 c ≤ pow2 m -> ans m = false) : pow2 (cntB ans M) ≤ K * pow2 c * 2 := by
  cases Found.Pnp2559.lt_or_ge' (K * pow2 c * 2) (pow2 (cntB ans M)) with
  | inr h => exact h
  | inl h =>
    apply False.elim
    cases e : cntB ans M with
    | zero =>
      rw [e] at h
      have t : 1 ≤ K * pow2 c * 2 :=
        Nat.le_trans hK (Nat.le_trans (Nat.le_mul_of_pos_right K (Found.Owf1.pow2_pos c)) (Nat.le_mul_of_pos_right _ (Nat.succ_pos 1)))
      exact Nat.not_lt_of_le t h
    | succ h' =>
      rw [e] at h
      have h2 : K * pow2 c * 2 < pow2 h' + pow2 h' := h
      have h3 : K * pow2 c ≤ pow2 h' := by
        cases Found.Pnp2559.lt_or_ge' (pow2 h') (K * pow2 c) with
        | inr g => exact g
        | inl g =>
          apply False.elim
          have : pow2 h' + pow2 h' ≤ K * pow2 c * 2 := by
            have e2 : K * pow2 c * 2 = K * pow2 c + K * pow2 c := by lib_nat
            rw [e2]; exact Nat.add_le_add (Nat.le_of_lt g) (Nat.le_of_lt g)
          exact Nat.not_lt_of_le this h2
      have hs := suf_false ans h' (fun m hm => hhi m (Nat.le_trans h3 (pow2_le h' m hm))) M
      rw [e] at hs
      exact Nat.not_succ_le_self h' hs

end Found.Pnp2646

#print axioms Found.Pnp2646.cntB_le
#print axioms Found.Pnp2646.all_true
#print axioms Found.Pnp2646.pre_true
#print axioms Found.Pnp2646.suf_false
#print axioms Found.Pnp2646.pow2_le
#print axioms Found.Pnp2646.approx_lo
#print axioms Found.Pnp2646.approx_hi
