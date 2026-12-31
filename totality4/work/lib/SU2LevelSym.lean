/-
  lib/SU2LevelSym.lean — T46 shared library: structure of the level-k walk counts V k i m n with arbitrary start
  (lib/SU2LevelStart), the matrix entries of multiplication by chi_1 to the power m in the level-k fusion ring.
    first_step    i ≤ k  ->  V k i (m+1) n = gs_j [j ≤ k] V k j m n (i)
    V_symm        i, n ≤ k  ->  V k i m n = V k n m i
    V_ck          i ≤ k  ->  V k i (a+b) c = Σ_(n≤k) V k i a n V k n b c
    V_current     i + i' = k, n + n' = k  ->  V k i m n = V k i' m n'          (the simple current chi_k)
    V_expand      chi_(k+1)(t, 1) = 0, i ≤ k  ->  chi_i t^m = Σ_(n≤k) V k i m n chi_n
    sym_check     spot checks
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.SU2LevelStart
import lib.SU2PathSym

namespace LibSU2LevelSym
open DetChain LibRing LibSU2Char LibSU2SMatrix
open LibSU2Walks LibSU2WalkImages LibSU2BfConv LibSU2PathCK LibSU2PathSym LibSU2LevelStart

theorem gs_zero : ∀ i, gs (fun _ => 0) i = 0
  | 0 => rfl
  | _ + 1 => rfl

theorem mask_0 (k j : Nat) : mask k j 0 = 0 := by
  match Nat.lt_or_ge k j with
  | Or.inl h => exact mask_f k j 0 h
  | Or.inr h => exact mask_t k j 0 h

/-- The mask in the start point passes through the neighbour sum in the end point. -/
theorem gs_mask (k j : Nat) (f : Nat → Nat) (c : Nat) : gs (fun x => mask k j (f x)) c = mask k j (gs f c) := by
  match Nat.lt_or_ge k j with
  | Or.inl h =>
    rw [mask_f k j _ h, gs_congr _ (fun _ => 0) (fun x => mask_f k j (f x) h) c, gs_zero]
  | Or.inr h =>
    rw [mask_t k j _ h]; exact gs_congr _ _ (fun x => mask_t k j (f x) h) c

/-- Walks from j to c, counted only for a start j inside the strip. -/
theorem masked_top (k m j c : Nat) (hc : k < c) : mask k j (V k j m c) = 0 := by
  match Nat.lt_or_ge k j with
  | Or.inl h => exact mask_f k j _ h
  | Or.inr h => rw [mask_t k j _ h]; exact V_top k j h m c hc

/-- **First-step decomposition at level k.** -/
theorem first_step (k : Nat) : ∀ m i n, i ≤ k → V k i (m + 1) n = gs (fun j => mask k j (V k j m n)) i
  | m, i, n, hi => by
    match Nat.lt_or_ge k n with
    | Or.inl h =>
      rw [V_top k i hi (m + 1) n h, gs_congr _ (fun _ => 0) (fun j => masked_top k m j n h) i, gs_zero]
    | Or.inr h =>
      rw [V_succ k i m n h]
      match m with
      | 0 =>
        have e : ∀ j, mask k j (V k j 0 n) = dl j n := fun j => by
          match Nat.lt_or_ge k j with
          | Or.inl hj =>
            rw [mask_f k j _ hj]
            show 0 = (bif Nat.beq j n then 1 else 0)
            rw [beq_gt j n (Nat.lt_of_le_of_lt h hj)]; rfl
          | Or.inr hj => exact mask_t k j _ hj
        rw [gs_congr _ (fun j => dl j n) e i]
        exact fs0 i n
      | m + 1 =>
        rw [gs_congr (V k i (m + 1)) (fun x => gs (fun j => mask k j (V k j m x)) i) (fun x => first_step k m i x hi) n,
          gs_comm (fun j x => mask k j (V k j m x)) i n]
        exact gs_congr _ _ (fun j => by
          rw [gs_mask k j (V k j m) n, V_succ k j m n h]) i

/-- **Reversal: V k i m n = V k n m i for i, n ≤ k.** -/
theorem V_symm (k : Nat) : ∀ m i n, i ≤ k → n ≤ k → V k i m n = V k n m i
  | 0, i, n, _, _ => dl_symm i n
  | m + 1, i, n, hi, hn => by
    rw [first_step k m n i hn, V_succ k i m n hn]
    exact gs_congr _ _ (fun x => by
      match Nat.lt_or_ge k x with
      | Or.inl h => rw [V_top k i hi m x h, mask_f k x _ h]
      | Or.inr h => rw [mask_t k x _ h]; exact V_symm k m i x hi h) n

/-- **Chapman–Kolmogorov at level k.** -/
theorem V_ck (k i a : Nat) (hi : i ≤ k) : ∀ b c,
    V k i (a + b) c = sN (fun n => V k i a n * V k n b c) (k + 1)
  | 0, c => by
    show V k i a c = sN (fun n => V k i a n * dl n c) (k + 1)
    match Nat.lt_or_ge k c with
    | Or.inl h => rw [(sum_delta (V k i a) c k).2 h, V_top k i hi a c h]
    | Or.inr h => rw [(sum_delta (V k i a) c k).1 h]
  | b + 1, c => by
    match Nat.lt_or_ge k c with
    | Or.inl h =>
      rw [V_top k i hi (a + (b + 1)) c h]
      exact (sN_zero _ (k + 1) (fun n _ => by
        show V k i a n * V k n (b + 1) c = 0
        rw [show V k n (b + 1) c = 0 from mask_f k c _ h]; rfl)).symm
    | Or.inr h =>
      show V k i (a + b + 1) c = _
      rw [V_succ k i (a + b) c h,
        gs_congr _ (fun x => sN (fun n => V k i a n * V k n b x) (k + 1)) (fun x => V_ck k i a hi b x) c,
        gs_sN (fun n x => V k i a n * V k n b x) c (k + 1)]
      exact sN_congr _ _ (fun n => by rw [gs_mul (V k i a n) (V k n b) c, V_succ k n b c h]) (k + 1)

theorem dl_refl : ∀ i i' n n', i + i' = n + n' → dl i n = dl i' n'
  | 0, i', 0, n', h => by
    have e : i' = n' := (Nat.zero_add i').symm.trans (h.trans (Nat.zero_add n'))
    subst e
    show 1 = (bif Nat.beq i' i' then 1 else 0)
    rw [beq_self]; rfl
  | 0, i', n + 1, n', h => by
    show 0 = (bif Nat.beq i' n' then 1 else 0)
    rw [beq_gt i' n' (by
      show n' + 1 ≤ i'
      rw [show i' = n' + 1 + n from (Nat.zero_add i').symm.trans (h.trans (by lib_nat))]; exact Nat.le_add_right _ _)]; rfl
  | i + 1, i', 0, n', h => by
    show 0 = (bif Nat.beq i' n' then 1 else 0)
    rw [beq_lt i' n' (by
      show i' + 1 ≤ n'
      rw [show n' = i' + 1 + i from (Nat.zero_add n').symm.trans (h.symm.trans (by lib_nat))]; exact Nat.le_add_right _ _)]; rfl
  | i + 1, i', n + 1, n', h => by
    show dl i n = dl i' n'
    exact dl_refl i i' n n' (Nat.succ.inj (by rw [← Nat.succ_add, ← Nat.succ_add]; exact h))

theorem le_of_sum {a b k : Nat} (h : a + b = k) : a ≤ k := Nat.le.intro h
theorem le_of_sum' {a b k : Nat} (h : a + b = k) : b ≤ k := Nat.le.intro ((Nat.add_comm b a).trans h)

/-- **The simple current chi_k reflects the strip: V k i m n = V k (k−i) m (k−n).** -/
theorem V_current (k i i' : Nat) (hi : i + i' = k) : ∀ m n n', n + n' = k → V k i m n = V k i' m n'
  | 0, n, n', h => dl_refl i i' n n' (hi.trans h.symm)
  | m + 1, n, n', h => by
    rw [V_succ k i m n (le_of_sum h), V_succ k i' m n' (le_of_sum' h)]
    have t := V_top k i (le_of_sum hi) m
    have t' := V_top k i' (le_of_sum' hi) m
    match n, n' with
    | 0, 0 =>
      have e : k = 0 := h.symm
      show V k i m 1 = V k i' m 1
      rw [t 1 (by rw [e]; exact Nat.lt_succ_self 0), t' 1 (by rw [e]; exact Nat.lt_succ_self 0)]
    | 0, p + 1 =>
      have e : k = p + 1 := h.symm.trans (Nat.zero_add _)
      show V k i m 1 = V k i' m p + V k i' m (p + 2)
      rw [t' (p + 2) (by rw [e]; exact Nat.lt_succ_self _), V_current k i i' hi m 1 p (by rw [e]; lib_nat)]; rfl
    | q + 1, 0 =>
      have e : k = q + 1 := h.symm
      show V k i m q + V k i m (q + 2) = V k i' m 1
      rw [t (q + 2) (by rw [e]; exact Nat.lt_succ_self _), V_current k i i' hi m q 1 e.symm]; rfl
    | q + 1, p + 1 =>
      show V k i m q + V k i m (q + 2) = V k i' m p + V k i' m (p + 2)
      rw [V_current k i i' hi m q (p + 2) (by rw [← h]; lib_nat), V_current k i i' hi m (q + 2) p (by rw [← h]; lib_nat)]
      exact Nat.add_comm _ _

section
variable {R : Type} (K : CRing R) (t : R)

theorem delta_sum (i : Nat) (f : Nat → R) : ∀ M,
    (i < M → sS K (fun n => K.mul (castN K (dl i n)) (f n)) M = f i) ∧
    (M ≤ i → sS K (fun n => K.mul (castN K (dl i n)) (f n)) M = K.zero)
  | 0 => ⟨fun h => absurd h (Nat.not_lt_zero _), fun _ => rfl⟩
  | M + 1 => by
    have ih := delta_sum i f M
    refine ⟨fun h => ?_, fun h => ?_⟩
    · show K.add (K.mul (castN K (bif Nat.beq i M then 1 else 0)) (f M)) (sS K (fun n => K.mul (castN K (dl i n)) (f n)) M) = f i
      match Nat.lt_or_ge i M with
      | Or.inl hl =>
        rw [ih.1 hl, beq_lt i M hl]
        show K.add (K.mul K.zero (f M)) (f i) = f i
        generalize f M = a; generalize f i = b; lib_ring
      | Or.inr hg =>
        have e : i = M := Nat.le_antisymm (Nat.le_of_lt_succ h) hg
        subst e
        rw [ih.2 (Nat.le_refl i), beq_self]
        show K.add (K.mul (K.add K.one K.zero) (f i)) K.zero = f i
        generalize f i = b; lib_ring
    · show K.add (K.mul (castN K (bif Nat.beq i M then 1 else 0)) (f M)) (sS K (fun n => K.mul (castN K (dl i n)) (f n)) M) = K.zero
      rw [ih.2 (Nat.le_of_succ_le h), beq_gt i M h]
      show K.add (K.mul K.zero (f M)) K.zero = K.zero
      generalize f M = a; lib_ring

theorem wp_V (k i m : Nat) : ∀ n, n < k + 1 → wp K (fun n => castN K (V k i m n)) n = castN K (V k i (m + 1) n)
  | 0, h => by rw [V_succ k i m 0 (Nat.le_of_lt_succ h)]; rfl
  | n + 1, h => by
    rw [V_succ k i m (n + 1) (Nat.le_of_lt_succ h)]
    show _ = castN K (V k i m n + V k i m (n + 2))
    rw [cadd]; rfl

/-- **At level k: chi_i t^m = Σ_(n≤k) V k i m n chi_n.** -/
theorem V_expand (k i : Nat) (hi : i ≤ k) (hz : chi K t K.one (k + 1) = K.zero) : ∀ m,
    K.mul (chi K t K.one i) (pw K t m) = sS K (fun n => K.mul (castN K (V k i m n)) (chi K t K.one n)) (k + 1)
  | 0 => by
    show K.mul (chi K t K.one i) K.one = sS K (fun n => K.mul (castN K (dl i n)) (chi K t K.one n)) (k + 1)
    rw [(delta_sum K i (fun n => chi K t K.one n) (k + 1)).1 (Nat.lt_succ_of_le hi)]
    generalize chi K t K.one i = a; lib_ring
  | m + 1 => by
    have s := shift_sum K t (fun n => castN K (V k i m n)) k
    rw [← V_expand k i hi hz m, hz, V_top k i hi m (k + 1) (Nat.lt_succ_self k),
      sS_congr_lt K _ (fun n => K.mul (castN K (V k i (m + 1) n)) (chi K t K.one n)) (k + 1)
        (fun j hj => by rw [wp_V K k i m j hj])] at s
    have e : K.mul (chi K t K.one i) (pw K t (m + 1)) = K.mul t (K.mul (chi K t K.one i) (pw K t m)) := by
      show K.mul (chi K t K.one i) (K.mul (pw K t m) t) = _
      generalize chi K t K.one i = a; generalize pw K t m = p; lib_ring
    rw [e, s]
    generalize sS K (fun n => K.mul (castN K (V k i (m + 1) n)) (chi K t K.one n)) (k + 1) = S
    generalize castN K (V k i m k) = a; generalize chi K t K.one k = c
    show K.add (K.add S (K.mul a K.zero)) (K.neg (K.mul K.zero c)) = S
    lib_ring

end

/-- **Spot checks.** -/
theorem sym_check : V 3 0 5 1 = V 3 3 5 2 ∧ V 3 1 6 3 = V 3 3 6 1 ∧ V 3 1 6 3 = 8 ∧
    V 3 1 6 3 = sN (fun n => V 3 1 2 n * V 3 n 4 3) 4 := by decide

end LibSU2LevelSym

#print axioms LibSU2LevelSym.gs_mask
#print axioms LibSU2LevelSym.first_step
#print axioms LibSU2LevelSym.V_symm
#print axioms LibSU2LevelSym.V_ck
#print axioms LibSU2LevelSym.dl_refl
#print axioms LibSU2LevelSym.V_current
#print axioms LibSU2LevelSym.delta_sum
#print axioms LibSU2LevelSym.wp_V
#print axioms LibSU2LevelSym.V_expand
#print axioms LibSU2LevelSym.sym_check

#print axioms LibSU2LevelSym.gs_zero
#print axioms LibSU2LevelSym.mask_0
#print axioms LibSU2LevelSym.masked_top
#print axioms LibSU2LevelSym.le_of_sum
#print axioms LibSU2LevelSym.le_of_sum'
