/-
  lang/SCKronSpan — SC_MAP step S11-B4c-2a: on the product basis every vector is a sum of pure tensors, so an action
  on H^*(X × Y) is determined by its values on pure tensors (after lang/SCKron). With the product index of
  lang/SCKron (i = a (m + 1) + b ↔ dec m i = (a, b)):
      a (m + 1) + b = i for (a, b) = dec m i, and b ≤ m                                 (enc_dec, dec_snd_le)
      v i = Σ_(a < n_X) (δ_a ⊗ row_a v) i   for i < n_X (m + 1),   row_a v b = v (a (m + 1) + b)   (tensor_span)
      act κ (Σ_a v_a) = Σ_a act κ v_a                                                    (act_sum)
      act κ v = Σ_(a < n_X) act κ (δ_a ⊗ row_a v)                                       (act_span)
  so two Künneth matrices acting alike on all pure tensors e_a ⊗ w act alike everywhere.
    beq_true, beq_false, beq_comm, le_succ_of, dec_snd_le, enc_dec, mul_le_r, fst_lt, delta, row, sum_zero_below,
    sum_single, tensor_span, mem_app, mem_rng, vm_sum, act_sum, act_span
  Lean 4 core plus lang/SCKron; proofs by hand (lib_nat), no axioms.
-/
import lang.SCKron

namespace SCKronSpan

open LibSemi LibSum SCKun SCKron

theorem beq_true : ∀ a b : Nat, Nat.beq a b = true → a = b
  | 0, 0, _ => rfl
  | 0, _ + 1, h => Bool.noConfusion h
  | _ + 1, 0, h => Bool.noConfusion h
  | a + 1, b + 1, h => congrArg Nat.succ (beq_true a b h)

theorem beq_false (a b : Nat) (h : Nat.beq a b = false) (e : a = b) : False := by
  rw [e, beq_self] at h
  exact Bool.noConfusion h

theorem beq_comm : ∀ a b : Nat, Nat.beq a b = Nat.beq b a
  | 0, 0 => rfl
  | 0, _ + 1 => rfl
  | _ + 1, 0 => rfl
  | a + 1, b + 1 => beq_comm a b

theorem le_succ_of (b m : Nat) (h : b ≤ m) (hne : b = m → False) : b + 1 ≤ m := by
  cases h with
  | refl => exact absurd rfl hne
  | step h' => exact Nat.succ_le_succ h'

theorem dec_snd_le (m : Nat) : ∀ i, (dec m i).2 ≤ m
  | 0 => Nat.zero_le m
  | i + 1 => by
    show (cond (Nat.beq (dec m i).2 m) ((dec m i).1 + 1, 0) ((dec m i).1, (dec m i).2 + 1)).2 ≤ m
    cases hb : Nat.beq (dec m i).2 m with
    | true => exact Nat.zero_le m
    | false => exact le_succ_of _ m (dec_snd_le m i) (beq_false _ _ hb)

/-- **the pair index encodes back to i.** -/
theorem enc_dec (m : Nat) : ∀ i, (dec m i).1 * (m + 1) + (dec m i).2 = i
  | 0 => show 0 * (m + 1) + 0 = 0 by lib_nat
  | i + 1 => by
    have ih := enc_dec m i
    show (cond (Nat.beq (dec m i).2 m) ((dec m i).1 + 1, 0) ((dec m i).1, (dec m i).2 + 1)).1 * (m + 1)
      + (cond (Nat.beq (dec m i).2 m) ((dec m i).1 + 1, 0) ((dec m i).1, (dec m i).2 + 1)).2 = i + 1
    cases hb : Nat.beq (dec m i).2 m with
    | true =>
      have e : (dec m i).2 = m := beq_true _ _ hb
      show ((dec m i).1 + 1) * (m + 1) + 0 = i + 1
      rw [e] at ih
      calc ((dec m i).1 + 1) * (m + 1) + 0 = ((dec m i).1 * (m + 1) + m) + 1 := by lib_nat
        _ = i + 1 := by rw [ih]
    | false =>
      show (dec m i).1 * (m + 1) + ((dec m i).2 + 1) = i + 1
      exact congrArg Nat.succ ih

theorem mul_le_r (a b : Nat) (h : a ≤ b) : ∀ c, a * c ≤ b * c
  | 0 => Nat.le_refl 0
  | c + 1 => Nat.add_le_add (mul_le_r a b h c) h

/-- the first index of i < n_X (m + 1) is < n_X. -/
theorem fst_lt (nX m i : Nat) (hi : i < nX * (m + 1)) : (dec m i).1 < nX := by
  cases Nat.lt_or_ge (dec m i).1 nX with
  | inl h => exact h
  | inr h =>
    have h1 : nX * (m + 1) ≤ i :=
      Nat.le_trans (mul_le_r nX _ h (m + 1)) (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq (enc_dec m i)))
    exact absurd (Nat.lt_of_lt_of_le hi h1) (Nat.lt_irrefl _)

section
variable {R : Type} (K : CSemi R)

/-- the basis vector e_a. -/
def delta (a : Nat) : Nat → R := fun a' => cond (Nat.beq a' a) K.one K.zero

/-- the row a of a product vector. -/
def row (m : Nat) (v : Nat → R) (a : Nat) : Nat → R := fun b => v (a * (m + 1) + b)

theorem sum_zero_below (a0 : Nat) (f : Nat → R) : ∀ n, n ≤ a0 →
    sum K (fun a => K.mul (cond (Nat.beq a0 a) K.one K.zero) (f a)) (rng n) = K.zero
  | 0, _ => rfl
  | n + 1, hn => by
    rw [sum_rng_succ, sum_zero_below a0 f n (Nat.le_of_succ_le hn)]
    show K.add K.zero (K.mul (cond (Nat.beq a0 n) K.one K.zero) (f n)) = K.zero
    rw [beq_comm, beq_lt n a0 hn, K.zero_add]
    exact K.zero_mul _

theorem sum_single (a0 : Nat) (f : Nat → R) : ∀ n, a0 < n →
    sum K (fun a => K.mul (cond (Nat.beq a0 a) K.one K.zero) (f a)) (rng n) = f a0
  | 0, h => absurd h (Nat.not_succ_le_zero _)
  | n + 1, h => by
    rw [sum_rng_succ]
    cases Nat.lt_or_ge a0 n with
    | inl hl =>
      rw [sum_single a0 f n hl]
      show K.add (f a0) (K.mul (cond (Nat.beq a0 n) K.one K.zero) (f n)) = f a0
      rw [beq_lt a0 n hl]
      show K.add (f a0) (K.mul K.zero (f n)) = f a0
      rw [K.zero_mul]
      exact add_zero' K _
    | inr hg =>
      have e : a0 = n := Nat.le_antisymm (Nat.le_of_lt_succ h) hg
      rw [sum_zero_below K a0 f n hg]
      show K.add K.zero (K.mul (cond (Nat.beq a0 n) K.one K.zero) (f n)) = f a0
      rw [e, beq_self]
      show K.add K.zero (K.mul K.one (f n)) = f n
      rw [K.zero_add, K.one_mul]

/-- **every product vector is a sum of pure tensors e_a ⊗ row_a v.** -/
theorem tensor_span (nX m : Nat) (v : Nat → R) (i : Nat) (hi : i < nX * (m + 1)) :
    v i = sum K (fun a => tv K m (delta K a) (row m v a) i) (rng nX) := by
  have e : sum K (fun a => K.mul (cond (Nat.beq (dec m i).1 a) K.one K.zero) (v (a * (m + 1) + (dec m i).2))) (rng nX)
      = v ((dec m i).1 * (m + 1) + (dec m i).2) :=
    sum_single K (dec m i).1 (fun a => v (a * (m + 1) + (dec m i).2)) nX (fst_lt nX m i hi)
  rw [enc_dec] at e
  exact e.symm

theorem mem_app {A : Type} (x : A) : ∀ l r : List A, x ∈ l ++ r → x ∈ l ∨ x ∈ r
  | [], _, h => Or.inr h
  | a :: l, r, h => by
    have h2 : x ∈ a :: (l ++ r) := h
    cases h2 with
    | head => exact Or.inl (List.Mem.head l)
    | tail _ h' =>
      cases mem_app x l r h' with
      | inl hl => exact Or.inl (List.Mem.tail a hl)
      | inr hr => exact Or.inr hr

theorem mem_rng (j : Nat) : ∀ n, j ∈ rng n → j < n
  | 0, h => nomatch h
  | n + 1, h => by
    cases mem_app j (rng n) [n] h with
    | inl hl => exact Nat.lt_succ_of_lt (mem_rng j n hl)
    | inr hr =>
      cases hr with
      | head => exact Nat.lt_succ_self _
      | tail _ h' => exact nomatch h'

theorem vm_sum {A : Type} (n : Nat) (g : A → Nat → R) (B : Nat → Nat → R) (l : List A) (k : Nat) :
    vm K n (fun j => sum K (fun a => g a j) l) B k = sum K (fun a => vm K n (g a) B k) l := by
  show sum K (fun j => K.mul (sum K (fun a => g a j) l) (B j k)) (rng n)
    = sum K (fun a => sum K (fun j => K.mul (g a j) (B j k)) (rng n)) l
  rw [sum_swap K (fun a j => K.mul (g a j) (B j k)) (rng n) l]
  exact sum_ext K _ _ (fun j => sum_mul K (B j k) (fun a => g a j) l) (rng n)

/-- **the action is additive in the vector.** -/
theorem act_sum {A : Type} (n : Nat) (P κ : Nat → Nat → R) (g : A → Nat → R) (l : List A) (k : Nat) :
    act K n P κ (fun j => sum K (fun a => g a j) l) k = sum K (fun a => act K n P κ (g a) k) l := by
  show vm K n (vm K n (fun j => sum K (fun a => g a j) l) P) κ k = _
  have e : ∀ c, vm K n (fun j => sum K (fun a => g a j) l) P c = sum K (fun a => vm K n (g a) P c) l :=
    fun c => vm_sum K n g P l c
  rw [show vm K n (vm K n (fun j => sum K (fun a => g a j) l) P) κ k
    = vm K n (fun c => sum K (fun a => vm K n (g a) P c) l) κ k from
      sum_ext K _ _ (fun c => by show K.mul _ (κ c k) = K.mul _ (κ c k); rw [e c]) (rng n)]
  exact vm_sum K n (fun a c => vm K n (g a) P c) κ l k

/-- **an action on the product is the sum of its values on pure tensors.** -/
theorem act_span (nX m : Nat) (P κ : Nat → Nat → R) (v : Nat → R) (k : Nat) :
    act K (nX * (m + 1)) P κ v k
      = sum K (fun a => act K (nX * (m + 1)) P κ (tv K m (delta K a) (row m v a)) k) (rng nX) := by
  have e : act K (nX * (m + 1)) P κ v k
      = act K (nX * (m + 1)) P κ (fun j => sum K (fun a => tv K m (delta K a) (row m v a) j) (rng nX)) k := by
    show sum K (fun c => K.mul (vm K (nX * (m + 1)) v P c) (κ c k)) (rng (nX * (m + 1)))
      = sum K (fun c => K.mul (vm K (nX * (m + 1)) (fun j => sum K (fun a => tv K m (delta K a) (row m v a) j) (rng nX)) P c)
        (κ c k)) (rng (nX * (m + 1)))
    refine sum_ext K _ _ (fun c => ?_) _
    have e2 : vm K (nX * (m + 1)) v P c
        = vm K (nX * (m + 1)) (fun j => sum K (fun a => tv K m (delta K a) (row m v a) j) (rng nX)) P c :=
      sum_ext_mem K _ _ (rng (nX * (m + 1))) (fun j hj => by
        show K.mul (v j) (P j c) = K.mul (sum K (fun a => tv K m (delta K a) (row m v a) j) (rng nX)) (P j c)
        rw [← tensor_span K nX m v j (mem_rng j _ hj)])
    rw [e2]
  rw [e]
  exact act_sum K (nX * (m + 1)) P κ (fun a => tv K m (delta K a) (row m v a)) (rng nX) k

end

end SCKronSpan

#print axioms SCKronSpan.beq_true
#print axioms SCKronSpan.beq_false
#print axioms SCKronSpan.beq_comm
#print axioms SCKronSpan.le_succ_of
#print axioms SCKronSpan.dec_snd_le
#print axioms SCKronSpan.enc_dec
#print axioms SCKronSpan.mul_le_r
#print axioms SCKronSpan.fst_lt
#print axioms SCKronSpan.delta
#print axioms SCKronSpan.row
#print axioms SCKronSpan.sum_zero_below
#print axioms SCKronSpan.sum_single
#print axioms SCKronSpan.tensor_span
#print axioms SCKronSpan.mem_app
#print axioms SCKronSpan.mem_rng
#print axioms SCKronSpan.vm_sum
#print axioms SCKronSpan.act_sum
#print axioms SCKronSpan.act_span
