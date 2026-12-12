/-
  lib/ResRed.lean — T46 shared library: Res(f, g + h f) = Res(f, g) when deg h ≤ n − m (any commutative ring),
  in coefficient form: if cf g' j = cf g j + Σ_(k<K') h_k cf (0^k ++ f) j for all j and K' + m ≤ n + 1, then
  det (sylv n f g') = det (sylv n f g).  The Sylvester matrix of (f, g') is E · S with E lower unipotent:
  g-row n + i gets Σ_k h_k · (f-row i + k).
    det_unip           det (E A) = det A for E lower triangular with unit diagonal
    cf_zeros_lt, cf_zeros_add     coefficients of 0^i ++ p
    sum_window         Σ_(s<n) [i ≤ s, s − i < K'] h_(s−i) F(s) = Σ_(k<K') h_k F(i + k)   (i + K' ≤ n)
    Em, em_entry, res_add_mul
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ResMulB

namespace LibResRed
open DetChain LibRing LibSum LibSemi LibDet LibPoly LibDetPolyList LibSylvRes LibResMulA LibResMulB LibMat

variable {R : Type} (K : CRing R)

/-- **det (E A) = det A for E unipotent lower triangular.** -/
theorem det_unip (N : Nat) (E A : Nat → Nat → R) (hl : ∀ i j, i < j → j < N → E i j = K.zero)
    (hd : ∀ i, i < N → E i i = K.one) : det K N (mmul (toSemi K) N E A) = det K N A := by
  refine (LibDetMul.det_mul K _ _ _).trans ?_
  rw [det_lower K N E hl, LibResLin.diag_one K N E hd]; lib_ring

theorem cf_zeros_lt (p : List R) : ∀ i j, j < i → cf K (zeros K i ++ p) j = K.zero
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | _ + 1, 0, _ => rfl
  | i + 1, j + 1, h => cf_zeros_lt p i j (Nat.lt_of_succ_lt_succ h)

theorem cf_zeros_add (p : List R) : ∀ i t, cf K (zeros K i ++ p) (i + t) = cf K p t
  | 0, t => by rw [Nat.zero_add]; rfl
  | i + 1, t => by rw [show i + 1 + t = (i + t) + 1 by lib_nat]; exact cf_zeros_add p i t

theorem le_cancel_left : ∀ (i a b : Nat), i + a ≤ i + b → a ≤ b
  | 0, a, b, h => by rw [Nat.zero_add, Nat.zero_add] at h; exact h
  | i + 1, a, b, h => le_cancel_left i a b (Nat.le_of_succ_le_succ (by
      rw [show i + 1 + a = (i + a) + 1 by lib_nat, show i + 1 + b = (i + b) + 1 by lib_nat] at h; exact h))

/-- h truncated to k < K'. -/
def hz (K' : Nat) (h : Nat → R) (k : Nat) : R := cond (Nat.blt k K') (h k) K.zero

/-- the window weight of f-row s in g-row n + i. -/
def hw (K' : Nat) (h : Nat → R) (i s : Nat) : R := cond (Nat.ble i s) (hz K K' h (s - i)) K.zero

theorem sum_trunc (K' M : Nat) (h : Nat → R) (F : Nat → R) (hKM : K' ≤ M) :
    sum (toSemi K) (fun t => K.mul (hz K K' h t) (F t)) (rng M) = sum (toSemi K) (fun k => K.mul (h k) (F k)) (rng K') := by
  have hM : M = K' + (M - K') := (add_sub_le K' M hKM).symm
  rw [hM, sum_rng_add]
  have z : sum (toSemi K) (fun t => K.mul (hz K K' h (K' + t)) (F (K' + t))) (rng (M - K')) = K.zero :=
    sum_none K _ _ (fun t _ => by
      show K.mul (cond (Nat.blt (K' + t) K') _ K.zero) _ = K.zero
      rw [blt_false_of_le (Nat.le_add_right K' t)]; show K.mul K.zero _ = K.zero; lib_ring)
  rw [z]
  have e : sum (toSemi K) (fun t => K.mul (hz K K' h t) (F t)) (rng K') = sum (toSemi K) (fun k => K.mul (h k) (F k)) (rng K') :=
    sum_ext_mem (toSemi K) _ _ _ (fun t ht => by
      show K.mul (cond (Nat.blt t K') _ K.zero) _ = _
      rw [blt_of_lt (LibBinom.mem_rng ht)]; rfl)
  rw [e]; show K.add _ K.zero = _; lib_ring

/-- **Σ_(s<n) hw i s · F s = Σ_(k<K') h_k F(i + k)** when i + K' ≤ n. -/
theorem sum_window (K' n i : Nat) (h : Nat → R) (F : Nat → R) (hin : i + K' ≤ n) :
    sum (toSemi K) (fun s => K.mul (hw K K' h i s) (F s)) (rng n) = sum (toSemi K) (fun k => K.mul (h k) (F (i + k))) (rng K') := by
  have hi : i ≤ n := Nat.le_trans (Nat.le_add_right i K') hin
  have hn : n = i + (n - i) := (add_sub_le i n hi).symm
  rw [hn, sum_rng_add]
  have z : sum (toSemi K) (fun s => K.mul (hw K K' h i s) (F s)) (rng i) = K.zero :=
    sum_none K _ _ (fun s hs => by
      show K.mul (cond (Nat.ble i s) _ K.zero) _ = K.zero
      have : Nat.ble i s = false := by
        cases e : Nat.ble i s with
        | false => rfl
        | true => exact absurd (Nat.lt_of_le_of_lt (Nat.le_of_ble_eq_true e) hs) (Nat.lt_irrefl _)
      rw [this]; show K.mul K.zero _ = K.zero; lib_ring)
  rw [z]
  have e : sum (toSemi K) (fun t => K.mul (hw K K' h i (i + t)) (F (i + t))) (rng (n - i))
      = sum (toSemi K) (fun t => K.mul (hz K K' h t) (F (i + t))) (rng (n - i)) :=
    sum_ext (toSemi K) _ _ (fun t => by
      show K.mul (cond (Nat.ble i (i + t)) (hz K K' h (i + t - i)) K.zero) _ = _
      rw [Nat.ble_eq_true_of_le (Nat.le_add_right i t), add_sub_left']; rfl) _
  rw [e, sum_trunc K K' (n - i) h (fun t => F (i + t)) (by
    have : i + K' ≤ i + (n - i) := Nat.le_trans hin (Nat.le_of_eq hn)
    exact le_cancel_left i K' (n - i) this)]
  show K.add K.zero _ = _; lib_ring

theorem zeros_add (p : List R) : ∀ i k, zeros K (i + k) ++ p = zeros K i ++ (zeros K k ++ p)
  | 0, k => by rw [Nat.zero_add]; rfl
  | i + 1, k => by
    rw [show i + 1 + k = (i + k) + 1 by lib_nat]
    show K.zero :: (zeros K (i + k) ++ p) = K.zero :: (zeros K i ++ (zeros K k ++ p))
    rw [zeros_add p i k]

/-- the row operation: g-row n + i += Σ_s hw i s · (f-row s). -/
def Em (n K' : Nat) (h : Nat → R) : Nat → Nat → R := fun r s =>
  K.add (dl K r s) (cond (Nat.blt r n) K.zero (cond (Nat.blt s n) (hw K K' h (r - n) s) K.zero))

theorem em_lower (n K' : Nat) (h : Nat → R) (r s : Nat) (hrs : r < s) : Em K n K' h r s = K.zero := by
  show K.add (cond (Nat.beq r s) K.one K.zero) _ = K.zero
  rw [beq_false (Nat.ne_of_lt hrs)]
  cases e : Nat.blt r n with
  | true => show K.add K.zero K.zero = K.zero; lib_ring
  | false =>
    have hs : Nat.blt s n = false := by
      cases e2 : Nat.blt s n with
      | false => rfl
      | true =>
        have h1 : s < n := Nat.le_of_ble_eq_true e2
        exact absurd (blt_of_lt (Nat.lt_trans hrs h1)) (by rw [e]; exact Bool.noConfusion)
    show K.add K.zero (cond (Nat.blt s n) _ K.zero) = K.zero
    rw [hs]; show K.add K.zero K.zero = K.zero; lib_ring

theorem em_diag (n K' : Nat) (h : Nat → R) (r : Nat) : Em K n K' h r r = K.one := by
  show K.add (cond (Nat.beq r r) K.one K.zero) (cond (Nat.blt r n) K.zero (cond (Nat.blt r n) _ K.zero)) = K.one
  rw [LibResLin.beq_self r]
  cases Nat.blt r n with
  | true => show K.add K.one K.zero = K.one; lib_ring
  | false => show K.add K.one K.zero = K.one; lib_ring

theorem em_entry (n K' N : Nat) (h : Nat → R) (A : Nat → Nat → R) (r j : Nat) (hr : r < N) :
    mmul (toSemi K) N (Em K n K' h) A r j
      = K.add (A r j) (sum (toSemi K) (fun s => K.mul (cond (Nat.blt r n) K.zero (cond (Nat.blt s n) (hw K K' h (r - n) s) K.zero)) (A s j)) (rng N)) := by
  show sum (toSemi K) (fun s => K.mul (Em K n K' h r s) (A s j)) (rng N) = _
  refine (sum_ext (toSemi K) _ (fun s => K.add (K.mul (dl K r s) (A s j))
    (K.mul (cond (Nat.blt r n) K.zero (cond (Nat.blt s n) (hw K K' h (r - n) s) K.zero)) (A s j)))
    (fun s => by show K.mul (K.add _ _) _ = _; lib_ring) _).trans ?_
  refine (sum_add (toSemi K) _ _ _).trans ?_
  rw [dl_sum K N r j hr]; rfl

/-- **Res(f, g + h f) = Res(f, g)** (coefficient form, deg h < K', K' + m ≤ n + 1). -/
theorem res_add_mul (n m K' : Nat) (f g g' : List R) (h : Nat → R) (hK : K' + m ≤ n + 1)
    (hg' : ∀ j, cf K g' j = K.add (cf K g j) (sum (toSemi K) (fun k => K.mul (h k) (cf K (zeros K k ++ f) j)) (rng K'))) :
    det K (n + m) (sylv K n f g') = det K (n + m) (sylv K n f g) := by
  rw [← det_unip K (n + m) (Em K n K' h) (sylv K n f g) (fun i j hij _ => em_lower K n K' h i j hij)
    (fun i _ => em_diag K n K' h i)]
  refine det_ext K (n + m) _ _ (fun r j hr _ => ?_)
  rw [em_entry K n K' (n + m) h _ r j hr]
  cases Nat.lt_or_ge r n with
  | inl hrn =>
    rw [sum_none K _ _ (fun s _ => by
      show K.mul (cond (Nat.blt r n) K.zero _) _ = K.zero
      rw [blt_of_lt hrn]; show K.mul K.zero _ = K.zero; lib_ring)]
    show cf K (cond (Nat.blt r n) (zeros K r ++ f) (zeros K (r - n) ++ g')) j
      = K.add (cf K (cond (Nat.blt r n) (zeros K r ++ f) (zeros K (r - n) ++ g)) j) K.zero
    rw [blt_of_lt hrn]; show cf K (zeros K r ++ f) j = K.add (cf K (zeros K r ++ f) j) K.zero; lib_ring
  | inr hrn =>
    obtain ⟨i, hi⟩ := Nat.le.dest hrn
    subst hi
    have him : i < m := by
      have : n + i < n + m := hr
      exact Nat.lt_of_lt_of_le (Nat.lt_succ_self i) (le_cancel_left n (i + 1) m (Nat.succ_le_of_lt this))
    have hiK : i + K' ≤ n := by
      have h1 : i + 1 + K' ≤ m + K' := Nat.add_le_add_right (Nat.succ_le_of_lt him) K'
      have h2 : m + K' ≤ n + 1 := Nat.le_trans (Nat.le_of_eq (by lib_nat)) hK
      exact Nat.le_of_succ_le_succ (Nat.le_trans (Nat.le_of_eq (by lib_nat)) (Nat.le_trans h1 h2))
    have hblt : Nat.blt (n + i) n = false := blt_false_of_le (Nat.le_add_right n i)
    have hsum : sum (toSemi K) (fun s => K.mul (cond (Nat.blt (n + i) n) K.zero (cond (Nat.blt s n) (hw K K' h (n + i - n) s) K.zero))
        (sylv K n f g s j)) (rng (n + m))
        = sum (toSemi K) (fun k => K.mul (h k) (cf K (zeros K (i + k) ++ f) j)) (rng K') := by
      rw [hblt, add_sub_left', sum_rng_add]
      have z : sum (toSemi K) (fun s => K.mul (cond false K.zero (cond (Nat.blt (n + s) n) (hw K K' h i (n + s)) K.zero))
          (sylv K n f g (n + s) j)) (rng m) = K.zero :=
        sum_none K _ _ (fun s _ => by
          show K.mul (cond (Nat.blt (n + s) n) _ K.zero) _ = K.zero
          rw [blt_false_of_le (Nat.le_add_right n s)]; show K.mul K.zero _ = K.zero; lib_ring)
      rw [z]
      have e : sum (toSemi K) (fun s => K.mul (cond false K.zero (cond (Nat.blt s n) (hw K K' h i s) K.zero)) (sylv K n f g s j)) (rng n)
          = sum (toSemi K) (fun s => K.mul (hw K K' h i s) (cf K (zeros K s ++ f) j)) (rng n) :=
        sum_ext_mem (toSemi K) _ _ _ (fun s hs => by
          have hsn := LibBinom.mem_rng hs
          show K.mul (cond (Nat.blt s n) _ K.zero) (cf K (cond (Nat.blt s n) (zeros K s ++ f) _) j) = _
          rw [blt_of_lt hsn]; rfl)
      rw [e, sum_window K K' n i h (fun s => cf K (zeros K s ++ f) j) hiK]
      show K.add _ K.zero = _; lib_ring
    rw [hsum]
    show cf K (cond (Nat.blt (n + i) n) (zeros K (n + i) ++ f) (zeros K (n + i - n) ++ g')) j
      = K.add (cf K (cond (Nat.blt (n + i) n) (zeros K (n + i) ++ f) (zeros K (n + i - n) ++ g)) j) _
    rw [hblt, add_sub_left']
    show cf K (zeros K i ++ g') j = K.add (cf K (zeros K i ++ g) j) _
    cases Nat.lt_or_ge j i with
    | inl hji =>
      rw [cf_zeros_lt K g' i j hji, cf_zeros_lt K g i j hji, sum_none K _ _ (fun k _ => by
        rw [cf_zeros_lt K f (i + k) j (Nat.lt_of_lt_of_le hji (Nat.le_add_right i k))]; lib_ring)]
      lib_ring
    | inr hji =>
      obtain ⟨t, ht⟩ := Nat.le.dest hji
      subst ht
      rw [cf_zeros_add, cf_zeros_add, hg' t]
      refine congrArg (K.add _) (sum_ext (toSemi K) _ _ (fun k => ?_) _)
      rw [zeros_add K f i k, cf_zeros_add]

end LibResRed

#print axioms LibResRed.det_unip
#print axioms LibResRed.cf_zeros_lt
#print axioms LibResRed.cf_zeros_add
#print axioms LibResRed.le_cancel_left
#print axioms LibResRed.sum_trunc
#print axioms LibResRed.sum_window
#print axioms LibResRed.zeros_add
#print axioms LibResRed.em_lower
#print axioms LibResRed.em_diag
#print axioms LibResRed.em_entry
#print axioms LibResRed.res_add_mul
