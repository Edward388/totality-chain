/-
  lib/acc/AccTailCount.lean — T46 shared library, P vs NP cell 4 (A3-EW), np_block attack (alpha, step H2): a
  counting bound on truth tables close to a given table, in exact integer form (a Chernoff-type tail by a weighted
  count, no division, no real numbers). For a ≤ b, weight a table T against G by b per agreeing position and a per
  disagreeing one; the weights over all 2^N tables sum to (a+b)^N, and every T agreeing with G in at least K positions
  has weight ≥ b^K·a^J (K + J = N). So #{T : agr ≥ K}·b^K·a^J ≤ (a+b)^N. A union over a list of tables then gives a
  table far from all of them as soon as (#tables)·(a+b)^N < 2^N·b^K·a^J — found by finite search, no choice.
    agrT, wtT, sum_wt, agr_le, wt_lower, cnt_le_sum, tail_count, union_cnt, far_exists
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccLvRecon

namespace LibAccTailCount
open LibAccSmallBias LibAccEwSplit LibAccEwHit LibAccEwProb LibAccEwAvg LibAccConcatAgr LibAccNWAdv

def agrT : List Bool → List Bool → Nat
  | [], _ => 0
  | _ :: _, [] => 0
  | g :: G, t :: T => agrT G T + (match xor t g with | false => 1 | true => 0)

def wtT (a b : Nat) : List Bool → List Bool → Nat
  | [], _ => 1
  | _ :: _, [] => 1
  | g :: G, t :: T => (match xor t g with | false => b | true => a) * wtT a b G T

theorem sum_consL (g : List Bool → Nat) (c : Bool) : ∀ L : List (List Bool),
    sumS g (consL c L) = sumS (fun T => g (c :: T)) L
  | [] => rfl
  | T :: L => by
    show g (c :: T) + sumS g (consL c L) = g (c :: T) + sumS (fun T => g (c :: T)) L
    rw [sum_consL g c L]

/-- **The weights sum to (a+b)^N.** -/
theorem sum_wt (a b : Nat) : ∀ G : List Bool, sumS (wtT a b G) (cube G.length) = (a + b) ^ G.length
  | [] => rfl
  | g :: G => by
    show sumS (wtT a b (g :: G)) (consL false (cube G.length) ++ consL true (cube G.length)) = (a + b) ^ G.length * (a + b)
    rw [sumS_app', sum_consL, sum_consL]
    show sumS (fun T => (match xor false g with | false => b | true => a) * wtT a b G T) (cube G.length) +
        sumS (fun T => (match xor true g with | false => b | true => a) * wtT a b G T) (cube G.length) = _
    rw [sum_mul_l, sum_mul_l, sum_wt a b G]
    cases g with
    | false => show b * _ + a * _ = _; generalize (a + b) ^ G.length = P; lib_nat
    | true => show a * _ + b * _ = _; generalize (a + b) ^ G.length = P; lib_nat

theorem agr_le : ∀ (G T : List Bool), agrT G T ≤ G.length
  | [], _ => Nat.zero_le _
  | _ :: _, [] => Nat.zero_le _
  | g :: G, t :: T => by
    show agrT G T + (match xor t g with | false => 1 | true => 0) ≤ G.length + 1
    cases xor t g with
    | false => exact Nat.add_le_add_right (agr_le G T) 1
    | true => exact Nat.le_trans (agr_le G T) (Nat.le_succ _)

/-- **Tables agreeing in K places carry weight at least b^K a^J.** -/
theorem wt_lower (a b : Nat) (hab : a ≤ b) : ∀ (G T : List Bool), T.length = G.length →
    ∀ K J, K + J = G.length → K ≤ agrT G T → b ^ K * a ^ J ≤ wtT a b G T
  | [], [], _, K, J, hKJ, _ => by
    match K, J, hKJ with
    | 0, 0, _ => exact Nat.le_refl 1
  | [], _ :: _, h, _, _, _, _ => Nat.noConfusion h
  | _ :: _, [], h, _, _, _, _ => Nat.noConfusion h
  | g :: G, t :: T, hl, K, J, hKJ, hK => by
    have hl' : T.length = G.length := Nat.succ.inj hl
    have hag : agrT (g :: G) (t :: T) = agrT G T + (match xor t g with | false => 1 | true => 0) := rfl
    show b ^ K * a ^ J ≤ (match xor t g with | false => b | true => a) * wtT a b G T
    cases hx : xor t g with
    | false =>
      rw [hx] at hag
      match K, hKJ, hK with
      | 0, hKJ, _ =>
        match J, hKJ with
        | J' + 1, hKJ =>
          have ih := wt_lower a b hab G T hl' 0 J' (by
            have : 0 + J' + 1 = G.length + 1 := hKJ
            exact Nat.succ.inj this) (Nat.zero_le _)
          show b ^ 0 * (a ^ J' * a) ≤ b * wtT a b G T
          have e : b ^ 0 * (a ^ J' * a) = a * (b ^ 0 * a ^ J') := by generalize a ^ J' = P; show 1 * (P * a) = a * (1 * P); lib_nat
          rw [e]
          exact Nat.mul_le_mul hab ih
      | K' + 1, hKJ, hK =>
        have hK' : K' ≤ agrT G T := by
          rw [hag] at hK; exact Nat.le_of_succ_le_succ hK
        have ih := wt_lower a b hab G T hl' K' J (by
          have : K' + J + 1 = G.length + 1 := (by
            have e : K' + 1 + J = K' + J + 1 := by lib_nat
            exact e ▸ hKJ)
          exact Nat.succ.inj this) hK'
        show b ^ K' * b * a ^ J ≤ b * wtT a b G T
        have e : b ^ K' * b * a ^ J = b * (b ^ K' * a ^ J) := by generalize b ^ K' = P; generalize a ^ J = Q; lib_nat
        rw [e]
        exact Nat.mul_le_mul_left b ih
    | true =>
      rw [hx] at hag
      have hK2 : K ≤ agrT G T := by
        rw [hag] at hK; exact hK
      match J, hKJ with
      | 0, hKJ =>
        have e : K = G.length + 1 := hKJ
        have h1 : G.length + 1 ≤ agrT G T := e ▸ hK2
        exact absurd (Nat.le_trans h1 (agr_le G T)) (Nat.not_succ_le_self _)
      | J' + 1, hKJ =>
        have ih := wt_lower a b hab G T hl' K J' (Nat.succ.inj (hKJ : K + J' + 1 = G.length + 1)) hK2
        show b ^ K * (a ^ J' * a) ≤ a * wtT a b G T
        have e : b ^ K * (a ^ J' * a) = a * (b ^ K * a ^ J') := by generalize b ^ K = P; generalize a ^ J' = Q; lib_nat
        rw [e]
        exact Nat.mul_le_mul_left a ih

theorem cnt_le_sum (p : List Bool → Bool) (w : List Bool → Nat) (m : Nat) (hp : ∀ x, p x = true → m ≤ w x) :
    ∀ l : List (List Bool), cntT p l * m ≤ sumS w l
  | [] => by show 0 * m ≤ 0; rw [Nat.zero_mul]; exact Nat.le_refl 0
  | x :: l => by
    show (cntT p l + (match p x with | true => 1 | false => 0)) * m ≤ w x + sumS w l
    have ih := cnt_le_sum p w m hp l
    cases hx : p x with
    | true =>
      show (cntT p l + 1) * m ≤ w x + sumS w l
      rw [Nat.succ_mul, Nat.add_comm (cntT p l * m)]
      exact Nat.add_le_add (hp x hx) ih
    | false =>
      show (cntT p l + 0) * m ≤ w x + sumS w l
      rw [Nat.add_zero]; exact Nat.le_trans ih (Nat.le_add_left _ _)

def geB (K n : Nat) : Bool := match Nat.decLe K n with
  | isTrue _ => true
  | isFalse _ => false

theorem geB_le (K n : Nat) (h : geB K n = true) : K ≤ n := by
  unfold geB at h
  cases hd : Nat.decLe K n with
  | isTrue hh => exact hh
  | isFalse _ => rw [hd] at h; exact Bool.noConfusion h

theorem mem_len_cube' : ∀ (n : Nat) (T : List Bool), T ∈ cube n → T.length = n :=
  fun n T h => LibAccConcatPos.mem_len_cube n _ (LibAccEwAvg.all_cube n) T h

/-- **Tail count: few tables agree with G in K places.** -/
theorem tail_count (a b : Nat) (hab : a ≤ b) (G : List Bool) (K J : Nat) (hKJ : K + J = G.length) :
    cntT (fun T => geB K (agrT G T)) (cube G.length) * (b ^ K * a ^ J) ≤ (a + b) ^ G.length := by
  rw [← sum_wt a b G]
  refine cnt_le_sum' _ _ _ (cube G.length) (fun T hT hp => wt_lower a b hab G T (mem_len_cube' _ T hT) K J hKJ (geB_le _ _ hp))
where
  cnt_le_sum' (p : List Bool → Bool) (w : List Bool → Nat) (m : Nat) : ∀ l : List (List Bool),
      (∀ x, x ∈ l → p x = true → m ≤ w x) → cntT p l * m ≤ sumS w l
    | [], _ => by show 0 * m ≤ 0; rw [Nat.zero_mul]; exact Nat.le_refl 0
    | x :: l, hp => by
      show (cntT p l + (match p x with | true => 1 | false => 0)) * m ≤ w x + sumS w l
      have ih := cnt_le_sum' p w m l (fun y hy => hp y (List.Mem.tail _ hy))
      cases hx : p x with
      | true =>
        show (cntT p l + 1) * m ≤ w x + sumS w l
        rw [Nat.succ_mul, Nat.add_comm (cntT p l * m)]
        exact Nat.add_le_add (hp x (List.Mem.head _) hx) ih
      | false =>
        show (cntT p l + 0) * m ≤ w x + sumS w l
        rw [Nat.add_zero]; exact Nat.le_trans ih (Nat.le_add_left _ _)

theorem or_cnt {B : Type} (P : B → List Bool → Bool) (G : B) (Gs : List B) : ∀ l : List (List Bool),
    cntT (fun T => P G T || anyB (fun G => P G T) Gs) l ≤
      cntT (P G) l + cntT (fun T => anyB (fun G => P G T) Gs) l
  | [] => Nat.le_refl 0
  | x :: l => by
    show cntT _ l + (match (P G x || anyB (fun G => P G x) Gs) with | true => 1 | false => 0) ≤
      (cntT (P G) l + (match P G x with | true => 1 | false => 0)) +
        (cntT (fun T => anyB (fun G => P G T) Gs) l + (match anyB (fun G => P G x) Gs with | true => 1 | false => 0))
    have ih := or_cnt P G Gs l
    generalize cntT (fun T => P G T || anyB (fun G => P G T) Gs) l = w at ih ⊢
    generalize cntT (P G) l = u at ih ⊢
    generalize cntT (fun T => anyB (fun G => P G T) Gs) l = v at ih ⊢
    cases P G x <;> cases anyB (fun G => P G x) Gs
    · exact ih
    · show w + 1 ≤ u + 0 + (v + 1); exact Nat.le_trans (Nat.add_le_add_right ih 1) (Nat.le_of_eq (by lib_nat))
    · show w + 1 ≤ u + 1 + (v + 0); exact Nat.le_trans (Nat.add_le_add_right ih 1) (Nat.le_of_eq (by lib_nat))
    · show w + 1 ≤ u + 1 + (v + 1); exact Nat.le_trans (Nat.add_le_add_right ih 1) (Nat.le_trans (Nat.le_of_eq (by lib_nat)) (Nat.le_add_right _ 1))

theorem union_cnt {B : Type} (P : B → List Bool → Bool) : ∀ (Gs : List B) (l : List (List Bool)),
    cntT (fun T => anyB (fun G => P G T) Gs) l ≤ sumS (fun G => cntT (P G) l) Gs
  | [], l => by
    have : cntT (fun T => anyB (fun G => P G T) ([] : List B)) l = 0 := by
      induction l with
      | nil => rfl
      | cons x l ih => show cntT _ l + 0 = 0; rw [Nat.add_zero]; exact ih
    rw [this]; exact Nat.le_refl 0
  | G :: Gs, l => Nat.le_trans (or_cnt P G Gs l) (Nat.add_le_add_left (union_cnt P Gs l) _)

theorem cnt_lt_ex (p : List Bool → Bool) : ∀ l : List (List Bool), cntT p l < l.length → ∃ x, x ∈ l ∧ p x = false
  | [], h => absurd h (Nat.not_lt_zero _)
  | x :: l, h => by
    cases hx : p x with
    | false => exact ⟨x, List.Mem.head _, hx⟩
    | true =>
      have h' : cntT p l + 1 < l.length + 1 := by
        have e : cntT p (x :: l) = cntT p l + 1 := by show cntT p l + (match p x with | true => 1 | false => 0) = _; rw [hx]
        exact e ▸ h
      match cnt_lt_ex p l (Nat.lt_of_succ_lt_succ h') with
      | ⟨y, hy, hpy⟩ => exact ⟨y, List.Mem.tail _ hy, hpy⟩

/-- **A table far from every table of a list exists once the weighted union bound is below 2^N.** -/
theorem far_exists (a b : Nat) (hab : a ≤ b) (N K J : Nat) (hKJ : K + J = N) (Gs : List (List Bool))
    (hG : ∀ G, G ∈ Gs → G.length = N)
    (hsmall : Gs.length * (a + b) ^ N < 2 ^ N * (b ^ K * a ^ J)) :
    ∃ T, T ∈ cube N ∧ ∀ G, G ∈ Gs → agrT G T < K := by
  have hb : sumS (fun G => cntT (fun T => geB K (agrT G T)) (cube N)) Gs * (b ^ K * a ^ J) ≤ Gs.length * (a + b) ^ N := by
    induction Gs with
    | nil => show 0 * _ ≤ 0 * _; rw [Nat.zero_mul, Nat.zero_mul]; exact Nat.le_refl 0
    | cons G Gs ih =>
      have hGl := hG G (List.Mem.head _)
      have h1 := tail_count a b hab G K J (hGl ▸ hKJ)
      rw [hGl] at h1
      have h2 := ih (fun G' hG' => hG G' (List.Mem.tail _ hG')) (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.le_succ _)) hsmall)
      show (cntT (fun T => geB K (agrT G T)) (cube N) + sumS (fun G => cntT (fun T => geB K (agrT G T)) (cube N)) Gs) *
        (b ^ K * a ^ J) ≤ (Gs.length + 1) * (a + b) ^ N
      generalize cntT (fun T => geB K (agrT G T)) (cube N) = c at h1 ⊢
      generalize sumS (fun G => cntT (fun T => geB K (agrT G T)) (cube N)) Gs = s at h2 ⊢
      generalize b ^ K * a ^ J = W at h1 h2 ⊢
      generalize (a + b) ^ N = P at h1 h2 ⊢
      generalize Gs.length = n at h2 ⊢
      have e1 : (c + s) * W = c * W + s * W := by lib_nat
      have e2 : P + n * P = (n + 1) * P := by lib_nat
      rw [e1, ← e2]
      exact Nat.add_le_add h1 h2
  have hu := union_cnt (fun G T => geB K (agrT G T)) Gs (cube N)
  have hlt : cntT (fun T => anyB (fun G => geB K (agrT G T)) Gs) (cube N) < (cube N).length := by
    rw [len_cube]
    have h3 : cntT (fun T => anyB (fun G => geB K (agrT G T)) Gs) (cube N) * (b ^ K * a ^ J) < 2 ^ N * (b ^ K * a ^ J) :=
      Nat.lt_of_le_of_lt (Nat.le_trans (Nat.mul_le_mul_right _ hu) hb) hsmall
    cases Nat.decLt (cntT (fun T => anyB (fun G => geB K (agrT G T)) Gs) (cube N)) (2 ^ N) with
    | isTrue hh => exact hh
    | isFalse hh => exact absurd h3 (Nat.not_lt_of_le (Nat.mul_le_mul_right _ (Nat.ge_of_not_lt hh)))
  match cnt_lt_ex _ _ hlt with
  | ⟨T, hT, hf⟩ =>
    refine ⟨T, hT, fun G hGm => ?_⟩
    cases Nat.decLt (agrT G T) K with
    | isTrue h => exact h
    | isFalse h =>
      have hge : geB K (agrT G T) = true := by
        unfold geB; cases Nat.decLe K (agrT G T) with
        | isTrue _ => rfl
        | isFalse h' => exact absurd (Nat.ge_of_not_lt h) h'
      have ht := anyB_true' (fun G => geB K (agrT G T)) Gs G hGm hge
      rw [hf] at ht
      exact Bool.noConfusion ht
where
  anyB_true' {B : Type} (p : B → Bool) : ∀ (l : List B) (a : B), a ∈ l → p a = true → anyB p l = true
    | [], _, h, _ => nomatch h
    | b :: l, a, h, hp => by
      show (p b || anyB p l) = true
      cases h with
      | head => rw [hp]; rfl
      | tail _ h2 => rw [anyB_true' p l a h2 hp]; cases p b <;> rfl

end LibAccTailCount

#print axioms LibAccTailCount.sum_consL
#print axioms LibAccTailCount.sum_wt
#print axioms LibAccTailCount.agr_le
#print axioms LibAccTailCount.wt_lower
#print axioms LibAccTailCount.cnt_le_sum
#print axioms LibAccTailCount.geB_le
#print axioms LibAccTailCount.mem_len_cube'
#print axioms LibAccTailCount.tail_count
#print axioms LibAccTailCount.or_cnt
#print axioms LibAccTailCount.union_cnt
#print axioms LibAccTailCount.cnt_lt_ex
#print axioms LibAccTailCount.far_exists
