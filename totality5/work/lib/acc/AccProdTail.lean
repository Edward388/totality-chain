/-
  lib/acc/AccProdTail.lean — T46 shared library, P vs NP cell 4 (A3-EW), hardness amplification (II), step (a):
  a tail count for tuples of samples (the counting core of the nonuniform Goldreich–Levin decoder). For a finite list X
  and a predicate g (good/bad), weight a sample by a if good and b if bad (a ≤ b); over all tuples of length t the weights
  multiply to (Σ_X w)^t, and a tuple with at least K bad samples weighs at least b^K·a^J (K + J = t). So
  #{τ : #bad(τ) ≥ K}·b^K·a^J ≤ (a·G + b·B)^t, G and B the numbers of good and bad samples. A union over a list of
  predicates gives one tuple whose bad count is below K for all of them (a nonuniform advice choice, by finite search).
    cntG, sumG, tupL, wtP, badN, sum_tup, len_tup, bad_le, wt_low, prod_tail, prod_union
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccScanParam

namespace LibAccProdTail
open LibAccTailCount LibAccTailParam

variable {α β : Type}

def cntG (p : α → Bool) : List α → Nat
  | [] => 0
  | a :: l => cntG p l + (match p a with | true => 1 | false => 0)

def sumG (w : α → Nat) : List α → Nat
  | [] => 0
  | a :: l => w a + sumG w l

def consT (x : α) : List (List α) → List (List α)
  | [] => []
  | τ :: L => (x :: τ) :: consT x L

def catT (X : List α) (L : List (List α)) : List (List α) := match X with
  | [] => []
  | x :: X' => consT x L ++ catT X' L

/-- All tuples of length t over X. -/
def tupL (X : List α) : Nat → List (List α)
  | 0 => [[]]
  | t + 1 => catT X (tupL X t)

def wtP (w : α → Nat) : List α → Nat
  | [] => 1
  | x :: τ => w x * wtP w τ

def badN (g : α → Bool) : List α → Nat
  | [] => 0
  | x :: τ => badN g τ + (match g x with | true => 0 | false => 1)

theorem sumG_app (w : α → Nat) : ∀ (L L' : List α), sumG w (L ++ L') = sumG w L + sumG w L'
  | [], L' => (Nat.zero_add _).symm
  | a :: L, L' => by
    show w a + sumG w (L ++ L') = (w a + sumG w L) + sumG w L'
    rw [sumG_app w L L', Nat.add_assoc]

theorem sum_consT (w : List α → Nat) (x : α) : ∀ L : List (List α), sumG w (consT x L) = sumG (fun τ => w (x :: τ)) L
  | [] => rfl
  | τ :: L => by
    show w (x :: τ) + sumG w (consT x L) = w (x :: τ) + sumG (fun τ => w (x :: τ)) L
    rw [sum_consT w x L]

theorem sumG_mul (c : Nat) (w : List α → Nat) : ∀ L : List (List α), sumG (fun τ => c * w τ) L = c * sumG w L
  | [] => (Nat.mul_zero c).symm
  | τ :: L => by
    show c * w τ + sumG (fun τ => c * w τ) L = c * (w τ + sumG w L)
    rw [sumG_mul c w L, Nat.left_distrib]

theorem sum_catT (w : α → Nat) (L : List (List α)) : ∀ X : List α,
    sumG (wtP w) (catT X L) = sumG w X * sumG (wtP w) L
  | [] => (Nat.zero_mul _).symm
  | x :: X => by
    show sumG (wtP w) (consT x L ++ catT X L) = (w x + sumG w X) * sumG (wtP w) L
    rw [sumG_app, sum_consT, sum_catT w L X]
    show sumG (fun τ => w x * wtP w τ) L + _ = _
    rw [sumG_mul, Nat.right_distrib']
where
  Nat.right_distrib' {a b c : Nat} : (a + b) * c = a * c + b * c := by
    induction c with
    | zero => rfl
    | succ c ih => show (a + b) * c + (a + b) = a * c + a + (b * c + b); rw [ih]; lib_nat

/-- **The weights of all tuples multiply out.** -/
theorem sum_tup (w : α → Nat) (X : List α) : ∀ t, sumG (wtP w) (tupL X t) = sumG w X ^ t
  | 0 => by show wtP w [] + 0 = 1; rfl
  | t + 1 => by
    show sumG (wtP w) (catT X (tupL X t)) = sumG w X ^ t * sumG w X
    rw [sum_catT, sum_tup w X t, Nat.mul_comm]

theorem len_consT (x : α) : ∀ L : List (List α), (consT x L).length = L.length
  | [] => rfl
  | _ :: L => congrArg (· + 1) (len_consT x L)

theorem mem_len_tup (X : List α) : ∀ (t : Nat) (τ : List α), τ ∈ tupL X t → τ.length = t
  | 0, τ, h => by
    cases h with
    | head => rfl
    | tail _ h2 => exact nomatch h2
  | t + 1, τ, h => by
    have aux : ∀ (Y : List α) (L : List (List α)), (∀ σ, σ ∈ L → σ.length = t) → τ ∈ catT Y L → τ.length = t + 1 := by
      intro Y L hL
      induction Y with
      | nil => intro h; exact nomatch h
      | cons x Y ih =>
        intro h
        cases LibAccNWPolys.mem_app' τ _ _ h with
        | inl h1 =>
          have aux2 : ∀ L' : List (List α), (∀ σ, σ ∈ L' → σ.length = t) → τ ∈ consT x L' → τ.length = t + 1 := by
            intro L'
            induction L' with
            | nil => intro _ h; exact nomatch h
            | cons σ L' ih2 =>
              intro hL' h
              cases h with
              | head => exact congrArg (· + 1) (hL' σ (List.Mem.head _))
              | tail _ h3 => exact ih2 (fun s hs => hL' s (List.Mem.tail _ hs)) h3
          exact aux2 L hL h1
        | inr h1 => exact ih h1
    exact aux X (tupL X t) (mem_len_tup X t) h

theorem bad_le (g : α → Bool) : ∀ τ : List α, badN g τ ≤ τ.length
  | [] => Nat.le_refl 0
  | x :: τ => by
    show badN g τ + (match g x with | true => 0 | false => 1) ≤ τ.length + 1
    cases g x with
    | true => exact Nat.le_trans (bad_le g τ) (Nat.le_succ _)
    | false => exact Nat.add_le_add_right (bad_le g τ) 1

/-- **A tuple with K bad samples weighs at least b^K a^J.** -/
theorem wt_low (g : α → Bool) (a b : Nat) (hab : a ≤ b) : ∀ (τ : List α) (K J : Nat), K + J = τ.length → K ≤ badN g τ →
    b ^ K * a ^ J ≤ wtP (fun x => match g x with | true => a | false => b) τ
  | [], K, J, hKJ, _ => by
    match K, J, hKJ with
    | 0, 0, _ => exact Nat.le_refl 1
  | x :: τ, K, J, hKJ, hK => by
    show b ^ K * a ^ J ≤ (match g x with | true => a | false => b) * wtP _ τ
    have hbad : badN g (x :: τ) = badN g τ + (match g x with | true => 0 | false => 1) := rfl
    cases hx : g x with
    | true =>
      rw [hx] at hbad
      have hK2 : K ≤ badN g τ := by rw [hbad] at hK; exact hK
      match J, hKJ with
      | 0, hKJ =>
        have e : K = τ.length + 1 := hKJ
        have h3 : τ.length + 1 ≤ badN g τ := by rw [← e]; exact hK2
        exact absurd (Nat.le_trans h3 (bad_le g τ)) (Nat.not_succ_le_self _)
      | J' + 1, hKJ =>
        have ih := wt_low g a b hab τ K J' (Nat.succ.inj (hKJ : K + J' + 1 = τ.length + 1)) hK2
        show b ^ K * (a ^ J' * a) ≤ a * wtP _ τ
        have e : b ^ K * (a ^ J' * a) = a * (b ^ K * a ^ J') := by generalize b ^ K = P; generalize a ^ J' = Q; lib_nat
        rw [e]; exact Nat.mul_le_mul_left a ih
    | false =>
      rw [hx] at hbad
      match K, hKJ, hK with
      | 0, hKJ, _ =>
        match J, hKJ with
        | J' + 1, hKJ =>
          have ih := wt_low g a b hab τ 0 J' (by
            have : 0 + J' + 1 = τ.length + 1 := hKJ
            exact Nat.succ.inj this) (Nat.zero_le _)
          show b ^ 0 * (a ^ J' * a) ≤ b * wtP _ τ
          have e : b ^ 0 * (a ^ J' * a) = a * (b ^ 0 * a ^ J') := by generalize a ^ J' = P; show 1 * (P * a) = a * (1 * P); lib_nat
          rw [e]; exact Nat.mul_le_mul hab ih
      | K' + 1, hKJ, hK =>
        have hK' : K' ≤ badN g τ := by rw [hbad] at hK; exact Nat.le_of_succ_le_succ hK
        have ih := wt_low g a b hab τ K' J (by
          have e : K' + 1 + J = K' + J + 1 := by lib_nat
          rw [e] at hKJ
          exact Nat.succ.inj hKJ) hK'
        show b ^ K' * b * a ^ J ≤ b * wtP _ τ
        have e : b ^ K' * b * a ^ J = b * (b ^ K' * a ^ J) := by generalize b ^ K' = P; generalize a ^ J = Q; lib_nat
        rw [e]; exact Nat.mul_le_mul_left b ih

def geG (K n : Nat) : Bool := match Nat.decLe K n with
  | isTrue _ => true
  | isFalse _ => false

theorem geG_le (K n : Nat) (h : geG K n = true) : K ≤ n := by
  unfold geG at h
  cases hd : Nat.decLe K n with
  | isTrue hh => exact hh
  | isFalse _ => rw [hd] at h; exact Bool.noConfusion h

theorem cnt_le_sumG (p : List α → Bool) (w : List α → Nat) (m : Nat) : ∀ L : List (List α),
    (∀ x, x ∈ L → p x = true → m ≤ w x) → cntG p L * m ≤ sumG w L
  | [], _ => by show 0 * m ≤ 0; rw [Nat.zero_mul]; exact Nat.le_refl 0
  | x :: L, hp => by
    show (cntG p L + (match p x with | true => 1 | false => 0)) * m ≤ w x + sumG w L
    have ih := cnt_le_sumG p w m L (fun y hy => hp y (List.Mem.tail _ hy))
    cases hx : p x with
    | true =>
      show (cntG p L + 1) * m ≤ w x + sumG w L
      rw [Nat.succ_mul, Nat.add_comm (cntG p L * m)]
      exact Nat.add_le_add (hp x (List.Mem.head _) hx) ih
    | false =>
      show (cntG p L + 0) * m ≤ w x + sumG w L
      rw [Nat.add_zero]; exact Nat.le_trans ih (Nat.le_add_left _ _)

theorem sumG_split (g : α → Bool) (a b : Nat) : ∀ X : List α,
    sumG (fun x => match g x with | true => a | false => b) X = a * cntG g X + b * cntG (fun x => !g x) X
  | [] => rfl
  | x :: X => by
    show (match g x with | true => a | false => b) + sumG _ X =
      a * (cntG g X + (match g x with | true => 1 | false => 0)) + b * (cntG (fun x => !g x) X + (match (!g x) with | true => 1 | false => 0))
    rw [sumG_split g a b X]
    generalize cntG g X = u; generalize cntG (fun x => !g x) X = v
    cases g x
    · show b + (a * u + b * v) = a * (u + 0) + b * (v + 1); lib_nat
    · show a + (a * u + b * v) = a * (u + 1) + b * (v + 0); lib_nat

/-- **Tail count for tuples.** -/
theorem prod_tail (g : α → Bool) (a b : Nat) (hab : a ≤ b) (X : List α) (t K J : Nat) (hKJ : K + J = t) :
    cntG (fun τ => geG K (badN g τ)) (tupL X t) * (b ^ K * a ^ J) ≤
      (a * cntG g X + b * cntG (fun x => !g x) X) ^ t := by
  rw [← sumG_split g a b X, ← sum_tup]
  exact cnt_le_sumG _ _ _ _ (fun τ hτ hp =>
    wt_low g a b hab τ K J ((mem_len_tup X t τ hτ).symm ▸ hKJ) (geG_le _ _ hp))

theorem len_catT (L : List (List α)) : ∀ X : List α, (catT X L).length = X.length * L.length
  | [] => (Nat.zero_mul _).symm
  | x :: X => by
    show (consT x L ++ catT X L).length = (X.length + 1) * L.length
    rw [LibAccCodeCost.len_app, len_consT, len_catT L X, Nat.succ_mul, Nat.add_comm]

theorem len_tup (X : List α) : ∀ t, (tupL X t).length = X.length ^ t
  | 0 => rfl
  | t + 1 => by
    show (catT X (tupL X t)).length = X.length ^ t * X.length
    rw [len_catT, len_tup X t, Nat.mul_comm]

def anyG (p : β → Bool) : List β → Bool
  | [] => false
  | a :: l => p a || anyG p l

theorem union_cntG {β : Type} (P : β → List α → Bool) : ∀ (gs : List β) (L : List (List α)),
    cntG (fun τ => anyG (fun g => P g τ) gs) L ≤ sumG (fun g => cntG (P g) L) gs
  | [], L => by
    have : cntG (fun τ => anyG (fun g => P g τ) ([] : List β)) L = 0 := by
      induction L with
      | nil => rfl
      | cons x L ih => show cntG _ L + 0 = 0; rw [Nat.add_zero]; exact ih
    rw [this]; exact Nat.le_refl 0
  | g :: gs, L => Nat.le_trans (or_cntG P g gs L) (Nat.add_le_add_left (union_cntG P gs L) _)
where
  or_cntG (P : β → List α → Bool) (g : β) (gs : List β) : ∀ L : List (List α),
      cntG (fun τ => P g τ || anyG (fun g => P g τ) gs) L ≤ cntG (P g) L + cntG (fun τ => anyG (fun g => P g τ) gs) L
    | [] => Nat.le_refl 0
    | x :: L => by
      show cntG _ L + (match (P g x || anyG (fun g => P g x) gs) with | true => 1 | false => 0) ≤
        (cntG (P g) L + (match P g x with | true => 1 | false => 0)) +
          (cntG (fun τ => anyG (fun g => P g τ) gs) L + (match anyG (fun g => P g x) gs with | true => 1 | false => 0))
      have ih := or_cntG P g gs L
      generalize cntG (fun τ => P g τ || anyG (fun g => P g τ) gs) L = w at ih ⊢
      generalize cntG (P g) L = u at ih ⊢
      generalize cntG (fun τ => anyG (fun g => P g τ) gs) L = v at ih ⊢
      cases P g x <;> cases anyG (fun g => P g x) gs
      · exact ih
      · show w + 1 ≤ u + 0 + (v + 1); exact Nat.le_trans (Nat.add_le_add_right ih 1) (Nat.le_of_eq (by lib_nat))
      · show w + 1 ≤ u + 1 + (v + 0); exact Nat.le_trans (Nat.add_le_add_right ih 1) (Nat.le_of_eq (by lib_nat))
      · show w + 1 ≤ u + 1 + (v + 1); exact Nat.le_trans (Nat.add_le_add_right ih 1) (Nat.le_trans (Nat.le_of_eq (by lib_nat)) (Nat.le_add_right _ 1))

theorem cntG_lt_ex (p : List α → Bool) : ∀ L : List (List α), cntG p L < L.length → ∃ x, x ∈ L ∧ p x = false
  | [], h => absurd h (Nat.not_lt_zero _)
  | x :: L, h => by
    cases hx : p x with
    | false => exact ⟨x, List.Mem.head _, hx⟩
    | true =>
      have e : cntG p (x :: L) = cntG p L + 1 := by show cntG p L + (match p x with | true => 1 | false => 0) = _; rw [hx]
      have h' : cntG p L + 1 < L.length + 1 := by rw [← e]; exact h
      match cntG_lt_ex p L (Nat.lt_of_succ_lt_succ h') with
      | ⟨y, hy, hpy⟩ => exact ⟨y, List.Mem.tail _ hy, hpy⟩

theorem anyG_true {β : Type} (p : β → Bool) : ∀ (l : List β) (a : β), a ∈ l → p a = true → anyG p l = true
  | [], _, h, _ => nomatch h
  | b :: l, a, h, hp => by
    show (p b || anyG p l) = true
    cases h with
    | head => rw [hp]; rfl
    | tail _ h2 => rw [anyG_true p l a h2 hp]; cases p b <;> rfl

/-- **One advice tuple good for every predicate of a list.** -/
theorem prod_union (gs : List (α → Bool)) (a b : Nat) (hab : a ≤ b) (X : List α) (t K J Wt : Nat) (hKJ : K + J = t)
    (hW : ∀ g, g ∈ gs → a * cntG g X + b * cntG (fun x => !g x) X ≤ Wt)
    (hsmall : gs.length * Wt ^ t < X.length ^ t * (b ^ K * a ^ J)) :
    ∃ τ, τ ∈ tupL X t ∧ ∀ g, g ∈ gs → badN g τ < K := by
  have hb : sumG (fun g => cntG (fun τ => geG K (badN g τ)) (tupL X t)) gs * (b ^ K * a ^ J) ≤ gs.length * Wt ^ t := by
    induction gs with
    | nil => show 0 * _ ≤ 0 * _; rw [Nat.zero_mul, Nat.zero_mul]; exact Nat.le_refl 0
    | cons g gs ih =>
      have h1 := Nat.le_trans (prod_tail g a b hab X t K J hKJ) (pow_le_pow_l _ _ t (hW g (List.Mem.head _)))
      have h2 := ih (fun g' hg' => hW g' (List.Mem.tail _ hg')) (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.le_succ _)) hsmall)
      show (cntG (fun τ => geG K (badN g τ)) (tupL X t) + sumG (fun g => cntG (fun τ => geG K (badN g τ)) (tupL X t)) gs) *
        (b ^ K * a ^ J) ≤ (gs.length + 1) * Wt ^ t
      generalize cntG (fun τ => geG K (badN g τ)) (tupL X t) = c at h1 ⊢
      generalize sumG (fun g => cntG (fun τ => geG K (badN g τ)) (tupL X t)) gs = s at h2 ⊢
      generalize b ^ K * a ^ J = W at h1 h2 ⊢
      generalize Wt ^ t = P at h1 h2 ⊢
      generalize gs.length = n at h2 ⊢
      have e1 : (c + s) * W = c * W + s * W := by lib_nat
      have e2 : P + n * P = (n + 1) * P := by lib_nat
      rw [e1, ← e2]
      exact Nat.add_le_add h1 h2
  have hu := union_cntG (fun g τ => geG K (badN g τ)) gs (tupL X t)
  have hlt : cntG (fun τ => anyG (fun g => geG K (badN g τ)) gs) (tupL X t) < (tupL X t).length := by
    rw [len_tup]
    have h3 : cntG (fun τ => anyG (fun g => geG K (badN g τ)) gs) (tupL X t) * (b ^ K * a ^ J) < X.length ^ t * (b ^ K * a ^ J) :=
      Nat.lt_of_le_of_lt (Nat.le_trans (Nat.mul_le_mul_right _ hu) hb) hsmall
    cases Nat.decLt (cntG (fun τ => anyG (fun g => geG K (badN g τ)) gs) (tupL X t)) (X.length ^ t) with
    | isTrue hh => exact hh
    | isFalse hh => exact absurd h3 (Nat.not_lt_of_le (Nat.mul_le_mul_right _ (Nat.ge_of_not_lt hh)))
  match cntG_lt_ex _ _ hlt with
  | ⟨τ, hτ, hf⟩ =>
    refine ⟨τ, hτ, fun g hg => ?_⟩
    cases Nat.decLt (badN g τ) K with
    | isTrue h => exact h
    | isFalse h =>
      have hge : geG K (badN g τ) = true := by
        unfold geG; cases Nat.decLe K (badN g τ) with
        | isTrue _ => rfl
        | isFalse h' => exact absurd (Nat.ge_of_not_lt h) h'
      have ht := anyG_true (fun g => geG K (badN g τ)) gs g hg hge
      rw [hf] at ht
      exact Bool.noConfusion ht
where
  pow_le_pow_l (x y : Nat) : ∀ n, x ≤ y → x ^ n ≤ y ^ n
    | 0, _ => Nat.le_refl 1
    | n + 1, h => Nat.mul_le_mul (pow_le_pow_l x y n h) h

end LibAccProdTail

#print axioms LibAccProdTail.sumG_app
#print axioms LibAccProdTail.sum_consT
#print axioms LibAccProdTail.sumG_mul
#print axioms LibAccProdTail.sum_catT
#print axioms LibAccProdTail.sum_tup
#print axioms LibAccProdTail.len_consT
#print axioms LibAccProdTail.mem_len_tup
#print axioms LibAccProdTail.bad_le
#print axioms LibAccProdTail.wt_low
#print axioms LibAccProdTail.geG_le
#print axioms LibAccProdTail.cnt_le_sumG
#print axioms LibAccProdTail.sumG_split
#print axioms LibAccProdTail.prod_tail
#print axioms LibAccProdTail.len_catT
#print axioms LibAccProdTail.len_tup
#print axioms LibAccProdTail.union_cntG
#print axioms LibAccProdTail.cntG_lt_ex
#print axioms LibAccProdTail.anyG_true
#print axioms LibAccProdTail.prod_union
