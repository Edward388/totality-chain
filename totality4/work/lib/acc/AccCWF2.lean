import lib.acc.AccCW4
/-
  lib/acc/AccCWF2.lean — T46 shared library, P vs NP cell 5' (round 328, wall W56: two-level restriction). Chevalley–
  Warning over F_2. sumB N g = Σ_{x ∈ {0,1}^N} g x. If g ignores some x_j (j < N), the sum is even (vanishB); square
  monomials (AccCW1 terms) in fewer than N variables sum to 0 mod 2 (termsB_vanish). Since 1 + f ≡ [f ≡ 0] (mod 2),
  Π_{i<r} (1 + f_i) has length ≤ Σ d_i and its sum over the cube is the number of common zeros mod 2 (cwB_sum). The
  zero vector is a zero when the f_i have no constant term, so a finite search finds a nonzero one (cwB_gen): if
  Σ_{i<r} d_i < N there is a nonzero x ∈ {0,1}^N with f_i(x) ≡ 0 (mod 2) for all i < r.
    sumB, sumB_congr, vanishB, sumB_add, sumB_zero, termB_vanish, termsB_vanish, sumB_md, cong2b, indB, sumE, polyH,
    polyHV, evL_polyH, lenLe_polyH, cwB_sum, allH, polyH_md, allH_ext, allH_zero, allH_spec, indH, srchAnyB, srchNZB,
    anyB_none, nzB_none, Bin, upd_bin, anyB_some, nzB_some, cwB_gen
  Lean 4 core only, proofs by hand, no axioms.
-/
namespace LibAccCWF2
open LibMod
open LibAccCW1 (upd agree Indep upd_agree upd_top upd_ext prodL_agree evT evL lenOK miss)
open LibAccCW2 (mulL evL_mul lenLe lenLe_mul lenLe_ok)
open LibAccCW3 (upd_at upd_off)
open LibAccCW4 (posL evL_ext evL_zeroL)

def sumB : Nat → ((Nat → Nat) → Nat) → Nat
  | 0, g => g (fun _ => 0)
  | N + 1, g => sumB N (fun x => g (upd x N 0)) + sumB N (fun x => g (upd x N 1))

theorem sumB_congr : ∀ N (g h : (Nat → Nat) → Nat), (∀ x, g x = h x) → sumB N g = sumB N h
  | 0, g, h, e => e _
  | N + 1, g, h, e => by
    show sumB N (fun x => g (upd x N 0)) + sumB N (fun x => g (upd x N 1))
      = sumB N (fun x => h (upd x N 0)) + sumB N (fun x => h (upd x N 1))
    rw [sumB_congr N _ (fun x => h (upd x N 0)) (fun x => e _), sumB_congr N _ (fun x => h (upd x N 1)) (fun x => e _)]

/-- **If g ignores x_j (j < N), then Σ_{x ∈ {0,1}^N} g x is even.** -/
theorem vanishB : ∀ N (j : Nat) (g : (Nat → Nat) → Nat), j < N → Indep j g → md 2 (sumB N g) = 0
  | 0, j, _, hj, _ => absurd hj (Nat.not_lt_zero j)
  | N + 1, j, g, hj, hg => by
    show md 2 (sumB N (fun x => g (upd x N 0)) + sumB N (fun x => g (upd x N 1))) = 0
    match Nat.lt_or_ge j N with
    | .inl hl =>
      have i0 := vanishB N j (fun x => g (upd x N 0)) hl (fun x y h => hg _ _ (upd_agree j N 0 x y h))
      have i1 := vanishB N j (fun x => g (upd x N 1)) hl (fun x y h => hg _ _ (upd_agree j N 1 x y h))
      rw [md_add (by decide : 0 < 2), i0, i1]; rfl
    | .inr hg' =>
      have e : j = N := Nat.le_antisymm (Nat.le_of_lt_succ hj) hg'
      subst e
      rw [sumB_congr j (fun x => g (upd x j 1)) (fun x => g (upd x j 0)) (fun x => hg _ _ (upd_top j 1 0 x))]
      generalize sumB j (fun x => g (upd x j 0)) = A
      rw [show A + A = 0 + 2 * A by lib_nat, md_add_mul (by decide : 0 < 2)]; rfl

theorem sumB_add : ∀ N (g h : (Nat → Nat) → Nat), sumB N (fun x => g x + h x) = sumB N g + sumB N h
  | 0, _, _ => rfl
  | N + 1, g, h => by
    show sumB N (fun x => g (upd x N 0) + h (upd x N 0)) + sumB N (fun x => g (upd x N 1) + h (upd x N 1))
      = (sumB N (fun x => g (upd x N 0)) + sumB N (fun x => g (upd x N 1)))
        + (sumB N (fun x => h (upd x N 0)) + sumB N (fun x => h (upd x N 1)))
    rw [sumB_add N (fun x => g (upd x N 0)) (fun x => h (upd x N 0)), sumB_add N (fun x => g (upd x N 1)) (fun x => h (upd x N 1))]
    generalize sumB N (fun x => g (upd x N 0)) = a
    generalize sumB N (fun x => g (upd x N 1)) = b
    generalize sumB N (fun x => h (upd x N 0)) = c
    generalize sumB N (fun x => h (upd x N 1)) = d
    lib_nat

theorem sumB_zero : ∀ N, sumB N (fun _ => 0) = 0
  | 0 => rfl
  | N + 1 => by
    show sumB N (fun _ => 0) + sumB N (fun _ => 0) = 0
    rw [sumB_zero N]

theorem termB_vanish (N : Nat) (t : Prod Nat (List Nat)) (h : t.2.length < N) : md 2 (sumB N (evT t)) = 0 :=
  match miss N t.2 h with
  | ⟨j, hj, hm⟩ => vanishB N j (evT t) hj (fun x y hxy => by
      show t.1 * LibAccCW1.prodL x t.2 = t.1 * LibAccCW1.prodL y t.2
      rw [prodL_agree j x y hxy t.2 hm])

theorem termsB_vanish (N : Nat) : ∀ ts, lenOK N ts → md 2 (sumB N (evL ts)) = 0
  | [], _ => by rw [show sumB N (evL []) = sumB N (fun _ => 0) from rfl, sumB_zero]; rfl
  | t :: ts, ⟨h1, h2⟩ => by
    rw [show sumB N (evL (t :: ts)) = sumB N (fun x => evT t x + evL ts x) from rfl, sumB_add,
      md_add (by decide : 0 < 2), termB_vanish N t h1, termsB_vanish N ts h2]; rfl

theorem cong2b (a b a' b' : Nat) (ha : md 2 a = md 2 a') (hb : md 2 b = md 2 b') : md 2 (a + b) = md 2 (a' + b') := by
  rw [md_add (by decide : 0 < 2) a b, ha, hb, ← md_add (by decide : 0 < 2) a' b']

theorem sumB_md : ∀ N (g : (Nat → Nat) → Nat), md 2 (sumB N g) = md 2 (sumB N (fun x => md 2 (g x)))
  | 0, _ => (md_md (by decide : 0 < 2) _).symm
  | N + 1, g => cong2b _ _ _ _ (sumB_md N _) (sumB_md N _)

/-- 1 + f ≡ [f ≡ 0] (mod 2). -/
theorem indB (f : Nat) : md 2 (1 + f) = cond (Nat.beq (md 2 f) 0) 1 0 := by
  rw [md_add (by decide : 0 < 2)]
  have hl := md_lt (by decide : 0 < 2) f
  generalize md 2 f = r at hl
  match r, hl with
  | 0, _ => rfl
  | 1, _ => rfl
  | k + 2, hk => exact absurd hk (fun e => Nat.not_lt_zero k (Nat.lt_of_add_lt_add_right (show k + 2 < 0 + 2 from e)))

def sumE (d : Nat → Nat) : Nat → Nat
  | 0 => 0
  | r + 1 => sumE d r + d r

def polyH (f : Nat → List (Prod Nat (List Nat))) : Nat → List (Prod Nat (List Nat))
  | 0 => [(1, [])]
  | r + 1 => mulL (polyH f r) ((1, []) :: f r)

def polyHV (f : Nat → List (Prod Nat (List Nat))) (x : Nat → Nat) : Nat → Nat
  | 0 => 1
  | r + 1 => polyHV f x r * (1 + evL (f r) x)

theorem evL_polyH (f : Nat → List (Prod Nat (List Nat))) (x : Nat → Nat) : ∀ r, evL (polyH f r) x = polyHV f x r
  | 0 => rfl
  | r + 1 => by
    show evL (mulL (polyH f r) ((1, []) :: f r)) x = _
    rw [evL_mul, evL_polyH f x r]
    show polyHV f x r * (1 * 1 + evL (f r) x) = _
    rw [Nat.mul_one]; rfl

theorem lenLe_polyH (f : Nat → List (Prod Nat (List Nat))) (d : Nat → Nat) (hd : ∀ i, lenLe (d i) (f i)) :
    ∀ r, lenLe (sumE d r) (polyH f r)
  | 0 => ⟨Nat.le_refl 0, trivial⟩
  | r + 1 => lenLe_mul _ _ _ _ (lenLe_polyH f d hd r) ⟨Nat.zero_le _, hd r⟩

theorem cwB_sum (f : Nat → List (Prod Nat (List Nat))) (d : Nat → Nat) (hd : ∀ i, lenLe (d i) (f i)) (N r : Nat)
    (h : sumE d r < N) : md 2 (sumB N (fun x => polyHV f x r)) = 0 := by
  rw [sumB_congr N (fun x => polyHV f x r) (evL (polyH f r)) (fun x => (evL_polyH f x r).symm)]
  exact termsB_vanish N _ (lenLe_ok _ N h _ (lenLe_polyH f d hd r))

def allH (f : Nat → List (Prod Nat (List Nat))) (x : Nat → Nat) : Nat → Bool
  | 0 => true
  | r + 1 => allH f x r && Nat.beq (md 2 (evL (f r) x)) 0

theorem polyH_md (f : Nat → List (Prod Nat (List Nat))) (x : Nat → Nat) : ∀ r, md 2 (polyHV f x r) = cond (allH f x r) 1 0
  | 0 => rfl
  | r + 1 => by
    show md 2 (polyHV f x r * (1 + evL (f r) x)) = cond (allH f x r && Nat.beq (md 2 (evL (f r) x)) 0) 1 0
    rw [md_mul (by decide : 0 < 2), polyH_md f x r, indB]
    cases allH f x r <;> cases Nat.beq (md 2 (evL (f r) x)) 0 <;> rfl

theorem allH_ext (f : Nat → List (Prod Nat (List Nat))) (x y : Nat → Nat) (h : ∀ i, x i = y i) :
    ∀ r, allH f x r = allH f y r
  | 0 => rfl
  | r + 1 => by
    show (allH f x r && Nat.beq (md 2 (evL (f r) x)) 0) = (allH f y r && Nat.beq (md 2 (evL (f r) y)) 0)
    rw [allH_ext f x y h r, evL_ext x y h]

theorem allH_zero (f : Nat → List (Prod Nat (List Nat))) (hp : ∀ i, posL (f i)) : ∀ r, allH f (fun _ => 0) r = true
  | 0 => rfl
  | r + 1 => by
    show (allH f (fun _ => 0) r && Nat.beq (md 2 (evL (f r) (fun _ => 0))) 0) = true
    rw [allH_zero f hp r, evL_zeroL (f r) (hp r)]; rfl

theorem allH_spec (f : Nat → List (Prod Nat (List Nat))) (x : Nat → Nat) : ∀ r, allH f x r = true →
    ∀ i, i < r → md 2 (evL (f i) x) = 0
  | 0, _, i, hi => absurd hi (Nat.not_lt_zero i)
  | r + 1, h, i, hi => by
    have q : (allH f x r && Nat.beq (md 2 (evL (f r) x)) 0) = true := h
    cases ha : allH f x r
    · rw [ha] at q; exact Bool.noConfusion q
    · rw [ha] at q
      match Nat.lt_or_ge i r with
      | .inl hl => exact allH_spec f x r ha i hl
      | .inr hg =>
        have e : i = r := Nat.le_antisymm (Nat.le_of_lt_succ hi) hg
        rw [e]; exact Nat.eq_of_beq_eq_true q

def indH (f : Nat → List (Prod Nat (List Nat))) (r : Nat) (x : Nat → Nat) : Nat := cond (allH f x r) 1 0

def srchAnyB : Nat → ((Nat → Nat) → Nat) → Option (Nat → Nat)
  | 0, g => cond (Nat.beq (g (fun _ => 0)) 0) none (some (fun _ => 0))
  | N + 1, g =>
    match srchAnyB N (fun x => g (upd x N 1)) with
    | some x => some (upd x N 1)
    | none =>
      match srchAnyB N (fun x => g (upd x N 0)) with
      | some x => some (upd x N 0)
      | none => none

def srchNZB : Nat → ((Nat → Nat) → Nat) → Option (Nat → Nat)
  | 0, _ => none
  | N + 1, g =>
    match srchAnyB N (fun x => g (upd x N 1)) with
    | some x => some (upd x N 1)
    | none =>
      match srchNZB N (fun x => g (upd x N 0)) with
      | some x => some (upd x N 0)
      | none => none

theorem anyB_none : ∀ N (g : (Nat → Nat) → Nat), srchAnyB N g = none → sumB N g = 0
  | 0, g, h => by
    have q : cond (Nat.beq (g (fun _ => 0)) 0) none (some (fun _ => 0)) = none := h
    cases hb : Nat.beq (g (fun _ => 0)) 0
    · rw [hb] at q
      exact absurd (show (some (fun _ => 0) : Option (Nat → Nat)) = none from q) (fun e => nomatch e)
    · exact Nat.eq_of_beq_eq_true hb
  | N + 1, g, h => by
    show sumB N (fun x => g (upd x N 0)) + sumB N (fun x => g (upd x N 1)) = 0
    revert h
    show (match srchAnyB N (fun x => g (upd x N 1)) with
      | some x => some (upd x N 1)
      | none => match srchAnyB N (fun x => g (upd x N 0)) with
        | some x => some (upd x N 0)
        | none => none) = none → _
    cases h1 : srchAnyB N (fun x => g (upd x N 1)) with
    | some y => intro h; exact absurd (show some (upd y N 1) = none from h) (fun e => nomatch e)
    | none =>
      cases h0 : srchAnyB N (fun x => g (upd x N 0)) with
      | some y => intro h; exact absurd (show some (upd y N 0) = none from h) (fun e => nomatch e)
      | none =>
        intro _
        rw [anyB_none N _ h0, anyB_none N _ h1]

theorem nzB_none : ∀ N (g : (Nat → Nat) → Nat), (∀ x y, (∀ i, x i = y i) → g x = g y) →
    srchNZB N g = none → sumB N g = g (fun _ => 0)
  | 0, _, _, _ => rfl
  | N + 1, g, ge, h => by
    show sumB N (fun x => g (upd x N 0)) + sumB N (fun x => g (upd x N 1)) = _
    revert h
    show (match srchAnyB N (fun x => g (upd x N 1)) with
      | some x => some (upd x N 1)
      | none => match srchNZB N (fun x => g (upd x N 0)) with
        | some x => some (upd x N 0)
        | none => none) = none → _
    cases h1 : srchAnyB N (fun x => g (upd x N 1)) with
    | some y => intro h; exact absurd (show some (upd y N 1) = none from h) (fun e => nomatch e)
    | none =>
      cases h0 : srchNZB N (fun x => g (upd x N 0)) with
      | some y => intro h; exact absurd (show some (upd y N 0) = none from h) (fun e => nomatch e)
      | none =>
        intro _
        rw [nzB_none N _ (fun x y e => ge _ _ (upd_ext N 0 x y e)) h0, anyB_none N _ h1]
        show g (upd (fun _ => 0) N 0) + 0 = g (fun _ => 0)
        exact ge _ _ (fun i => by show cond (Nat.beq i N) 0 0 = 0; cases Nat.beq i N <;> rfl)

def Bin (x : Nat → Nat) : Prop := ∀ i, x i ≤ 1

theorem upd_bin (x : Nat → Nat) (N t : Nat) (ht : t ≤ 1) (h : Bin x) : Bin (upd x N t) := by
  intro i
  show cond (Nat.beq i N) t (x i) ≤ 1
  cases Nat.beq i N
  · exact h i
  · exact ht

theorem anyB_some : ∀ N (g : (Nat → Nat) → Nat) x, srchAnyB N g = some x → g x ≠ 0 ∧ Bin x
  | 0, g, x, h => by
    have q : cond (Nat.beq (g (fun _ => 0)) 0) none (some (fun _ => 0)) = some x := h
    cases hb : Nat.beq (g (fun _ => 0)) 0
    · rw [hb] at q
      have e : (fun _ => 0) = x := Option.some.inj q
      subst e
      exact ⟨fun z => by rw [z] at hb; exact Bool.noConfusion hb, fun _ => Nat.zero_le 1⟩
    · rw [hb] at q; exact absurd (show (none : Option (Nat → Nat)) = some x from q) (fun e => nomatch e)
  | N + 1, g, x, h => by
    revert h
    show (match srchAnyB N (fun x => g (upd x N 1)) with
      | some x => some (upd x N 1)
      | none => match srchAnyB N (fun x => g (upd x N 0)) with
        | some x => some (upd x N 0)
        | none => none) = some x → _
    cases h1 : srchAnyB N (fun x => g (upd x N 1)) with
    | some y =>
      intro h; have e : upd y N 1 = x := Option.some.inj h; subst e
      have r := anyB_some N _ y h1; exact ⟨r.1, upd_bin y N 1 (Nat.le_refl 1) r.2⟩
    | none =>
      cases h0 : srchAnyB N (fun x => g (upd x N 0)) with
      | some y =>
        intro h; have e : upd y N 0 = x := Option.some.inj h; subst e
        have r := anyB_some N _ y h0; exact ⟨r.1, upd_bin y N 0 (Nat.zero_le 1) r.2⟩
      | none => intro h; exact absurd (show (none : Option (Nat → Nat)) = some x from h) (fun e => nomatch e)

theorem nzB_some : ∀ N (g : (Nat → Nat) → Nat) x, srchNZB N g = some x →
    g x ≠ 0 ∧ Bin x ∧ ∃ j, j < N ∧ x j ≠ 0
  | 0, _, x, h => absurd (show (none : Option (Nat → Nat)) = some x from h) (fun e => nomatch e)
  | N + 1, g, x, h => by
    revert h
    show (match srchAnyB N (fun x => g (upd x N 1)) with
      | some x => some (upd x N 1)
      | none => match srchNZB N (fun x => g (upd x N 0)) with
        | some x => some (upd x N 0)
        | none => none) = some x → _
    cases h1 : srchAnyB N (fun x => g (upd x N 1)) with
    | some y =>
      intro h; have e : upd y N 1 = x := Option.some.inj h; subst e
      have r := anyB_some N _ y h1
      exact ⟨r.1, upd_bin y N 1 (Nat.le_refl 1) r.2, N, Nat.lt_succ_self N, by rw [upd_at]; exact (fun e => Nat.noConfusion e)⟩
    | none =>
      cases h0 : srchNZB N (fun x => g (upd x N 0)) with
      | some y =>
        intro h; have e : upd y N 0 = x := Option.some.inj h; subst e
        match nzB_some N _ y h0 with
        | ⟨r1, r2, j, hj, hx⟩ =>
          exact ⟨r1, upd_bin y N 0 (Nat.zero_le 1) r2, j, Nat.lt_succ_of_lt hj, by rw [upd_off y N 0 j hj]; exact hx⟩
      | none => intro h; exact absurd (show (none : Option (Nat → Nat)) = some x from h) (fun e => nomatch e)

/-- **Chevalley–Warning over F_2: if the f_i (i < r) have no constant term, terms of length ≤ d_i, and
  Σ d_i < N, there is a nonzero x ∈ {0,1}^N with f_i(x) ≡ 0 (mod 2) for all i < r.** -/
theorem cwB_gen (f : Nat → List (Prod Nat (List Nat))) (d : Nat → Nat) (hd : ∀ i, lenLe (d i) (f i))
    (hp : ∀ i, posL (f i)) (N r : Nat) (h : sumE d r < N) :
    ∃ x, Bin x ∧ (∃ j, j < N ∧ x j ≠ 0) ∧ ∀ i, i < r → md 2 (evL (f i) x) = 0 := by
  cases hs : srchNZB N (indH f r) with
  | some x =>
    match nzB_some N _ x hs with
    | ⟨r1, r2, r3⟩ =>
      refine ⟨x, r2, r3, allH_spec f x r ?_⟩
      cases ha : allH f x r
      · exact absurd (show indH f r x = 0 by show cond (allH f x r) 1 0 = 0; rw [ha]; rfl) r1
      · rfl
  | none =>
    have e := nzB_none N (indH f r) (fun x y e => by show cond _ 1 0 = cond _ 1 0; rw [allH_ext f x y e r]) hs
    have c := cwB_sum f d hd N r h
    rw [sumB_md, sumB_congr N (fun x => md 2 (polyHV f x r)) (indH f r) (fun x => polyH_md f x r), e] at c
    have z : indH f r (fun _ => 0) = 1 := by show cond (allH f (fun _ => 0) r) 1 0 = 1; rw [allH_zero f hp]; rfl
    rw [z] at c
    exact absurd c (by decide)

end LibAccCWF2

#print axioms LibAccCWF2.sumB_congr
#print axioms LibAccCWF2.vanishB
#print axioms LibAccCWF2.sumB_add
#print axioms LibAccCWF2.sumB_zero
#print axioms LibAccCWF2.termB_vanish
#print axioms LibAccCWF2.termsB_vanish
#print axioms LibAccCWF2.cong2b
#print axioms LibAccCWF2.sumB_md
#print axioms LibAccCWF2.indB
#print axioms LibAccCWF2.evL_polyH
#print axioms LibAccCWF2.lenLe_polyH
#print axioms LibAccCWF2.cwB_sum
#print axioms LibAccCWF2.polyH_md
#print axioms LibAccCWF2.allH_ext
#print axioms LibAccCWF2.allH_zero
#print axioms LibAccCWF2.allH_spec
#print axioms LibAccCWF2.anyB_none
#print axioms LibAccCWF2.nzB_none
#print axioms LibAccCWF2.upd_bin
#print axioms LibAccCWF2.anyB_some
#print axioms LibAccCWF2.nzB_some
#print axioms LibAccCWF2.cwB_gen
