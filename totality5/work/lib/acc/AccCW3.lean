import lib.acc.AccCW2
/-
  lib/acc/AccCW3.lean — T46 shared library, P vs NP cell 5' (round 314, wall W50 attack (b'')). Third part of the
  Chevalley–Warning tool over F_3. Fermat: 1 + 2 f^2 ≡ [f ≡ 0] (mod 3) (ferm), so Π_{i<r} (1 + 2 f_i^2) ≡ [all f_i ≡ 0]
  (poly_md). With cw_sum, the number of x ∈ {0,1,2}^N solving all f_i(x) ≡ 0 is ≡ 0 (mod 3) when 2r < N. The zero
  vector is a solution, so a finite search (srchNZ) finds a nonzero solution (cw_exists): for r rows v_i and N ≥ 2r + 1
  there is x with entries ≤ 2, some x_j ≠ 0 (j < N), and Σ_{j<N} v_ij x_j^2 ≡ 0 (mod 3) for all i < r.
    ferm, allB, poly_md, cong3, sumAll_md, ind1, linV_ext, polyI_ext, srchAny, srchNZ, any_none, nz_none, Box, upd_box,
    any_some, upd_at, upd_off, nz_some, linV_zero, allB_zero, allB_spec, cw_exists
  Lean 4 core only, proofs by hand, no axioms.
-/
namespace LibAccCW3
open LibMod
open LibAccCW1 (sumAll upd sumAll_congr)
open LibAccCW2 (linV polyV cw_sum)

theorem ferm (f : Nat) : md 3 (1 + 2 * (f * f)) = cond (Nat.beq (md 3 f) 0) 1 0 := by
  rw [md_add (by decide : 0 < 3), md_mul (by decide : 0 < 3) 2, md_mul (by decide : 0 < 3) f f]
  have hl := md_lt (by decide : 0 < 3) f
  generalize md 3 f = r at hl
  match r, hl with
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | k + 3, hk => exact absurd hk (fun e => Nat.not_lt_zero k (Nat.lt_of_add_lt_add_right (show k + 3 < 0 + 3 from e)))

def allB (v : Nat → Nat → Nat) (N : Nat) (x : Nat → Nat) : Nat → Bool
  | 0 => true
  | r + 1 => allB v N x r && Nat.beq (md 3 (linV (v r) x N)) 0

theorem poly_md (v : Nat → Nat → Nat) (N : Nat) (x : Nat → Nat) : ∀ r, md 3 (polyV v N x r) = cond (allB v N x r) 1 0
  | 0 => rfl
  | r + 1 => by
    show md 3 (polyV v N x r * (1 + 2 * (linV (v r) x N * linV (v r) x N)))
      = cond (allB v N x r && Nat.beq (md 3 (linV (v r) x N)) 0) 1 0
    rw [md_mul (by decide : 0 < 3), poly_md v N x r, ferm]
    cases allB v N x r <;> cases Nat.beq (md 3 (linV (v r) x N)) 0 <;> rfl

theorem cong3 (a b c a' b' c' : Nat) (ha : md 3 a = md 3 a') (hb : md 3 b = md 3 b') (hc : md 3 c = md 3 c') :
    md 3 (a + b + c) = md 3 (a' + b' + c') := by
  rw [md_add (by decide : 0 < 3) (a + b) c, md_add (by decide : 0 < 3) a b, ha, hb, hc, ← md_add (by decide : 0 < 3) a' b',
    ← md_add (by decide : 0 < 3) (a' + b') c']

theorem sumAll_md : ∀ N (g : (Nat → Nat) → Nat), md 3 (sumAll N g) = md 3 (sumAll N (fun x => md 3 (g x)))
  | 0, _ => (md_md (by decide : 0 < 3) _).symm
  | N + 1, g => by
    show md 3 (sumAll N (fun x => g (upd x N 0)) + sumAll N (fun x => g (upd x N 1)) + sumAll N (fun x => g (upd x N 2)))
      = md 3 (sumAll N (fun x => md 3 (g (upd x N 0))) + sumAll N (fun x => md 3 (g (upd x N 1)))
        + sumAll N (fun x => md 3 (g (upd x N 2))))
    exact cong3 _ _ _ _ _ _ (sumAll_md N _) (sumAll_md N _) (sumAll_md N _)

def ind1 (v : Nat → Nat → Nat) (N r : Nat) (x : Nat → Nat) : Nat := cond (allB v N x r) 1 0

theorem linV_ext (c : Nat → Nat) (x y : Nat → Nat) (h : ∀ i, x i = y i) : ∀ N, linV c x N = linV c y N
  | 0 => rfl
  | N + 1 => by
    show c N * (x N * x N) + linV c x N = c N * (y N * y N) + linV c y N
    rw [h N, linV_ext c x y h N]

theorem polyI_ext (v : Nat → Nat → Nat) (N : Nat) (x y : Nat → Nat) (h : ∀ i, x i = y i) : ∀ r, allB v N x r = allB v N y r
  | 0 => rfl
  | r + 1 => by
    show (allB v N x r && Nat.beq (md 3 (linV (v r) x N)) 0) = (allB v N y r && Nat.beq (md 3 (linV (v r) y N)) 0)
    rw [polyI_ext v N x y h r, linV_ext (v r) x y h N]

/-- find x in the cube with g x ≠ 0. -/
def srchAny : Nat → ((Nat → Nat) → Nat) → Option (Nat → Nat)
  | 0, g => cond (Nat.beq (g (fun _ => 0)) 0) none (some (fun _ => 0))
  | N + 1, g =>
    match srchAny N (fun x => g (upd x N 1)) with
    | some x => some (upd x N 1)
    | none =>
      match srchAny N (fun x => g (upd x N 2)) with
      | some x => some (upd x N 2)
      | none =>
        match srchAny N (fun x => g (upd x N 0)) with
        | some x => some (upd x N 0)
        | none => none

/-- find a nonzero x in the cube with g x ≠ 0. -/
def srchNZ : Nat → ((Nat → Nat) → Nat) → Option (Nat → Nat)
  | 0, _ => none
  | N + 1, g =>
    match srchAny N (fun x => g (upd x N 1)) with
    | some x => some (upd x N 1)
    | none =>
      match srchAny N (fun x => g (upd x N 2)) with
      | some x => some (upd x N 2)
      | none =>
        match srchNZ N (fun x => g (upd x N 0)) with
        | some x => some (upd x N 0)
        | none => none

theorem any_none : ∀ N (g : (Nat → Nat) → Nat), srchAny N g = none → sumAll N g = 0
  | 0, g, h => by
    have q : cond (Nat.beq (g (fun _ => 0)) 0) none (some (fun _ => 0)) = none := h
    cases hb : Nat.beq (g (fun _ => 0)) 0
    · rw [hb] at q
      exact absurd (show (some (fun _ => 0) : Option (Nat → Nat)) = none from q) (fun e => nomatch e)
    · exact Nat.eq_of_beq_eq_true hb
  | N + 1, g, h => by
    show sumAll N (fun x => g (upd x N 0)) + sumAll N (fun x => g (upd x N 1)) + sumAll N (fun x => g (upd x N 2)) = 0
    revert h
    show (match srchAny N (fun x => g (upd x N 1)) with
      | some x => some (upd x N 1)
      | none => match srchAny N (fun x => g (upd x N 2)) with
        | some x => some (upd x N 2)
        | none => match srchAny N (fun x => g (upd x N 0)) with
          | some x => some (upd x N 0)
          | none => none) = none → _
    cases h1 : srchAny N (fun x => g (upd x N 1)) with
    | some y => intro h; exact absurd (show some (upd y N 1) = none from h) (fun e => nomatch e)
    | none =>
      cases h2 : srchAny N (fun x => g (upd x N 2)) with
      | some y => intro h; exact absurd (show some (upd y N 2) = none from h) (fun e => nomatch e)
      | none =>
        cases h0 : srchAny N (fun x => g (upd x N 0)) with
        | some y => intro h; exact absurd (show some (upd y N 0) = none from h) (fun e => nomatch e)
        | none =>
          intro _
          rw [any_none N _ h0, any_none N _ h1, any_none N _ h2]

theorem nz_none : ∀ N (g : (Nat → Nat) → Nat), (∀ x y, (∀ i, x i = y i) → g x = g y) →
    srchNZ N g = none → sumAll N g = g (fun _ => 0)
  | 0, _, _, _ => rfl
  | N + 1, g, ge, h => by
    show sumAll N (fun x => g (upd x N 0)) + sumAll N (fun x => g (upd x N 1)) + sumAll N (fun x => g (upd x N 2)) = _
    revert h
    show (match srchAny N (fun x => g (upd x N 1)) with
      | some x => some (upd x N 1)
      | none => match srchAny N (fun x => g (upd x N 2)) with
        | some x => some (upd x N 2)
        | none => match srchNZ N (fun x => g (upd x N 0)) with
          | some x => some (upd x N 0)
          | none => none) = none → _
    cases h1 : srchAny N (fun x => g (upd x N 1)) with
    | some y => intro h; exact absurd (show some (upd y N 1) = none from h) (fun e => nomatch e)
    | none =>
      cases h2 : srchAny N (fun x => g (upd x N 2)) with
      | some y => intro h; exact absurd (show some (upd y N 2) = none from h) (fun e => nomatch e)
      | none =>
        cases h0 : srchNZ N (fun x => g (upd x N 0)) with
        | some y => intro h; exact absurd (show some (upd y N 0) = none from h) (fun e => nomatch e)
        | none =>
          intro _
          rw [nz_none N _ (fun x y e => ge _ _ (LibAccCW1.upd_ext N 0 x y e)) h0, any_none N _ h1, any_none N _ h2]
          show g (upd (fun _ => 0) N 0) + 0 + 0 = g (fun _ => 0)
          exact ge _ _ (fun i => by show cond (Nat.beq i N) 0 0 = 0; cases Nat.beq i N <;> rfl)

def Box (x : Nat → Nat) : Prop := ∀ i, x i ≤ 2

theorem upd_box (x : Nat → Nat) (N t : Nat) (ht : t ≤ 2) (h : Box x) : Box (upd x N t) := by
  intro i
  show cond (Nat.beq i N) t (x i) ≤ 2
  cases Nat.beq i N
  · exact h i
  · exact ht

theorem any_some : ∀ N (g : (Nat → Nat) → Nat) x, srchAny N g = some x → g x ≠ 0 ∧ Box x
  | 0, g, x, h => by
    have q : cond (Nat.beq (g (fun _ => 0)) 0) none (some (fun _ => 0)) = some x := h
    cases hb : Nat.beq (g (fun _ => 0)) 0
    · rw [hb] at q
      have e : (fun _ => 0) = x := Option.some.inj q
      subst e
      exact ⟨fun z => by rw [z] at hb; exact Bool.noConfusion hb, fun _ => Nat.zero_le 2⟩
    · rw [hb] at q; exact absurd (show (none : Option (Nat → Nat)) = some x from q) (fun e => nomatch e)
  | N + 1, g, x, h => by
    revert h
    show (match srchAny N (fun x => g (upd x N 1)) with
      | some x => some (upd x N 1)
      | none => match srchAny N (fun x => g (upd x N 2)) with
        | some x => some (upd x N 2)
        | none => match srchAny N (fun x => g (upd x N 0)) with
          | some x => some (upd x N 0)
          | none => none) = some x → _
    cases h1 : srchAny N (fun x => g (upd x N 1)) with
    | some y =>
      intro h; have e : upd y N 1 = x := Option.some.inj h; subst e
      have r := any_some N _ y h1; exact ⟨r.1, upd_box y N 1 (by decide) r.2⟩
    | none =>
      cases h2 : srchAny N (fun x => g (upd x N 2)) with
      | some y =>
        intro h; have e : upd y N 2 = x := Option.some.inj h; subst e
        have r := any_some N _ y h2; exact ⟨r.1, upd_box y N 2 (by decide) r.2⟩
      | none =>
        cases h0 : srchAny N (fun x => g (upd x N 0)) with
        | some y =>
          intro h; have e : upd y N 0 = x := Option.some.inj h; subst e
          have r := any_some N _ y h0; exact ⟨r.1, upd_box y N 0 (by decide) r.2⟩
        | none => intro h; exact absurd (show (none : Option (Nat → Nat)) = some x from h) (fun e => nomatch e)

theorem upd_at (x : Nat → Nat) (N t : Nat) : upd x N t N = t := by
  show cond (Nat.beq N N) t (x N) = t
  rw [beq_self]; rfl

theorem upd_off (x : Nat → Nat) (N t j : Nat) (hj : j < N) : upd x N t j = x j := by
  show cond (Nat.beq j N) t (x j) = x j
  rw [LibAccMod2Affine.beq_ne (Nat.ne_of_lt hj)]; rfl

theorem nz_some : ∀ N (g : (Nat → Nat) → Nat) x, srchNZ N g = some x →
    g x ≠ 0 ∧ Box x ∧ ∃ j, j < N ∧ x j ≠ 0
  | 0, _, x, h => absurd (show (none : Option (Nat → Nat)) = some x from h) (fun e => nomatch e)
  | N + 1, g, x, h => by
    revert h
    show (match srchAny N (fun x => g (upd x N 1)) with
      | some x => some (upd x N 1)
      | none => match srchAny N (fun x => g (upd x N 2)) with
        | some x => some (upd x N 2)
        | none => match srchNZ N (fun x => g (upd x N 0)) with
          | some x => some (upd x N 0)
          | none => none) = some x → _
    cases h1 : srchAny N (fun x => g (upd x N 1)) with
    | some y =>
      intro h; have e : upd y N 1 = x := Option.some.inj h; subst e
      have r := any_some N _ y h1
      exact ⟨r.1, upd_box y N 1 (by decide) r.2, N, Nat.lt_succ_self N, by rw [upd_at]; exact (fun e => Nat.noConfusion e)⟩
    | none =>
      cases h2 : srchAny N (fun x => g (upd x N 2)) with
      | some y =>
        intro h; have e : upd y N 2 = x := Option.some.inj h; subst e
        have r := any_some N _ y h2
        exact ⟨r.1, upd_box y N 2 (by decide) r.2, N, Nat.lt_succ_self N, by rw [upd_at]; exact (fun e => Nat.noConfusion e)⟩
      | none =>
        cases h0 : srchNZ N (fun x => g (upd x N 0)) with
        | some y =>
          intro h; have e : upd y N 0 = x := Option.some.inj h; subst e
          match nz_some N _ y h0 with
          | ⟨r1, r2, j, hj, hx⟩ =>
            exact ⟨r1, upd_box y N 0 (by decide) r2, j, Nat.lt_succ_of_lt hj, by rw [upd_off y N 0 j hj]; exact hx⟩
        | none => intro h; exact absurd (show (none : Option (Nat → Nat)) = some x from h) (fun e => nomatch e)

theorem linV_zero (c : Nat → Nat) : ∀ N, linV c (fun _ => 0) N = 0
  | 0 => rfl
  | N + 1 => by
    show c N * (0 * 0) + linV c (fun _ => 0) N = 0
    rw [linV_zero c N]; rfl

theorem allB_zero (v : Nat → Nat → Nat) (N : Nat) : ∀ r, allB v N (fun _ => 0) r = true
  | 0 => rfl
  | r + 1 => by
    show (allB v N (fun _ => 0) r && Nat.beq (md 3 (linV (v r) (fun _ => 0) N)) 0) = true
    rw [allB_zero v N r, linV_zero]; rfl

theorem allB_spec (v : Nat → Nat → Nat) (N : Nat) (x : Nat → Nat) : ∀ r, allB v N x r = true →
    ∀ i, i < r → md 3 (linV (v i) x N) = 0
  | 0, _, i, hi => absurd hi (Nat.not_lt_zero i)
  | r + 1, h, i, hi => by
    have q : (allB v N x r && Nat.beq (md 3 (linV (v r) x N)) 0) = true := h
    cases ha : allB v N x r
    · rw [ha] at q; exact Bool.noConfusion q
    · rw [ha] at q
      match Nat.lt_or_ge i r with
      | .inl hl => exact allB_spec v N x r ha i hl
      | .inr hg =>
        have e : i = r := Nat.le_antisymm (Nat.le_of_lt_succ hi) hg
        rw [e]; exact Nat.eq_of_beq_eq_true q

/-- **Chevalley–Warning over F_3 for quadratic forms in squares: for 2r < N there is a nonzero x ∈ {0,1,2}^N with
  Σ_j v_ij x_j^2 ≡ 0 (mod 3) for all i < r.** -/
theorem cw_exists (v : Nat → Nat → Nat) (N r : Nat) (h : 2 * r < N) :
    ∃ x, Box x ∧ (∃ j, j < N ∧ x j ≠ 0) ∧ ∀ i, i < r → md 3 (linV (v i) x N) = 0 := by
  cases hs : srchNZ N (ind1 v N r) with
  | some x =>
    match nz_some N _ x hs with
    | ⟨r1, r2, r3⟩ =>
      refine ⟨x, r2, r3, allB_spec v N x r ?_⟩
      cases ha : allB v N x r
      · exact absurd (show ind1 v N r x = 0 by show cond (allB v N x r) 1 0 = 0; rw [ha]; rfl) r1
      · rfl
  | none =>
    have e := nz_none N (ind1 v N r) (fun x y e => by show cond _ 1 0 = cond _ 1 0; rw [polyI_ext v N x y e r]) hs
    have c := cw_sum v N r h
    rw [sumAll_md, sumAll_congr N (fun x => md 3 (polyV v N x r)) (ind1 v N r) (fun x => poly_md v N x r), e] at c
    have z : ind1 v N r (fun _ => 0) = 1 := by show cond (allB v N (fun _ => 0) r) 1 0 = 1; rw [allB_zero]; rfl
    rw [z] at c
    exact absurd c (by decide)

end LibAccCW3

#print axioms LibAccCW3.ferm
#print axioms LibAccCW3.poly_md
#print axioms LibAccCW3.cong3
#print axioms LibAccCW3.sumAll_md
#print axioms LibAccCW3.linV_ext
#print axioms LibAccCW3.polyI_ext
#print axioms LibAccCW3.any_none
#print axioms LibAccCW3.nz_none
#print axioms LibAccCW3.upd_box
#print axioms LibAccCW3.any_some
#print axioms LibAccCW3.upd_at
#print axioms LibAccCW3.upd_off
#print axioms LibAccCW3.nz_some
#print axioms LibAccCW3.linV_zero
#print axioms LibAccCW3.allB_zero
#print axioms LibAccCW3.allB_spec
#print axioms LibAccCW3.cw_exists
