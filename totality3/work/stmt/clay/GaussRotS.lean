/-
  stmt/clay/GaussRotS — T45C-c5 tool: scaled rotation invariance of the Gaussian moment functional.
  For O whose rows are orthogonal with a common squared length c (Σ_m O_im O_lm = c δ_il), e.g. left or right
  multiplication by a rational quaternion y with c = |y|^2:
    rot_ibpS      G(x_i x^α ∘ O) = c α_i G(x^{α−e_i} ∘ O)
    rot_invS      G(x^α ∘ O) = c^{|α|/2} G(x^α)
  Reuses ym/GaussRot (the case c = 1) for everything that does not see the orthogonality constant.
  Lean 4 core only, no axioms.
-/
import ym.GaussQuat

namespace Open.YangMillsC.GaussRotS

open SU2Char Gauss GaussPoly GaussSubst GaussRot GaussQuat

variable {R : Type} (K : DetChain.CRing R)

/-- rows orthogonal with common squared length c -/
def OrthS (n : Nat) (O : Nat → Nat → R) (c : R) : Prop :=
  ∀ i l, i < n → l < n → sumK K (fun m => K.mul (O i m) (O l m)) n = if i = l then c else K.zero

/-- the weight c^(s/2) -/
def wpow (c : R) : Nat → R
  | 0 => K.one
  | Nat.succ 0 => K.one
  | Nat.succ (Nat.succ s) => K.mul c (wpow c s)

/-- the δ-collapsed sum, scaled by c -/
def tgtS (n : Nat) (O : Nat → Nat → R) (c : R) (i : Nat) : Nat → List Nat → List (Term R)
  | _, [] => []
  | k, a :: α => (if i = k then scaleT K (K.mul c (cN K a)) (substM K n O k ((a - 1) :: α)) else []) ++
      mulP K (powP K n (lin n O k) a) (tgtS n O c i (k + 1) α)

theorem mix_chainS (n : Nat) (O : Nat → Nat → R) (c : R) (hO : OrthS K n O c) (i : Nat) (hi : i < n) :
    ∀ (α : List Nat) (k : Nat), k + α.length ≤ n → ∀ r : List (Term R), LenP n r →
    sumK K (fun m => K.mul (O i m) (Bf K (chainT K n O m k α) r)) n = Bf K (tgtS K n O c i k α) r
  | [], k, _, r, _ => by
    show sumK K (fun m => K.mul (O i m) K.zero) n = K.zero
    rw [sumK_ext K _ (fun m => K.mul K.zero K.zero) (fun x => by rw [DetChain.mul_zero, DetChain.mul_zero]) n,
      sumK_mul, DetChain.mul_zero]
  | a :: α, k, hk, r, hr => by
    have hkn : k < n := Nat.lt_of_lt_of_le (Nat.lt_succ_of_le (Nat.le_add_right k α.length)) hk
    have hk' : k + 1 + α.length ≤ n := by
      have : k + 1 + α.length = k + (α.length + 1) := by lib_nat
      rw [this]; exact hk
    let P := powP K n (lin n O k) a
    have hP : LenP n P := lenP_pow K n _ (lenP_linF n O k n) a
    have hr' : LenP n (mulP K P r) := lenP_mulP K n r hr P hP
    have ih := mix_chainS n O c hO i hi α (k + 1) hk' (mulP K P r) hr'
    let B1 := Bf K (substM K n O k ((a - 1) :: α)) r
    have e1 : ∀ m, Bf K (chainT K n O m k (a :: α)) r
        = K.add (K.mul (K.mul (O k m) (cN K a)) B1) (Bf K (chainT K n O m (k + 1) α) (mulP K P r)) := by
      intro m
      show Bf K (scaleT K (K.mul (O k m) (cN K a)) (substM K n O k ((a - 1) :: α)) ++ mulP K P (chainT K n O m (k + 1) α)) r = _
      rw [Bf_app_l, Bf_scale, Bf_mulP_left]
    have e2 : Bf K (tgtS K n O c i k (a :: α)) r =
        K.add (Bf K (if i = k then scaleT K (K.mul c (cN K a)) (substM K n O k ((a - 1) :: α)) else []) r)
        (Bf K (tgtS K n O c i (k + 1) α) (mulP K P r)) := by
      show Bf K (_ ++ mulP K P (tgtS K n O c i (k + 1) α)) r = _
      rw [Bf_app_l, Bf_mulP_left]
    calc sumK K (fun m => K.mul (O i m) (Bf K (chainT K n O m k (a :: α)) r)) n
        = sumK K (fun m => K.add (K.mul (K.mul (O i m) (O k m)) (K.mul (cN K a) B1))
            (K.mul (O i m) (Bf K (chainT K n O m (k + 1) α) (mulP K P r)))) n :=
          sumK_ext K _ _ (fun m => by
            rw [e1 m]
            generalize O i m = x; generalize O k m = y; generalize cN K a = z; generalize B1 = w
            generalize Bf K (chainT K n O m (k + 1) α) (mulP K P r) = v
            lib_ring) n
      _ = K.add (sumK K (fun m => K.mul (K.mul (O i m) (O k m)) (K.mul (cN K a) B1)) n)
            (sumK K (fun m => K.mul (O i m) (Bf K (chainT K n O m (k + 1) α) (mulP K P r))) n) := sumK_add K _ _ n
      _ = K.add (K.mul (sumK K (fun m => K.mul (O i m) (O k m)) n) (K.mul (cN K a) B1))
            (Bf K (tgtS K n O c i (k + 1) α) (mulP K P r)) := by rw [sumK_mul, ih]
      _ = Bf K (tgtS K n O c i k (a :: α)) r := by
          rw [e2, hO i k hi hkn]
          by_cases h : i = k
          · rw [if_pos h, if_pos h, Bf_scale]
            show K.add (K.mul c (K.mul (cN K a) (Bf K (substM K n O k ((a - 1) :: α)) r))) _ =
              K.add (K.mul (K.mul c (cN K a)) (Bf K (substM K n O k ((a - 1) :: α)) r)) _
            generalize cN K a = z; generalize Bf K (substM K n O k ((a - 1) :: α)) r = w
            generalize Bf K (tgtS K n O c i (k + 1) α) (mulP K P r) = v
            lib_ring
          · rw [if_neg h, if_neg h]
            show K.add (K.mul K.zero _) _ = K.add K.zero _
            rw [K.mul_comm, DetChain.mul_zero]

theorem tgt_lowS (n : Nat) (O : Nat → Nat → R) (c : R) (i : Nat) :
    ∀ (α : List Nat) (k : Nat), i < k → ∀ r : List (Term R), Bf K (tgtS K n O c i k α) r = K.zero
  | [], _, _, _ => rfl
  | a :: α, k, h, r => by
    show Bf K (_ ++ mulP K (powP K n (lin n O k) a) (tgtS K n O c i (k + 1) α)) r = K.zero
    rw [Bf_app_l, Bf_mulP_left, if_neg (Nat.ne_of_lt h), tgt_lowS n O c i α (k + 1) (Nat.lt_succ_of_lt h)]
    show K.add K.zero K.zero = K.zero; rw [K.zero_add]

theorem tgt_atS (n : Nat) (O : Nat → Nat → R) (c : R) :
    ∀ (α : List Nat) (k j : Nat) (r : List (Term R)),
    Bf K (tgtS K n O c (k + j) k α) r = K.mul (K.mul c (cN K (nthE j α))) (Bf K (substM K n O k (decAt j α)) r)
  | [], k, j, r => by
    have : nthE j ([] : List Nat) = 0 := by cases j <;> rfl
    rw [this]
    show K.zero = K.mul (K.mul c K.zero) (Bf K (substM K n O k (decAt j [])) r)
    generalize Bf K (substM K n O k (decAt j [])) r = v
    lib_ring
  | a :: α, k, 0, r => by
    show Bf K ((if k = k then scaleT K (K.mul c (cN K a)) (substM K n O k ((a - 1) :: α)) else []) ++
      mulP K (powP K n (lin n O k) a) (tgtS K n O c k (k + 1) α)) r
      = K.mul (K.mul c (cN K a)) (Bf K (substM K n O k ((a - 1) :: α)) r)
    rw [if_pos rfl, Bf_app_l, Bf_scale, Bf_mulP_left, tgt_lowS K n O c k α (k + 1) (Nat.lt_succ_self k),
      DetChain.add_zero']
  | a :: α, k, j + 1, r => by
    have e : k + (j + 1) = k + 1 + j := by lib_nat
    rw [e]
    have hne : k + 1 + j ≠ k := Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.lt_succ_self k) (Nat.le_add_right (k + 1) j))
    show Bf K ((if k + 1 + j = k then scaleT K (K.mul c (cN K a)) (substM K n O k ((a - 1) :: α)) else []) ++
      mulP K (powP K n (lin n O k) a) (tgtS K n O c (k + 1 + j) (k + 1) α)) r
      = K.mul (K.mul c (cN K (nthE j α))) (Bf K (mulP K (powP K n (lin n O k) a) (substM K n O (k + 1) (decAt j α))) r)
    rw [if_neg hne, Bf_app_l, Bf_mulP_left, Bf_mulP_left, tgt_atS n O c α (k + 1) j]
    show K.add K.zero _ = _; rw [K.zero_add]

/-- **integration by parts after a scaled orthogonal substitution** -/
theorem rot_ibpS (n : Nat) (O : Nat → Nat → R) (c : R) (hO : OrthS K n O c) (α : List Nat) (hl : α.length = n)
    (i : Nat) (hi : i < n) :
    Gp K (substM K n O 0 (incAt i α)) = K.mul (K.mul c (cN K (nthE i α))) (Gp K (substM K n O 0 (decAt i α))) := by
  let S := substM K n O 0 α
  have hS : LenP n S := lenP_substM K n O 0 α
  have hone := lenP_one K n
  have si := subst_inc K n O α 0 i (by rw [hl]; exact hi)
  rw [Nat.zero_add] at si
  have ta := tgt_atS K n O c α 0 i (one K n)
  rw [Nat.zero_add] at ta
  rw [Gp_eq_Bf K n _ (lenP_substM K n O 0 _), si _ hone, ← Gp_eq_Bf K n (mulP K (lin n O i) S) (lenP_mulP K n S hS _ (lenP_linF n O i n)),
    Gp_eq_Bf K n _ (lenP_substM K n O 0 _), ← ta]
  show Gp K (mulP K (linF n O i n) S) = _
  rw [Gp_linF K n O i S hS n (Nat.le_refl n)]
  rw [← mix_chainS K n O c hO i hi α 0 (by rw [Nat.zero_add, hl]; exact Nat.le_refl n) (one K n) hone]
  refine sumK_extB K _ _ n (fun m hm => ?_)
  rw [Gp_ibp K m S (wide_of_len n m hm S hS), Gp_eq_Bf K n _ (lenP_dP K n m S hS), chain K n O m hm 0 α (one K n) hone]

/-- uniqueness with the weight c^(s/2) -/
theorem unique_monoS (Λ : List (Term R) → R) (n : Nat) (c : R)
    (hlin : ∀ (d : R) (α : List Nat), Λ [(d, α)] = K.mul d (Λ [(K.one, α)]))
    (hone : Λ [(K.one, zerosL n)] = K.one)
    (hibp : ∀ (i : Nat) (β : List Nat), i < n → β.length = n →
      Λ [(K.one, incAt i β)] = K.mul c (Λ [(cN K (nthE i β), decAt i β)])) :
    ∀ d (α : List Nat), α.length = n → sumL α ≤ d → Λ [(K.one, α)] = K.mul (wpow K c (sumL α)) (cN K (GM α)) := by
  intro d
  induction d with
  | zero =>
    intro α hl hs
    have h0 : sumL α = 0 := Nat.le_antisymm hs (Nat.zero_le _)
    rw [h0, zero_sum α h0, hl, hone, GM_zeros, SU2CharExp.cN_one]
    show K.one = K.mul K.one K.one
    rw [K.one_mul]
  | succ d ih =>
    intro α hl hs
    cases Nat.lt_or_ge (sumL α) 1 with
    | inl h0 =>
      have h0' : sumL α = 0 := Nat.le_antisymm (Nat.le_of_lt_succ h0) (Nat.zero_le _)
      exact ih α hl (by rw [h0']; exact Nat.zero_le _)
    | inr hpos =>
      obtain ⟨i, hi, hp⟩ := exists_pos α hpos
      let β := decAt i α
      have eα : incAt i β = α := incAt_decAt i α hp
      have hβl : β.length = n := (len_decAt i α).trans hl
      have hsb : sumL β + 1 = sumL α := sum_decAt i α hp
      have step : Λ [(K.one, α)] = K.mul c (Λ [(cN K (nthE i β), decAt i β)]) := by
        have := hibp i β (by rw [← hl]; exact hi) hβl
        rw [← eα]; exact this
      rw [step, hlin]
      have gib := G_ibp i β (by rw [hβl, ← hl]; exact hi)
      rw [eα] at gib
      rw [gib, SU2CharExp.cN_mul]
      cases Nat.lt_or_ge (nthE i β) 1 with
      | inl hz =>
        have z : nthE i β = 0 := Nat.le_antisymm (Nat.le_of_lt_succ hz) (Nat.zero_le _)
        rw [z]
        show K.mul c (K.mul K.zero (Λ [(K.one, decAt i β)])) =
          K.mul (wpow K c (sumL α)) (K.mul K.zero (cN K (GM (decAt i β))))
        generalize Λ [(K.one, decAt i β)] = u; generalize wpow K c (sumL α) = w
        generalize cN K (GM (decAt i β)) = g
        lib_ring
      | inr hb =>
        have hsc : sumL (decAt i β) + 1 = sumL β := sum_decAt i β hb
        rw [ih (decAt i β) ((len_decAt i β).trans hβl) (by
          have : sumL (decAt i β) + 1 + 1 = sumL α := by rw [hsc, hsb]
          have h2 : sumL (decAt i β) + 2 ≤ d + 1 := by rw [show sumL (decAt i β) + 2 = sumL (decAt i β) + 1 + 1 from rfl, this]; exact hs
          exact Nat.le_of_succ_le_succ (Nat.le_trans (Nat.succ_le_succ (Nat.le_succ _)) h2))]
        have e2 : sumL α = sumL (decAt i β) + 2 := by rw [← hsb, ← hsc]
        rw [e2]
        show K.mul c (K.mul (cN K (nthE i β)) (K.mul (wpow K c (sumL (decAt i β))) (cN K (GM (decAt i β))))) =
          K.mul (K.mul c (wpow K c (sumL (decAt i β)))) (K.mul (cN K (nthE i β)) (cN K (GM (decAt i β))))
        generalize cN K (nthE i β) = z; generalize wpow K c (sumL (decAt i β)) = w
        generalize cN K (GM (decAt i β)) = g
        lib_ring

/-- **Scaled rotation invariance:** for rows orthogonal with squared length c, G(x^α ∘ O) = c^{|α|/2} G(x^α). -/
theorem rot_invS (n : Nat) (O : Nat → Nat → R) (c : R) (hO : OrthS K n O c) (α : List Nat) (hl : α.length = n) :
    Gp K (substM K n O 0 α) = K.mul (wpow K c (sumL α)) (cN K (GM α)) := by
  have u := unique_monoS K (fun p => Gp K (substP K n O p)) n c
    (fun d β => by
      show Gp K (substP K n O [(d, β)]) = K.mul d (Gp K (substP K n O [(K.one, β)]))
      rw [Gp_substP1, Gp_substP1, K.one_mul])
    (by show Gp K (substP K n O [(K.one, zerosL n)]) = K.one
        rw [Gp_substP1, K.one_mul, Gp_subst_zeros])
    (fun i β hi hb => by
      show Gp K (substP K n O [(K.one, incAt i β)]) = K.mul c (Gp K (substP K n O [(cN K (nthE i β), decAt i β)]))
      rw [Gp_substP1, Gp_substP1, rot_ibpS K n O c hO β hb i hi, K.one_mul]
      generalize Gp K (substM K n O 0 (decAt i β)) = g; generalize cN K (nthE i β) = z
      lib_ring)
    (sumL α) α hl (Nat.le_refl _)
  have e : Gp K (substP K n O [(K.one, α)]) = Gp K (substM K n O 0 α) := by rw [Gp_substP1, K.one_mul]
  rw [← e]; exact u

theorem qL_orthS (a b c d : R) : OrthS K 4 (qL K a b c d) (nrm K a b c d) := by
  intro i l hi hl
  rw [sum4]
  unfold nrm
  rcases lt4 i hi with h | h | h | h <;> rcases lt4 l hl with g | g | g | g <;> subst h <;> subst g <;>
    first
      | (rw [if_pos rfl]; simp only [qL]; lib_ring)
      | (rw [if_neg (by decide)]; simp only [qL]; lib_ring)

theorem qR_orthS (a b c d : R) : OrthS K 4 (qR K a b c d) (nrm K a b c d) := by
  intro i l hi hl
  rw [sum4]
  unfold nrm
  rcases lt4 i hi with h | h | h | h <;> rcases lt4 l hl with g | g | g | g <;> subst h <;> subst g <;>
    first
      | (rw [if_pos rfl]; simp only [qR]; lib_ring)
      | (rw [if_neg (by decide)]; simp only [qR]; lib_ring)

/-- **left and right multiplication by any quaternion q scale the Gaussian moments by |q|^{|α|}** -/
theorem bi_invS (a b c d : R) (α : List Nat) (hl : α.length = 4) :
    Gp K (substM K 4 (qL K a b c d) 0 α) = K.mul (wpow K (nrm K a b c d) (sumL α)) (cN K (GM α)) ∧
    Gp K (substM K 4 (qR K a b c d) 0 α) = K.mul (wpow K (nrm K a b c d) (sumL α)) (cN K (GM α)) :=
  ⟨rot_invS K 4 _ _ (qL_orthS K a b c d) α hl, rot_invS K 4 _ _ (qR_orthS K a b c d) α hl⟩

end Open.YangMillsC.GaussRotS

#print axioms Open.YangMillsC.GaussRotS.mix_chainS
#print axioms Open.YangMillsC.GaussRotS.tgt_lowS
#print axioms Open.YangMillsC.GaussRotS.tgt_atS
#print axioms Open.YangMillsC.GaussRotS.rot_ibpS
#print axioms Open.YangMillsC.GaussRotS.unique_monoS
#print axioms Open.YangMillsC.GaussRotS.rot_invS
#print axioms Open.YangMillsC.GaussRotS.qL_orthS
#print axioms Open.YangMillsC.GaussRotS.qR_orthS
#print axioms Open.YangMillsC.GaussRotS.bi_invS
