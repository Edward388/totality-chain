/-
  ym/GaussRot — T45, H0 step 6: rotation invariance of the Gaussian moment functional.

  For a matrix O with orthonormal rows (Σ_m O_im O_lm = δ_il, i, l < n) and the substitution x ↦ Ox,
    Gp_lin        G(L_i · S) = Σ_m O_im G(x_m · S)
    mix_chain     Σ_m O_im (chain-rule sum for ∂_m) ≡ the δ-collapsed sum           (orthogonality)
    rot_ibp       G(x_i x^α ∘ O) = α_i G(x^{α−e_i} ∘ O)                            (IBP survives the substitution)
    rot_inv       G(x^α ∘ O) = G(x^α)                                               (uniqueness, unique_mono)
  Lean 4 core only, proofs by hand, no axioms.
-/
import ym.GaussSubst

namespace GaussRot

open SU2Char Gauss GaussPoly GaussSubst

variable {R : Type} (K : DetChain.CRing R)

def sumK (f : Nat → R) : Nat → R
  | 0 => K.zero
  | m + 1 => K.add (sumK f m) (f m)

theorem sumK_ext (f g : Nat → R) (h : ∀ x, f x = g x) : ∀ m, sumK K f m = sumK K g m
  | 0 => rfl
  | m + 1 => by show K.add (sumK K f m) (f m) = K.add (sumK K g m) (g m); rw [sumK_ext f g h m, h m]

theorem sumK_extB (f g : Nat → R) : ∀ m, (∀ x, x < m → f x = g x) → sumK K f m = sumK K g m
  | 0, _ => rfl
  | m + 1, h => by
    show K.add (sumK K f m) (f m) = K.add (sumK K g m) (g m)
    rw [sumK_extB f g m (fun x hx => h x (Nat.lt_succ_of_lt hx)), h m (Nat.lt_succ_self m)]

theorem sumK_add (f g : Nat → R) : ∀ m, sumK K (fun x => K.add (f x) (g x)) m = K.add (sumK K f m) (sumK K g m)
  | 0 => by show K.zero = K.add K.zero K.zero; rw [K.zero_add]
  | m + 1 => by
    show K.add (sumK K (fun x => K.add (f x) (g x)) m) (K.add (f m) (g m)) = K.add (K.add (sumK K f m) (f m)) (K.add (sumK K g m) (g m))
    rw [sumK_add f g m]
    generalize sumK K f m = a; generalize sumK K g m = b; generalize f m = c; generalize g m = d
    lib_ring

theorem sumK_mul (f : Nat → R) (c : R) : ∀ m, sumK K (fun x => K.mul (f x) c) m = K.mul (sumK K f m) c
  | 0 => by show K.zero = K.mul K.zero c; rw [K.mul_comm, DetChain.mul_zero]
  | m + 1 => by
    show K.add (sumK K (fun x => K.mul (f x) c) m) (K.mul (f m) c) = K.mul (K.add (sumK K f m) (f m)) c
    rw [sumK_mul f c m]
    generalize sumK K f m = a; generalize f m = b
    lib_ring

/-- orthonormal rows -/
def Orth (n : Nat) (O : Nat → Nat → R) : Prop :=
  ∀ i l, i < n → l < n → sumK K (fun m => K.mul (O i m) (O l m)) n = if i = l then K.one else K.zero

theorem Gp_scale (c : R) : ∀ p : List (Term R), Gp K (scaleT K c p) = K.mul c (Gp K p)
  | [] => by show K.zero = K.mul c K.zero; rw [DetChain.mul_zero]
  | t :: p => by
    show K.add (K.mul (K.mul c t.1) (cN K (GM t.2))) (Gp K (scaleT K c p)) = K.mul c (K.add (K.mul t.1 (cN K (GM t.2))) (Gp K p))
    rw [Gp_scale c p]; lib_ring

theorem Gp_eq_Bf (n : Nat) (p : List (Term R)) (hp : LenP n p) : Gp K p = Bf K p (one K n) := by
  rw [← Gp_mulP, mulP_one K n p hp, Gp_scale, K.one_mul]

theorem Bf_mulP_left (P X r : List (Term R)) : Bf K (mulP K P X) r = Bf K X (mulP K P r) := by
  calc Bf K (mulP K P X) r = Bf K (mulP K X P) r := Bf_mulP_swap K r P X
    _ = Bf K X (mulP K P r) := Bf_assoc K P r X

/-! ### the substituted linear form against a polynomial -/

theorem addE_zeros_l : ∀ (β : List Nat), addE (zerosL β.length) β = β
  | [] => rfl
  | b :: β => by show (0 + b) :: addE (zerosL β.length) β = b :: β; rw [addE_zeros_l β, Nat.zero_add]

theorem addE_unit (n m : Nat) (hm : m < n) (β : List Nat) (hb : β.length = n) : addE (unitE n m) β = incAt m β := by
  show addE (incAt m (zerosL n)) β = incAt m β
  rw [addE_comm, ← inc_addE m β (zerosL n) (by rw [len_zeros]; exact hm) (by rw [len_zeros]; exact hb), ← hb, addE_comm,
    addE_zeros_l]

theorem Gp_map_unit (n m : Nat) (hm : m < n) (c : R) : ∀ S : List (Term R), LenP n S →
    Gp K (S.map (mulT K (c, unitE n m))) = K.mul c (Gp K (xi m S))
  | [], _ => by show K.zero = K.mul c K.zero; rw [DetChain.mul_zero]
  | t :: S, h => by
    show K.add (K.mul (K.mul c t.1) (cN K (GM (addE (unitE n m) t.2)))) (Gp K (S.map (mulT K (c, unitE n m))))
      = K.mul c (K.add (K.mul t.1 (cN K (GM (incAt m t.2)))) (Gp K (xi m S)))
    rw [addE_unit n m hm t.2 h.1, Gp_map_unit n m hm c S h.2]; lib_ring

theorem Gp_linF (n : Nat) (O : Nat → Nat → R) (i : Nat) (S : List (Term R)) (hS : LenP n S) :
    ∀ m, m ≤ n → Gp K (mulP K (linF n O i m) S) = sumK K (fun x => K.mul (O i x) (Gp K (xi x S))) m
  | 0, _ => rfl
  | m + 1, hm => by
    show Gp K (mulP K (linF n O i m ++ [(O i m, unitE n m)]) S) = K.add (sumK K _ m) (K.mul (O i m) (Gp K (xi m S)))
    rw [mulP_app_l, Gp_app, Gp_linF n O i S hS m (Nat.le_of_succ_le hm)]
    show _ = K.add _ _
    have e : Gp K (mulP K [(O i m, unitE n m)] S) = K.mul (O i m) (Gp K (xi m S)) := by
      show Gp K (S.map (mulT K (O i m, unitE n m)) ++ []) = _
      rw [Gp_app, Gp_map_unit K n m hm (O i m) S hS]
      show K.add _ K.zero = _; rw [DetChain.add_zero']
    rw [e]

/-! ### orthogonality collapses the chain-rule sums -/

/-- the δ-collapsed sum: α_{i−k} · x^{α−e_{i−k}} ∘ O -/
def tgt (n : Nat) (O : Nat → Nat → R) (i : Nat) : Nat → List Nat → List (Term R)
  | _, [] => []
  | k, a :: α => (if i = k then scaleT K (cN K a) (substM K n O k ((a - 1) :: α)) else []) ++
      mulP K (powP K n (lin n O k) a) (tgt n O i (k + 1) α)

theorem mix_chain (n : Nat) (O : Nat → Nat → R) (hO : Orth K n O) (i : Nat) (hi : i < n) :
    ∀ (α : List Nat) (k : Nat), k + α.length ≤ n → ∀ r : List (Term R), LenP n r →
    sumK K (fun m => K.mul (O i m) (Bf K (chainT K n O m k α) r)) n = Bf K (tgt K n O i k α) r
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
    have ih := mix_chain n O hO i hi α (k + 1) hk' (mulP K P r) hr'
    let B1 := Bf K (substM K n O k ((a - 1) :: α)) r
    have e1 : ∀ m, Bf K (chainT K n O m k (a :: α)) r
        = K.add (K.mul (K.mul (O k m) (cN K a)) B1) (Bf K (chainT K n O m (k + 1) α) (mulP K P r)) := by
      intro m
      show Bf K (scaleT K (K.mul (O k m) (cN K a)) (substM K n O k ((a - 1) :: α)) ++ mulP K P (chainT K n O m (k + 1) α)) r = _
      rw [Bf_app_l, Bf_scale, Bf_mulP_left]
    have e2 : Bf K (tgt K n O i k (a :: α)) r = K.add (Bf K (if i = k then scaleT K (cN K a) (substM K n O k ((a - 1) :: α)) else []) r)
        (Bf K (tgt K n O i (k + 1) α) (mulP K P r)) := by
      show Bf K (_ ++ mulP K P (tgt K n O i (k + 1) α)) r = _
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
            (Bf K (tgt K n O i (k + 1) α) (mulP K P r)) := by rw [sumK_mul, ih]
      _ = Bf K (tgt K n O i k (a :: α)) r := by
          rw [e2, hO i k hi hkn]
          by_cases h : i = k
          · rw [if_pos h, if_pos h, Bf_scale, K.one_mul]
          · rw [if_neg h, if_neg h]
            show K.add (K.mul K.zero _) _ = K.add K.zero _
            rw [K.mul_comm, DetChain.mul_zero]

theorem tgt_low (n : Nat) (O : Nat → Nat → R) (i : Nat) :
    ∀ (α : List Nat) (k : Nat), i < k → ∀ r : List (Term R), Bf K (tgt K n O i k α) r = K.zero
  | [], _, _, _ => rfl
  | a :: α, k, h, r => by
    show Bf K (_ ++ mulP K (powP K n (lin n O k) a) (tgt K n O i (k + 1) α)) r = K.zero
    rw [Bf_app_l, Bf_mulP_left, if_neg (Nat.ne_of_lt h), tgt_low n O i α (k + 1) (Nat.lt_succ_of_lt h)]
    show K.add K.zero K.zero = K.zero; rw [K.zero_add]

theorem tgt_at (n : Nat) (O : Nat → Nat → R) :
    ∀ (α : List Nat) (k j : Nat) (r : List (Term R)),
    Bf K (tgt K n O (k + j) k α) r = K.mul (cN K (nthE j α)) (Bf K (substM K n O k (decAt j α)) r)
  | [], k, j, r => by
    have : nthE j ([] : List Nat) = 0 := by cases j <;> rfl
    rw [this]; show K.zero = K.mul K.zero _; rw [K.mul_comm, DetChain.mul_zero]
  | a :: α, k, 0, r => by
    show Bf K ((if k = k then scaleT K (cN K a) (substM K n O k ((a - 1) :: α)) else []) ++
      mulP K (powP K n (lin n O k) a) (tgt K n O k (k + 1) α)) r = K.mul (cN K a) (Bf K (substM K n O k ((a - 1) :: α)) r)
    rw [if_pos rfl, Bf_app_l, Bf_scale, Bf_mulP_left, tgt_low K n O k α (k + 1) (Nat.lt_succ_self k), DetChain.add_zero']
  | a :: α, k, j + 1, r => by
    have e : k + (j + 1) = k + 1 + j := by lib_nat
    rw [e]
    have hne : k + 1 + j ≠ k := Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.lt_succ_self k) (Nat.le_add_right (k + 1) j))
    show Bf K ((if k + 1 + j = k then scaleT K (cN K a) (substM K n O k ((a - 1) :: α)) else []) ++
      mulP K (powP K n (lin n O k) a) (tgt K n O (k + 1 + j) (k + 1) α)) r
      = K.mul (cN K (nthE j α)) (Bf K (mulP K (powP K n (lin n O k) a) (substM K n O (k + 1) (decAt j α))) r)
    rw [if_neg hne, Bf_app_l, Bf_mulP_left, Bf_mulP_left, tgt_at n O α (k + 1) j]
    show K.add K.zero _ = _; rw [K.zero_add]

/-! ### raising an exponent multiplies by the linear form -/

theorem subst_inc (n : Nat) (O : Nat → Nat → R) :
    ∀ (α : List Nat) (k i : Nat), i < α.length →
    Eqv K n (substM K n O k (incAt i α)) (mulP K (lin n O (k + i)) (substM K n O k α))
  | [], _, _, h => absurd h (Nat.not_lt_zero _)
  | a :: α, k, 0, _ => by
    let L := lin n O k
    have hL : LenP n L := lenP_linF n O k n
    let P := powP K n L a
    have hP : LenP n P := lenP_pow K n L hL a
    let S := substM K n O (k + 1) α
    have hS : LenP n S := lenP_substM K n O (k + 1) α
    show Eqv K n (mulP K (mulP K P L) S) (mulP K L (mulP K P S))
    rw [mulP_assoc]
    refine eqv_trans K n _ _ _ (eqv_mul_l K n _ _ P hP (eqv_mul_comm K n L S)) ?_
    rw [← mulP_assoc]
    exact eqv_mul_comm K n _ _
  | a :: α, k, i + 1, h => by
    have ih := subst_inc n O α (k + 1) i (Nat.lt_of_succ_lt_succ h)
    have e : k + (i + 1) = k + 1 + i := by lib_nat
    rw [e]
    let L := lin n O (k + 1 + i)
    have hL : LenP n L := lenP_linF n O (k + 1 + i) n
    let P := powP K n (lin n O k) a
    have hP : LenP n P := lenP_pow K n _ (lenP_linF n O k n) a
    let S := substM K n O (k + 1) α
    have hS : LenP n S := lenP_substM K n O (k + 1) α
    show Eqv K n (mulP K P (substM K n O (k + 1) (incAt i α))) (mulP K L (mulP K P S))
    refine eqv_trans K n _ _ _ (eqv_mul_l K n _ _ P hP ih) ?_
    rw [← mulP_assoc, ← mulP_assoc]
    exact eqv_mul_r K n _ _ S hS (eqv_mul_comm K n P L)

/-! ### integration by parts survives the orthogonal substitution -/

theorem rot_ibp (n : Nat) (O : Nat → Nat → R) (hO : Orth K n O) (α : List Nat) (hl : α.length = n) (i : Nat) (hi : i < n) :
    Gp K (substM K n O 0 (incAt i α)) = K.mul (cN K (nthE i α)) (Gp K (substM K n O 0 (decAt i α))) := by
  let S := substM K n O 0 α
  have hS : LenP n S := lenP_substM K n O 0 α
  have hone := lenP_one K n
  have si := subst_inc K n O α 0 i (by rw [hl]; exact hi)
  rw [Nat.zero_add] at si
  have ta := tgt_at K n O α 0 i (one K n)
  rw [Nat.zero_add] at ta
  rw [Gp_eq_Bf K n _ (lenP_substM K n O 0 _), si _ hone, ← Gp_eq_Bf K n (mulP K (lin n O i) S) (lenP_mulP K n S hS _ (lenP_linF n O i n)),
    Gp_eq_Bf K n _ (lenP_substM K n O 0 _), ← ta]
  show Gp K (mulP K (linF n O i n) S) = _
  rw [Gp_linF K n O i S hS n (Nat.le_refl n)]
  rw [← mix_chain K n O hO i hi α 0 (by rw [Nat.zero_add, hl]; exact Nat.le_refl n) (one K n) hone]
  refine sumK_extB K _ _ n (fun m hm => ?_)
  rw [Gp_ibp K m S (wide_of_len n m hm S hS), Gp_eq_Bf K n _ (lenP_dP K n m S hS), chain K n O m hm 0 α (one K n) hone]

/-! ### rotation invariance -/

def substP (n : Nat) (O : Nat → Nat → R) : List (Term R) → List (Term R)
  | [] => []
  | t :: p => scaleT K t.1 (substM K n O 0 t.2) ++ substP n O p

theorem Gp_substP1 (n : Nat) (O : Nat → Nat → R) (c : R) (α : List Nat) :
    Gp K (substP K n O [(c, α)]) = K.mul c (Gp K (substM K n O 0 α)) := by
  show Gp K (scaleT K c (substM K n O 0 α) ++ []) = _
  rw [Gp_app, Gp_scale]; show K.add _ K.zero = _; rw [DetChain.add_zero']

theorem Gp_mulP_one (n : Nat) (X : List (Term R)) (hX : LenP n X) : Gp K (mulP K (one K n) X) = Gp K X := by
  rw [Gp_mulP, Bf_comm, ← Gp_eq_Bf K n X hX]

theorem Gp_subst_zeros (n : Nat) (O : Nat → Nat → R) : ∀ (m k : Nat), Gp K (substM K n O k (zerosL m)) = K.one
  | 0, _ => by
    show K.add (K.mul K.one (cN K (GM (zerosL n)))) K.zero = K.one
    rw [GM_zeros, SU2CharExp.cN_one, K.one_mul, DetChain.add_zero']
  | m + 1, k => by
    show Gp K (mulP K (one K n) (substM K n O (k + 1) (zerosL m))) = K.one
    rw [Gp_mulP_one K n _ (lenP_substM K n O (k + 1) _), Gp_subst_zeros n O m (k + 1)]

/-- **Rotation invariance of the Gaussian moments:** for O with orthonormal rows, G(x^α ∘ O) = G(x^α). -/
theorem rot_inv (n : Nat) (O : Nat → Nat → R) (hO : Orth K n O) (α : List Nat) (hl : α.length = n) :
    Gp K (substM K n O 0 α) = cN K (GM α) := by
  have u := unique_mono K (fun p => Gp K (substP K n O p)) n
    (fun c β => by
      show Gp K (substP K n O [(c, β)]) = K.mul c (Gp K (substP K n O [(K.one, β)]))
      rw [Gp_substP1, Gp_substP1, K.one_mul])
    (by show Gp K (substP K n O [(K.one, zerosL n)]) = K.one
        rw [Gp_substP1, K.one_mul, Gp_subst_zeros])
    (fun i β hi hb => by
      show Gp K (substP K n O [(K.one, incAt i β)]) = Gp K (substP K n O [(K.mul K.one (cN K (nthE i β)), decAt i β)])
      rw [Gp_substP1, Gp_substP1, rot_ibp K n O hO β hb i hi, K.one_mul, K.one_mul])
    (sumL α) α hl (Nat.le_refl _)
  have e : Gp K (substP K n O [(K.one, α)]) = Gp K (substM K n O 0 α) := by rw [Gp_substP1, K.one_mul]
  rw [← e]; exact u

end GaussRot

#print axioms GaussRot.rot_ibp
#print axioms GaussRot.rot_inv
