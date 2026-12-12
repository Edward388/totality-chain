/-
  ym/GaussSubst — T45, H0 step 4: linear forms, their powers and derivatives (up to test-equivalence).

  n variables, a matrix O (entries O k j). Unit exponents e_j = incAt j 0, the constant polynomial one = [(1, 0)],
    lin O k  = Σ_{j<n} O_kj x_j,   powP L a = L^a.
    dP_unit         ∂_j x_m = δ_{jm}
    dP_lin          ∂_j L_k ≡ O_kj · 1
    scale_mulP      (c·A)·B = c·(A·B)
    dP_pow          ∂_j L^{a+1} ≡ (a+1) · L^a · ∂_j L
  Lean 4 core only, proofs by hand, no axioms.
-/
import ym.GaussPoly

namespace GaussSubst

open SU2Char Gauss GaussPoly

variable {R : Type} (K : DetChain.CRing R)

theorem nth_zeros : ∀ (j n : Nat), nthE j (zerosL n) = 0
  | 0, 0 => rfl
  | _ + 1, 0 => rfl
  | 0, _ + 1 => rfl
  | j + 1, n + 1 => nth_zeros j n

theorem len_zeros : ∀ n, (zerosL n).length = n
  | 0 => rfl
  | n + 1 => congrArg Nat.succ (len_zeros n)

/-- x_m as an exponent list -/
def unitE (n m : Nat) : List Nat := incAt m (zerosL n)

theorem nth_unit_self : ∀ (n m : Nat), m < n → nthE m (unitE n m) = 1
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | _ + 1, 0, _ => rfl
  | n + 1, m + 1, h => nth_unit_self n m (Nat.lt_of_succ_lt_succ h)

theorem nth_unit_ne : ∀ (n m j : Nat), j ≠ m → nthE j (unitE n m) = 0
  | 0, 0, 0, h => absurd rfl h
  | 0, 0, _ + 1, _ => rfl
  | 0, _ + 1, 0, _ => rfl
  | 0, _ + 1, _ + 1, _ => rfl
  | _ + 1, 0, 0, h => absurd rfl h
  | n + 1, 0, j + 1, _ => nth_zeros j n
  | n + 1, m + 1, 0, _ => rfl
  | n + 1, m + 1, j + 1, h => nth_unit_ne n m j (fun e => h (by rw [e]))

theorem dec_unit_self : ∀ (n m : Nat), m < n → decAt m (unitE n m) = zerosL n
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | _ + 1, 0, _ => rfl
  | n + 1, m + 1, h => by
    show 0 :: decAt m (unitE n m) = 0 :: zerosL n
    rw [dec_unit_self n m (Nat.lt_of_succ_lt_succ h)]

def one (n : Nat) : List (Term R) := [(K.one, zerosL n)]

def linF (n : Nat) (O : Nat → Nat → R) (k : Nat) : Nat → List (Term R)
  | 0 => []
  | m + 1 => linF n O k m ++ [(O k m, unitE n m)]

def lin (n : Nat) (O : Nat → Nat → R) (k : Nat) : List (Term R) := linF n O k n

def powP (n : Nat) (L : List (Term R)) : Nat → List (Term R)
  | 0 => one K n
  | a + 1 => mulP K (powP n L a) L

theorem app_nil {α : Type} : ∀ L : List α, L ++ [] = L
  | [] => rfl
  | x :: L => by show x :: (L ++ []) = x :: L; rw [app_nil L]

theorem eqv_zero_term (n : Nat) (δ : List Nat) : Eqv K n [(K.zero, δ)] [] := fun r _ => by
  rw [Bf_single, row_zero_coef]; rfl

theorem dP_app' (j : Nat) (L1 L2 : List (Term R)) : dP K j (L1 ++ L2) = dP K j L1 ++ dP K j L2 := dP_app K j L1 L2

/-- **∂_j of the m-term partial linear form.** -/
theorem dP_linF (n : Nat) (O : Nat → Nat → R) (k j : Nat) (hj : j < n) : ∀ m, m ≤ n →
    Eqv K n (dP K j (linF n O k m)) (if j < m then scaleT K (O k j) (one K n) else [])
  | 0, _ => by
    show Eqv K n [] (if j < 0 then _ else [])
    rw [MaskSum.ineg (Nat.not_lt_zero j)]; exact eqv_refl K n _
  | m + 1, hm => by
    show Eqv K n (dP K j (linF n O k m ++ [(O k m, unitE n m)])) _
    rw [dP_app']
    have ih := dP_linF n O k j hj m (Nat.le_of_succ_le hm)
    by_cases e : j = m
    · -- the new term is ∂_j x_j = 1
      have nl : ¬ j < m := by rw [e]; exact Nat.lt_irrefl m
      rw [MaskSum.ineg nl] at ih
      rw [MaskSum.ip (show j < m + 1 by rw [e]; exact Nat.lt_succ_self m)]
      have t : dP K j [(O k m, unitE n m)] = scaleT K (O k j) (one K n) := by
        show [(K.mul (O k m) (cN K (nthE j (unitE n m))), decAt j (unitE n m))] = [(K.mul (O k j) K.one, zerosL n)]
        rw [e, nth_unit_self n m (by rw [← e]; exact hj), dec_unit_self n m (by rw [← e]; exact hj), SU2CharExp.cN_one]
      rw [t]
      exact eqv_app K n _ _ _ _ ih (eqv_refl K n _)
    · have t : Eqv K n (dP K j [(O k m, unitE n m)]) [] := by
        show Eqv K n [(K.mul (O k m) (cN K (nthE j (unitE n m))), decAt j (unitE n m))] []
        rw [nth_unit_ne n m j e, show cN K 0 = K.zero from rfl, DetChain.mul_zero]
        exact eqv_zero_term K n _
      have h2 := eqv_app K n _ _ _ _ ih t
      by_cases hl : j < m
      · rw [MaskSum.ip hl] at h2; rw [MaskSum.ip (Nat.lt_succ_of_lt hl)]
        refine eqv_trans K n _ _ _ h2 ?_
        rw [app_nil]; exact eqv_refl K n _
      · rw [MaskSum.ineg hl] at h2
        rw [MaskSum.ineg (fun h => hl (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ h) e))]
        exact h2

/-- **∂_j L_k ≡ O_kj.** -/
theorem dP_lin (n : Nat) (O : Nat → Nat → R) (k j : Nat) (hj : j < n) :
    Eqv K n (dP K j (lin n O k)) (scaleT K (O k j) (one K n)) := by
  have := dP_linF K n O k j hj n (Nat.le_refl n)
  rw [MaskSum.ip hj] at this; exact this

theorem len_unit (n m : Nat) : (unitE n m).length = n := (len_incAt m (zerosL n)).trans (len_zeros n)

theorem lenP_one (n : Nat) : LenP n (one K n) := ⟨len_zeros n, trivial⟩

theorem lenP_linF (n : Nat) (O : Nat → Nat → R) (k : Nat) : ∀ m, LenP n (linF n O k m)
  | 0 => trivial
  | m + 1 => lenP_app n _ _ (lenP_linF n O k m) ⟨len_unit n m, trivial⟩

theorem lenP_pow (n : Nat) (L : List (Term R)) (hL : LenP n L) : ∀ a, LenP n (powP K n L a)
  | 0 => lenP_one K n
  | a + 1 => lenP_mulP K n L hL _ (lenP_pow n L hL a)

theorem lenP_scale (n : Nat) (c : R) : ∀ p : List (Term R), LenP n p → LenP n (scaleT K c p)
  | [], _ => trivial
  | _ :: p, h => ⟨h.1, lenP_scale n c p h.2⟩

theorem scale_map (c : R) (t : Term R) : ∀ B : List (Term R), B.map (mulT K (K.mul c t.1, t.2)) = scaleT K c (B.map (mulT K t))
  | [] => rfl
  | s :: B => by
    show (K.mul (K.mul c t.1) s.1, addE t.2 s.2) :: _ = (K.mul c (K.mul t.1 s.1), addE t.2 s.2) :: _
    rw [K.mul_assoc, scale_map c t B]
    rfl

theorem scale_app (c : R) (L1 L2 : List (Term R)) : scaleT K c (L1 ++ L2) = scaleT K c L1 ++ scaleT K c L2 :=
  map_app' _ L1 L2

/-- **(c·A)·B = c·(A·B).** -/
theorem scale_mulP (c : R) (B : List (Term R)) : ∀ A : List (Term R), mulP K (scaleT K c A) B = scaleT K c (mulP K A B)
  | [] => rfl
  | t :: A => by
    show B.map (mulT K (K.mul c t.1, t.2)) ++ mulP K (scaleT K c A) B = scaleT K c (B.map (mulT K t) ++ mulP K A B)
    rw [scale_map, scale_mulP c B A, scale_app]

theorem eqv_scale_one (n : Nat) (p : List (Term R)) : Eqv K n (scaleT K K.one p) p := fun r _ => by
  rw [Bf_scale, K.one_mul]

theorem eqv_add_scale (n : Nat) (c : R) (p : List (Term R)) : Eqv K n (scaleT K c p ++ p) (scaleT K (K.add c K.one) p) :=
  fun r _ => by rw [Bf_app_l, Bf_scale, Bf_scale]; lib_ring

theorem dP_one (n j : Nat) : Eqv K n (dP K j (one K n)) [] := by
  show Eqv K n [(K.mul K.one (cN K (nthE j (zerosL n))), decAt j (zerosL n))] []
  rw [nth_zeros, show cN K 0 = K.zero from rfl, DetChain.mul_zero]
  exact eqv_zero_term K n _

theorem mulP_nil (B : List (Term R)) : mulP K [] B = [] := rfl

/-- **∂_j L^{a+1} ≡ (a+1) · L^a · ∂_j L.** -/
theorem dP_pow (n j : Nat) (L : List (Term R)) (hL : LenP n L) : ∀ a,
    Eqv K n (dP K j (powP K n L (a + 1))) (scaleT K (cN K (a + 1)) (mulP K (powP K n L a) (dP K j L)))
  | 0 => by
    show Eqv K n (dP K j (mulP K (one K n) L)) _
    refine eqv_trans K n _ _ _ (leib_eqv K n j (one K n) L) ?_
    have h1 : Eqv K n (mulP K (dP K j (one K n)) L) [] := by
      have := eqv_mul_r K n _ [] L hL (dP_one K n j)
      rw [mulP_nil] at this; exact this
    have h2 := eqv_app K n _ _ _ _ h1 (eqv_refl K n (mulP K (one K n) (dP K j L)))
    refine eqv_trans K n _ _ _ h2 ?_
    show Eqv K n (mulP K (one K n) (dP K j L)) (scaleT K (K.add K.one K.zero) (mulP K (one K n) (dP K j L)))
    rw [DetChain.add_zero']
    exact eqv_symm K n _ _ (eqv_scale_one K n _)
  | a + 1 => by
    have ih := dP_pow n j L hL a
    let P := powP K n L a
    let dL := dP K j L
    have hP := lenP_pow K n L hL a
    have hdL := lenP_dP K n j L hL
    show Eqv K n (dP K j (mulP K (powP K n L (a + 1)) L)) _
    refine eqv_trans K n _ _ _ (leib_eqv K n j _ L) ?_
    -- first summand
    have s1 : Eqv K n (mulP K (dP K j (powP K n L (a + 1))) L) (scaleT K (cN K (a + 1)) (mulP K (powP K n L (a + 1)) dL)) := by
      refine eqv_trans K n _ _ _ (eqv_mul_r K n _ _ L hL ih) ?_
      rw [scale_mulP]
      refine eqv_scale K n _ _ _ ?_
      refine eqv_trans K n _ _ _ (eqv_mul_assoc K n P dL L) ?_
      refine eqv_trans K n _ _ _ (eqv_mul_l K n _ _ P hP (eqv_mul_comm K n dL L)) ?_
      exact eqv_symm K n _ _ (eqv_mul_assoc K n P L dL)
    refine eqv_trans K n _ _ _ (eqv_app K n _ _ _ _ s1 (eqv_refl K n _)) ?_
    have := eqv_add_scale K n (cN K (a + 1)) (mulP K (powP K n L (a + 1)) dL)
    have e : cN K (a + 1 + 1) = K.add (cN K (a + 1)) K.one := by
      show K.add K.one (cN K (a + 1)) = _; rw [K.add_comm]
    rw [e]; exact this

/-! ### substitution of monomials and the chain rule -/

/-- x^α ↦ Π_i L_{k+i}^{α_i} -/
def substM (n : Nat) (O : Nat → Nat → R) : Nat → List Nat → List (Term R)
  | _, [] => one K n
  | k, a :: α => mulP K (powP K n (lin n O k) a) (substM n O (k + 1) α)

theorem lenP_substM (n : Nat) (O : Nat → Nat → R) : ∀ (k : Nat) (α : List Nat), LenP n (substM K n O k α)
  | _, [] => lenP_one K n
  | k, a :: α => lenP_mulP K n _ (lenP_substM n O (k + 1) α) _ (lenP_pow K n _ (lenP_linF n O k n) a)

theorem scale_scale (c d : R) (p : List (Term R)) : scaleT K c (scaleT K d p) = scaleT K (K.mul c d) p := by
  induction p with
  | nil => rfl
  | cons t p ih => show (K.mul c (K.mul d t.1), t.2) :: scaleT K c (scaleT K d p) = (K.mul (K.mul c d) t.1, t.2) :: scaleT K (K.mul c d) p; rw [ih, K.mul_assoc]

theorem map_mulT_scale (c : R) (t : Term R) : ∀ B : List (Term R), (scaleT K c B).map (mulT K t) = scaleT K c (B.map (mulT K t))
  | [] => rfl
  | s :: B => by
    show (K.mul t.1 (K.mul c s.1), addE t.2 s.2) :: (scaleT K c B).map (mulT K t)
      = (K.mul c (K.mul t.1 s.1), addE t.2 s.2) :: scaleT K c (B.map (mulT K t))
    rw [map_mulT_scale c t B]
    have : K.mul t.1 (K.mul c s.1) = K.mul c (K.mul t.1 s.1) := by lib_ring
    rw [this]

/-- A·(c·B) = c·(A·B) -/
theorem mulP_scale_r (c : R) (B : List (Term R)) : ∀ A : List (Term R), mulP K A (scaleT K c B) = scaleT K c (mulP K A B)
  | [] => rfl
  | t :: A => by
    show (scaleT K c B).map (mulT K t) ++ mulP K A (scaleT K c B) = scaleT K c (B.map (mulT K t) ++ mulP K A B)
    rw [map_mulT_scale, mulP_scale_r c B A, scale_app]

theorem eqv_scale_zero (n : Nat) (p : List (Term R)) : Eqv K n (scaleT K K.zero p) [] := fun r _ => by
  rw [Bf_scale, K.mul_comm, DetChain.mul_zero]; rfl

theorem addE_zeros : ∀ (α : List Nat), addE α (zerosL α.length) = α
  | [] => rfl
  | a :: α => by show (a + 0) :: addE α (zerosL α.length) = a :: α; rw [addE_zeros α]; rfl

theorem mulP_one (n : Nat) : ∀ p : List (Term R), LenP n p → mulP K p (one K n) = scaleT K K.one p
  | [], _ => rfl
  | t :: p, h => by
    show (K.mul t.1 K.one, addE t.2 (zerosL n)) :: mulP K p (one K n) = (K.mul K.one t.1, t.2) :: scaleT K K.one p
    rw [show addE t.2 (zerosL n) = t.2 by rw [← h.1, addE_zeros], mulP_one n p h.2, K.mul_comm t.1 K.one]

/-- the chain-rule right-hand side Σ_i O_{k+i,j} α_i · substM k (α − e_i) -/
def chainT (n : Nat) (O : Nat → Nat → R) (j : Nat) : Nat → List Nat → List (Term R)
  | _, [] => []
  | k, a :: α => scaleT K (K.mul (O k j) (cN K a)) (substM K n O k ((a - 1) :: α)) ++
      mulP K (powP K n (lin n O k) a) (chainT n O j (k + 1) α)

/-- **Chain rule** ∂_j (x^α ∘ O) ≡ Σ_i O_{k+i,j} α_i (x^{α−e_i} ∘ O). -/
theorem chain (n : Nat) (O : Nat → Nat → R) (j : Nat) (hj : j < n) :
    ∀ (k : Nat) (α : List Nat), Eqv K n (dP K j (substM K n O k α)) (chainT K n O j k α)
  | _, [] => dP_one K n j
  | k, a :: α => by
    have ih := chain n O j hj (k + 1) α
    let L := lin n O k
    have hL : LenP n L := lenP_linF n O k n
    let S := substM K n O (k + 1) α
    have hS : LenP n S := lenP_substM K n O (k + 1) α
    show Eqv K n (dP K j (mulP K (powP K n L a) S)) _
    refine eqv_trans K n _ _ _ (leib_eqv K n j _ S) ?_
    refine eqv_app K n _ _ _ _ ?_ (eqv_mul_l K n _ _ _ (lenP_pow K n L hL a) ih)
    cases a with
    | zero =>
      have h1 : Eqv K n (mulP K (dP K j (one K n)) S) [] := by
        have := eqv_mul_r K n _ [] S hS (dP_one K n j); rw [mulP_nil] at this; exact this
      refine eqv_trans K n _ _ _ h1 (eqv_symm K n _ _ ?_)
      show Eqv K n (scaleT K (K.mul (O k j) K.zero) _) []
      rw [DetChain.mul_zero]; exact eqv_scale_zero K n _
    | succ b =>
      -- ∂_j L^{b+1} · S ≡ (b+1) L^b (O_kj · 1) S ≡ O_kj (b+1) L^b S
      have d1 := eqv_mul_r K n _ _ S hS (dP_pow K n j L hL b)
      refine eqv_trans K n _ _ _ d1 ?_
      rw [scale_mulP]
      have d2 : Eqv K n (mulP K (mulP K (powP K n L b) (dP K j L)) S)
          (mulP K (mulP K (powP K n L b) (scaleT K (O k j) (one K n))) S) :=
        eqv_mul_r K n _ _ S hS (eqv_mul_l K n _ _ _ (lenP_pow K n L hL b) (dP_lin K n O k j hj))
      refine eqv_trans K n _ _ _ (eqv_scale K n _ _ _ d2) ?_
      rw [mulP_scale_r, mulP_one K n _ (lenP_pow K n L hL b), scale_mulP, scale_mulP, scale_scale, scale_scale]
      show Eqv K n (scaleT K (K.mul (K.mul (cN K (b + 1)) (O k j)) K.one) (mulP K (powP K n L b) S))
        (scaleT K (K.mul (O k j) (cN K (b + 1))) (mulP K (powP K n L b) S))
      have e : K.mul (K.mul (cN K (b + 1)) (O k j)) K.one = K.mul (O k j) (cN K (b + 1)) := by lib_ring
      rw [e]; exact eqv_refl K n _

end GaussSubst

#print axioms GaussSubst.dP_lin
#print axioms GaussSubst.dP_pow
#print axioms GaussSubst.chain
