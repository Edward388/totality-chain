/-
  ym/GaussHermite — T45, H0 positivity, step 1: the Gaussian adjoint and the Rodrigues formula.

  Creation operator a*_i f = x_i f − ∂_i f; Hermite polynomials He_k(x_i) = (a*_i)^k 1.
    gp_comm     G(f g) = G(g f)
    adj         G((a*_i f) g) = G(f ∂_i g)                    (IBP + Leibniz)
    rodrigues   G(((a*_i)^k f) g) = G(f ∂_i^k g)
    herm_dk     G(He_k(x_i) · g) = G(∂_i^k g)
  Next: [∂_i, a*_i] = 1, hence G(He_α He_β) = α! δ_αβ and G(p²) = Σ α! c_α² ≥ 0 (positivity of the Haar functional).
  Lean 4 core only, proofs by hand, no axioms.
-/
import ym.GaussH0

namespace GaussHermite

open SU2Char Gauss GaussPoly GaussSubst GaussRot

variable {R : Type} (K : DetChain.CRing R)

def cre (i : Nat) (f : List (Term R)) : List (Term R) := xi i f ++ scaleT K (K.neg K.one) (dP K i f)

def creK (i : Nat) : Nat → List (Term R) → List (Term R)
  | 0, f => f
  | k + 1, f => cre K i (creK i k f)

def dPk (i : Nat) : Nat → List (Term R) → List (Term R)
  | 0, g => g
  | k + 1, g => dP K i (dPk i k g)

theorem lenP_cre (n i : Nat) (f : List (Term R)) (hf : LenP n f) : LenP n (cre K i f) :=
  lenP_app n _ _ (lenP_xi n i f hf) (lenP_scale K n _ _ (lenP_dP K n i f hf))

theorem lenP_creK (n i : Nat) : ∀ k (f : List (Term R)), LenP n f → LenP n (creK K i k f)
  | 0, _, h => h
  | k + 1, f, h => lenP_cre K n i _ (lenP_creK n i k f h)

theorem lenP_dPk (n i : Nat) : ∀ k (g : List (Term R)), LenP n g → LenP n (dPk K i k g)
  | 0, _, h => h
  | k + 1, g, h => lenP_dP K n i _ (lenP_dPk n i k g h)

theorem dPk_comm (i : Nat) : ∀ k (g : List (Term R)), dPk K i k (dP K i g) = dP K i (dPk K i k g)
  | 0, _ => rfl
  | k + 1, g => by show dP K i (dPk K i k (dP K i g)) = dP K i (dP K i (dPk K i k g)); rw [dPk_comm i k g]

theorem gp_comm (A B : List (Term R)) : Gp K (mulP K A B) = Gp K (mulP K B A) := by
  rw [Gp_mulP, Gp_mulP, Bf_comm]

/-- **Gaussian adjoint:** G((x_i f − ∂_i f) g) = G(f ∂_i g). -/
theorem adj (n i : Nat) (hi : i < n) (f g : List (Term R)) (hf : LenP n f) (hg : LenP n g) :
    Gp K (mulP K (cre K i f) g) = Gp K (mulP K f (dP K i g)) := by
  have hgf : LenP n (mulP K g f) := lenP_mulP K n f hf g hg
  have X : Gp K (mulP K (xi i f) g) = K.add (Gp K (mulP K f (dP K i g))) (Gp K (mulP K (dP K i f) g)) := by
    rw [gp_comm, ← xi_mulP K n i hi f hf g hg, Gp_ibp K i _ (wide_of_len n i hi _ hgf),
      Gp_eq_Bf K n _ (lenP_dP K n i _ hgf), leib_eqv K n i g f (one K n) (lenP_one K n), Bf_app_l,
      ← Gp_eq_Bf K n _ (lenP_mulP K n f hf _ (lenP_dP K n i g hg)),
      ← Gp_eq_Bf K n _ (lenP_mulP K n _ (lenP_dP K n i f hf) g hg), gp_comm K (dP K i g) f, gp_comm K g (dP K i f)]
  show Gp K (mulP K (xi i f ++ scaleT K (K.neg K.one) (dP K i f)) g) = _
  rw [mulP_app_l, Gp_app, scale_mulP, Gp_scale, X]
  generalize Gp K (mulP K f (dP K i g)) = z
  generalize Gp K (mulP K (dP K i f) g) = y
  lib_ring

/-- **Rodrigues formula.** -/
theorem rodrigues (n i : Nat) (hi : i < n) : ∀ k (f g : List (Term R)), LenP n f → LenP n g →
    Gp K (mulP K (creK K i k f) g) = Gp K (mulP K f (dPk K i k g))
  | 0, _, _, _, _ => rfl
  | k + 1, f, g, hf, hg => by
    show Gp K (mulP K (cre K i (creK K i k f)) g) = Gp K (mulP K f (dP K i (dPk K i k g)))
    rw [adj K n i hi _ g (lenP_creK K n i k f hf) hg, rodrigues n i hi k f (dP K i g) hf (lenP_dP K n i g hg), dPk_comm]

/-- G(He_k(x_i) · g) = G(∂_i^k g). -/
theorem herm_dk (n i : Nat) (hi : i < n) (k : Nat) (g : List (Term R)) (hg : LenP n g) :
    Gp K (mulP K (creK K i k (one K n)) g) = Gp K (dPk K i k g) := by
  rw [rodrigues K n i hi k _ g (lenP_one K n) hg, Gp_mulP_one K n _ (lenP_dPk K n i k g hg)]

/-! ### commutation [∂_i, x_i] = 1 and the Hermite ladder -/

theorem comm_row (i : Nat) (c : R) (α : List Nat) (hα : i < α.length) (r : List (Term R)) :
    row K (K.mul c (cN K (nthE i (incAt i α))), decAt i (incAt i α)) r
      = K.add (row K (K.mul c (cN K (nthE i α)), incAt i (decAt i α)) r) (row K (c, α) r) := by
  rw [GaussSphere.nth_inc_self i α hα, GaussSphere.dec_inc, cN_add, SU2CharExp.cN_one]
  cases Nat.lt_or_ge (nthE i α) 1 with
  | inl h0 =>
    have z : nthE i α = 0 := Nat.le_antisymm (Nat.le_of_lt_succ h0) (Nat.zero_le _)
    rw [z, show cN K 0 = K.zero from rfl, row_coef K (K.mul c K.zero) K.zero _ (by lib_ring), row_zero_coef, K.zero_add]
    rw [K.zero_add]; exact row_coef K (K.mul c K.one) c α (by lib_ring) r
  | inr h1 =>
    rw [incAt_decAt i α h1]
    exact row_single_eq K (K.mul c (cN K (nthE i α))) c (K.mul c (K.add (cN K (nthE i α)) K.one)) α (by lib_ring) r

theorem comm_xi (n i : Nat) (hi : i < n) : ∀ f : List (Term R), LenP n f → ∀ r : List (Term R),
    Bf K (dP K i (xi i f)) r = K.add (Bf K (xi i (dP K i f)) r) (Bf K f r)
  | [], _, _ => (K.zero_add _).symm
  | t :: f, h, r => by
    show K.add (row K (K.mul t.1 (cN K (nthE i (incAt i t.2))), decAt i (incAt i t.2)) r) (Bf K (dP K i (xi i f)) r)
      = K.add (K.add (row K (K.mul t.1 (cN K (nthE i t.2)), incAt i (decAt i t.2)) r) (Bf K (xi i (dP K i f)) r))
          (K.add (row K t r) (Bf K f r))
    rw [comm_row K i t.1 t.2 (by rw [h.1]; exact hi) r, comm_xi n i hi f h.2 r]
    generalize row K (K.mul t.1 (cN K (nthE i t.2)), incAt i (decAt i t.2)) r = a
    generalize Bf K (xi i (dP K i f)) r = b
    generalize Bf K f r = d
    generalize row K t r = e
    lib_ring

theorem dP_scale (i : Nat) (c : R) : ∀ p : List (Term R), dP K i (scaleT K c p) = scaleT K c (dP K i p)
  | [] => rfl
  | t :: p => by
    show (K.mul (K.mul c t.1) (cN K (nthE i t.2)), decAt i t.2) :: dP K i (scaleT K c p)
      = (K.mul c (K.mul t.1 (cN K (nthE i t.2))), decAt i t.2) :: scaleT K c (dP K i p)
    rw [K.mul_assoc, dP_scale i c p]

theorem xi_scale (i : Nat) (c : R) : ∀ p : List (Term R), xi i (scaleT K c p) = scaleT K c (xi i p)
  | [] => rfl
  | t :: p => by
    show (K.mul c t.1, incAt i t.2) :: xi i (scaleT K c p) = (K.mul c t.1, incAt i t.2) :: scaleT K c (xi i p)
    rw [xi_scale i c p]

/-- **[∂_i, a*_i] = 1** up to test-equivalence. -/
theorem comm_cre (n i : Nat) (hi : i < n) (f : List (Term R)) (hf : LenP n f) :
    Eqv K n (dP K i (cre K i f)) (cre K i (dP K i f) ++ f) := fun r _ => by
  show Bf K (dP K i (xi i f ++ scaleT K (K.neg K.one) (dP K i f))) r
    = Bf K ((xi i (dP K i f) ++ scaleT K (K.neg K.one) (dP K i (dP K i f))) ++ f) r
  rw [dP_app, Bf_app_l, Bf_app_l, Bf_app_l, dP_scale, Bf_scale, comm_xi K n i hi f hf r]
  generalize Bf K (xi i (dP K i f)) r = a
  generalize Bf K f r = b
  generalize Bf K (dP K i (dP K i f)) r = d
  lib_ring

/-- multiplying by x_i is symmetric under G -/
theorem Gp_xi_unit (n i : Nat) (hi : i < n) : ∀ X : List (Term R), LenP n X →
    Gp K (xi i X) = Bf K X [(K.one, unitE n i)]
  | [], _ => rfl
  | t :: X, h => by
    show K.add (K.mul t.1 (cN K (GM (incAt i t.2)))) (Gp K (xi i X))
      = K.add (K.add (K.mul (K.mul t.1 K.one) (cN K (GM (addE t.2 (unitE n i))))) K.zero) (Bf K X [(K.one, unitE n i)])
    rw [addE_comm, addE_unit n i hi t.2 h.1, Gp_xi_unit n i hi X h.2, DetChain.add_zero', K.mul_comm t.1 K.one, K.one_mul]

theorem eqv_xi (n i : Nat) (hi : i < n) (p q : List (Term R)) (hp : LenP n p) (hq : LenP n q) (h : Eqv K n p q) :
    Eqv K n (xi i p) (xi i q) := fun r hr => by
  have e : LenP n [(K.one, unitE n i)] := ⟨(len_incAt i _).trans (len_zeros n), trivial⟩
  have key : ∀ s : List (Term R), LenP n s → Bf K (xi i s) r = Bf K s (mulP K r [(K.one, unitE n i)]) := fun s hs => by
    rw [← Gp_mulP, gp_comm, ← xi_mulP K n i hi s hs r hr, Gp_xi_unit K n i hi _ (lenP_mulP K n s hs r hr),
      Bf_mulP_swap, Bf_assoc]
  rw [key p hp, key q hq, h _ (lenP_mulP K n _ e r hr)]

theorem eqv_cre (n i : Nat) (hi : i < n) (p q : List (Term R)) (hp : LenP n p) (hq : LenP n q) (h : Eqv K n p q) :
    Eqv K n (cre K i p) (cre K i q) :=
  eqv_app K n _ _ _ _ (eqv_xi K n i hi p q hp hq h) (eqv_scale K n _ _ _ (eqv_dP K n i hi p q hp hq h))

theorem cre_scale (n i : Nat) (c : R) (p : List (Term R)) : Eqv K n (cre K i (scaleT K c p)) (scaleT K c (cre K i p)) :=
  fun r _ => by
    show Bf K (xi i (scaleT K c p) ++ scaleT K (K.neg K.one) (dP K i (scaleT K c p))) r
      = Bf K (scaleT K c (xi i p ++ scaleT K (K.neg K.one) (dP K i p))) r
    rw [xi_scale, dP_scale, scale_app, Bf_app_l, Bf_app_l, Bf_scale, Bf_scale, Bf_scale, Bf_scale, Bf_scale]
    generalize Bf K (xi i p) r = a
    generalize Bf K (dP K i p) r = b
    lib_ring

def He (n i m : Nat) : List (Term R) := creK K i m (one K n)

theorem lenP_He (n i m : Nat) : LenP n (He K n i m) := lenP_creK K n i m _ (lenP_one K n)

/-- **∂_i He_{m+1} ≡ (m+1) He_m.** -/
theorem dP_He (n i : Nat) (hi : i < n) : ∀ m, Eqv K n (dP K i (He K n i (m + 1))) (scaleT K (cN K (m + 1)) (He K n i m))
  | 0 => by
    show Eqv K n (dP K i (cre K i (one K n))) _
    refine eqv_trans K n _ _ _ (comm_cre K n i hi _ (lenP_one K n)) ?_
    have h1 : Eqv K n (cre K i (dP K i (one K n))) (cre K i []) :=
      eqv_cre K n i hi _ _ (lenP_dP K n i _ (lenP_one K n)) trivial (dP_one K n i)
    refine eqv_trans K n _ _ _ (eqv_app K n _ _ _ _ h1 (eqv_refl K n (one K n))) ?_
    show Eqv K n (one K n) (scaleT K (cN K 1) (one K n))
    rw [SU2CharExp.cN_one]; exact eqv_symm K n _ _ (eqv_scale_one K n _)
  | m + 1 => by
    have ih := dP_He n i hi m
    have hm := lenP_He K n i m
    have hm1 := lenP_He K n i (m + 1)
    show Eqv K n (dP K i (cre K i (He K n i (m + 1)))) _
    refine eqv_trans K n _ _ _ (comm_cre K n i hi _ hm1) ?_
    have h1 := eqv_cre K n i hi _ _ (lenP_dP K n i _ hm1) (lenP_scale K n _ _ hm) ih
    have h2 := eqv_trans K n _ _ _ h1 (cre_scale K n i (cN K (m + 1)) (He K n i m))
    refine eqv_trans K n _ _ _ (eqv_app K n _ _ _ _ h2 (eqv_refl K n (He K n i (m + 1)))) ?_
    show Eqv K n (scaleT K (cN K (m + 1)) (He K n i (m + 1)) ++ He K n i (m + 1)) (scaleT K (cN K (m + 1 + 1)) (He K n i (m + 1)))
    have e : cN K (m + 1 + 1) = K.add (cN K (m + 1)) K.one := by
      show K.add K.one (cN K (m + 1)) = _; rw [K.add_comm]
    rw [e]; exact eqv_add_scale K n _ _

/-! ### orthogonality of one-variable Hermite polynomials -/

theorem eqv_dPk (n i : Nat) (hi : i < n) : ∀ k (p q : List (Term R)), LenP n p → LenP n q → Eqv K n p q →
    Eqv K n (dPk K i k p) (dPk K i k q)
  | 0, _, _, _, _, h => h
  | k + 1, p, q, hp, hq, h =>
    eqv_dP K n i hi _ _ (lenP_dPk K n i k p hp) (lenP_dPk K n i k q hq) (eqv_dPk n i hi k p q hp hq h)

theorem dPk_scale (i : Nat) (c : R) : ∀ k (p : List (Term R)), dPk K i k (scaleT K c p) = scaleT K c (dPk K i k p)
  | 0, _ => rfl
  | k + 1, p => by show dP K i (dPk K i k (scaleT K c p)) = _; rw [dPk_scale i c k p, dP_scale]; rfl

theorem dPk_add (i : Nat) (g : List (Term R)) (a : Nat) : ∀ b, dPk K i (a + b) g = dPk K i b (dPk K i a g)
  | 0 => rfl
  | b + 1 => by show dP K i (dPk K i (a + b) g) = dP K i (dPk K i b (dPk K i a g)); rw [dPk_add i g a b]

theorem dPk_nil (i : Nat) : ∀ k, dPk K i k ([] : List (Term R)) = []
  | 0 => rfl
  | k + 1 => by show dP K i (dPk K i k []) = []; rw [dPk_nil i k]; rfl

/-- falling factorial (m+k)!/m! -/
def ff : Nat → Nat → Nat
  | _, 0 => 1
  | m, k + 1 => ff (m + 1) k * (m + 1)

theorem ff_fact : ∀ k m, ff m k * SU2CharExp.fact m = SU2CharExp.fact (m + k)
  | 0, m => by show 1 * SU2CharExp.fact m = SU2CharExp.fact m; exact Nat.one_mul _
  | k + 1, m => by
    show ff (m + 1) k * (m + 1) * SU2CharExp.fact m = _
    have h := ff_fact k (m + 1)
    have e : m + 1 + k = m + (k + 1) := by lib_nat
    rw [e] at h; rw [← h]
    show _ = ff (m + 1) k * (SU2CharExp.fact m * (m + 1))
    generalize ff (m + 1) k = a; generalize SU2CharExp.fact m = b; lib_nat

/-- **∂_i^k He_{m+k} ≡ (m+k)!/m! · He_m.** -/
theorem dPk_He (n i : Nat) (hi : i < n) : ∀ k m, Eqv K n (dPk K i k (He K n i (m + k))) (scaleT K (cN K (ff m k)) (He K n i m))
  | 0, m => by show Eqv K n (He K n i m) (scaleT K (cN K 1) _); rw [SU2CharExp.cN_one]; exact eqv_symm K n _ _ (eqv_scale_one K n _)
  | k + 1, m => by
    have e : m + (k + 1) = (m + 1) + k := by lib_nat
    rw [e]
    have ih := dPk_He n i hi k (m + 1)
    show Eqv K n (dP K i (dPk K i k (He K n i (m + 1 + k)))) _
    refine eqv_trans K n _ _ _ (eqv_dP K n i hi _ _ (lenP_dPk K n i k _ (lenP_He K n i _))
      (lenP_scale K n _ _ (lenP_He K n i _)) ih) ?_
    rw [dP_scale]
    refine eqv_trans K n _ _ _ (eqv_scale K n _ _ _ (dP_He K n i hi m)) ?_
    rw [scale_scale, ← SU2CharExp.cN_mul]
    exact eqv_refl K n _

theorem dPk_He_low (n i : Nat) (hi : i < n) (m j : Nat) : Eqv K n (dPk K i (m + 1 + j) (He K n i m)) [] := by
  rw [dPk_add]
  have h0 : Eqv K n (dPk K i (m + 1) (He K n i m)) [] := by
    show Eqv K n (dP K i (dPk K i m (He K n i m))) []
    have a := dPk_He K n i hi m 0
    rw [Nat.zero_add] at a
    refine eqv_trans K n _ _ _ (eqv_dP K n i hi _ _ (lenP_dPk K n i m _ (lenP_He K n i m))
      (lenP_scale K n _ _ (lenP_He K n i 0)) a) ?_
    rw [dP_scale]
    have := eqv_scale K n (cN K (ff 0 m)) _ _ (dP_one K n i)
    exact this
  have := eqv_dPk K n i hi j _ [] (lenP_dPk K n i (m + 1) _ (lenP_He K n i m)) trivial h0
  rw [dPk_nil] at this; exact this

theorem Gp_eqv (n : Nat) (p q : List (Term R)) (hp : LenP n p) (hq : LenP n q) (h : Eqv K n p q) : Gp K p = Gp K q := by
  rw [Gp_eq_Bf K n p hp, Gp_eq_Bf K n q hq, h _ (lenP_one K n)]

/-- **Hermite orthogonality:** G(He_m(x_i)²) = m!. -/
theorem herm_sq (n i : Nat) (hi : i < n) (m : Nat) :
    Gp K (mulP K (He K n i m) (He K n i m)) = cN K (SU2CharExp.fact m) := by
  show Gp K (mulP K (creK K i m (one K n)) (He K n i m)) = _
  rw [herm_dk K n i hi m _ (lenP_He K n i m)]
  have a := dPk_He K n i hi m 0
  rw [Nat.zero_add] at a
  rw [Gp_eqv K n _ _ (lenP_dPk K n i m _ (lenP_He K n i m)) (lenP_scale K n _ _ (lenP_He K n i 0)) a, Gp_scale]
  show K.mul _ (K.add (K.mul K.one (cN K (GM (zerosL n)))) K.zero) = _
  rw [GM_zeros, SU2CharExp.cN_one, K.one_mul, DetChain.add_zero', K.mul_comm, K.one_mul]
  have f := ff_fact m 0
  rw [Nat.zero_add] at f
  rw [← f]; exact congrArg (cN K) (Nat.mul_one _).symm

theorem split_lt (a : Nat) : ∀ b, a < b → ∃ j, b = a + 1 + j
  | 0, h => absurd h (Nat.not_lt_zero _)
  | b + 1, h => by
    cases Nat.lt_or_ge a b with
    | inl hl => obtain ⟨j, hj⟩ := split_lt a b hl; exact ⟨j + 1, by rw [hj]; rfl⟩
    | inr hg => exact ⟨0, congrArg Nat.succ (Nat.le_antisymm hg (Nat.le_of_lt_succ h))⟩

/-- **Hermite orthogonality:** G(He_k(x_i) He_m(x_i)) = 0 for k ≠ m. -/
theorem herm_orth (n i : Nat) (hi : i < n) (k m : Nat) (h : k ≠ m) :
    Gp K (mulP K (He K n i k) (He K n i m)) = K.zero := by
  have low : ∀ a b, a < b → Gp K (mulP K (He K n i b) (He K n i a)) = K.zero := by
    intro a b hab
    obtain ⟨j, hj⟩ := split_lt a b hab
    show Gp K (mulP K (creK K i b (one K n)) (He K n i a)) = _
    rw [herm_dk K n i hi b _ (lenP_He K n i a), hj,
      Gp_eqv K n _ ([] : List (Term R)) (lenP_dPk K n i _ _ (lenP_He K n i a)) trivial (dPk_He_low K n i hi a j)]
    rfl
  cases Nat.lt_or_ge k m with
  | inl hl => rw [gp_comm]; exact low k m hl
  | inr hg =>
    cases Nat.lt_or_ge m k with
    | inl hl => exact low m k hl
    | inr hk => exact absurd (Nat.le_antisymm hk hg) h

/-! ### multi-index Hermite polynomials and the Rodrigues formula -/

/-- He_α(x_k, x_{k+1}, …) = Π_i He_{α_i}(x_{k+i}) -/
def Hm (n : Nat) : Nat → List Nat → List (Term R)
  | _, [] => one K n
  | k, a :: α => creK K k a (Hm n (k + 1) α)

/-- ∂^α along x_k, x_{k+1}, … -/
def Dm : Nat → List Nat → List (Term R) → List (Term R)
  | _, [], g => g
  | k, a :: α, g => Dm (k + 1) α (dPk K k a g)

theorem lenP_Hm (n : Nat) : ∀ k α, LenP n (Hm K n k α)
  | _, [] => lenP_one K n
  | k, a :: α => lenP_creK K n k a _ (lenP_Hm n (k + 1) α)

theorem lenP_Dm (n : Nat) : ∀ k α (g : List (Term R)), LenP n g → LenP n (Dm K k α g)
  | _, [], _, h => h
  | k, a :: α, g, h => lenP_Dm n (k + 1) α _ (lenP_dPk K n k a g h)

/-- **Multi-index Rodrigues formula:** G(He_α · q) = G(∂^α q). -/
theorem rodrigues_m (n : Nat) : ∀ (k : Nat) (α : List Nat) (q : List (Term R)), k + α.length ≤ n → LenP n q →
    Gp K (mulP K (Hm K n k α) q) = Gp K (Dm K k α q)
  | _, [], q, _, hq => Gp_mulP_one K n q hq
  | k, a :: α, q, hk, hq => by
    have hkn : k < n := Nat.lt_of_lt_of_le (Nat.lt_succ_of_le (Nat.le_add_right k α.length)) hk
    have hk' : k + 1 + α.length ≤ n := by
      have : k + 1 + α.length = k + (α.length + 1) := by lib_nat
      rw [this]; exact hk
    show Gp K (mulP K (creK K k a (Hm K n (k + 1) α)) q) = Gp K (Dm K (k + 1) α (dPk K k a q))
    rw [rodrigues K n k hkn a _ q (lenP_Hm K n (k + 1) α) hq,
      rodrigues_m n (k + 1) α _ hk' (lenP_dPk K n k a q hq)]

/-! ### different coordinates commute -/

theorem nth_inc_ne : ∀ (i j : Nat) (α : List Nat), i ≠ j → nthE j (incAt i α) = nthE j α
  | 0, 0, _, h => absurd rfl h
  | 0, _ + 1, [], _ => rfl
  | _ + 1, 0, [], _ => rfl
  | _ + 1, _ + 1, [], _ => rfl
  | 0, _ + 1, _ :: _, _ => rfl
  | _ + 1, 0, _ :: _, _ => rfl
  | i + 1, j + 1, _ :: α, h => nth_inc_ne i j α (fun e => h (congrArg Nat.succ e))

theorem nth_dec_ne : ∀ (i j : Nat) (α : List Nat), i ≠ j → nthE j (decAt i α) = nthE j α
  | 0, 0, _, h => absurd rfl h
  | 0, _ + 1, [], _ => rfl
  | _ + 1, 0, [], _ => rfl
  | _ + 1, _ + 1, [], _ => rfl
  | 0, _ + 1, _ :: _, _ => rfl
  | _ + 1, 0, _ :: _, _ => rfl
  | i + 1, j + 1, _ :: α, h => nth_dec_ne i j α (fun e => h (congrArg Nat.succ e))

theorem dec_inc_comm : ∀ (i j : Nat) (α : List Nat), i ≠ j → decAt j (incAt i α) = incAt i (decAt j α)
  | 0, 0, _, h => absurd rfl h
  | 0, _ + 1, [], _ => rfl
  | _ + 1, 0, [], _ => rfl
  | _ + 1, _ + 1, [], _ => rfl
  | 0, _ + 1, _ :: _, _ => rfl
  | _ + 1, 0, _ :: _, _ => rfl
  | i + 1, j + 1, a :: α, h => by
    show a :: decAt j (incAt i α) = a :: incAt i (decAt j α)
    rw [dec_inc_comm i j α (fun e => h (congrArg Nat.succ e))]

theorem dec_dec_comm : ∀ (i j : Nat) (α : List Nat), i ≠ j → decAt j (decAt i α) = decAt i (decAt j α)
  | 0, 0, _, h => absurd rfl h
  | 0, _ + 1, [], _ => rfl
  | _ + 1, 0, [], _ => rfl
  | _ + 1, _ + 1, [], _ => rfl
  | 0, _ + 1, _ :: _, _ => rfl
  | _ + 1, 0, _ :: _, _ => rfl
  | i + 1, j + 1, a :: α, h => by
    show a :: decAt j (decAt i α) = a :: decAt i (decAt j α)
    rw [dec_dec_comm i j α (fun e => h (congrArg Nat.succ e))]

theorem dP_xi_cross (i j : Nat) (h : i ≠ j) : ∀ f : List (Term R), dP K j (xi i f) = xi i (dP K j f)
  | [] => rfl
  | t :: f => by
    show (K.mul t.1 (cN K (nthE j (incAt i t.2))), decAt j (incAt i t.2)) :: dP K j (xi i f)
      = (K.mul t.1 (cN K (nthE j t.2)), incAt i (decAt j t.2)) :: xi i (dP K j f)
    rw [nth_inc_ne i j t.2 h, dec_inc_comm i j t.2 h, dP_xi_cross i j h f]

theorem dP_dP_cross (i j : Nat) (h : i ≠ j) : ∀ f : List (Term R), dP K j (dP K i f) = dP K i (dP K j f)
  | [] => rfl
  | t :: f => by
    show (K.mul (K.mul t.1 (cN K (nthE i t.2))) (cN K (nthE j (decAt i t.2))), decAt j (decAt i t.2)) :: dP K j (dP K i f)
      = (K.mul (K.mul t.1 (cN K (nthE j t.2))) (cN K (nthE i (decAt j t.2))), decAt i (decAt j t.2)) :: dP K i (dP K j f)
    rw [nth_dec_ne i j t.2 h, nth_dec_ne j i t.2 (fun e => h e.symm), dec_dec_comm i j t.2 h, dP_dP_cross i j h f,
      K.mul_assoc, K.mul_assoc, K.mul_comm (cN K (nthE i t.2))]

theorem dP_cre_cross (i j : Nat) (h : i ≠ j) (f : List (Term R)) : dP K j (cre K i f) = cre K i (dP K j f) := by
  show dP K j (xi i f ++ scaleT K (K.neg K.one) (dP K i f)) = xi i (dP K j f) ++ scaleT K (K.neg K.one) (dP K i (dP K j f))
  rw [dP_app, dP_xi_cross K i j h, dP_scale, dP_dP_cross K i j h]

theorem dP_creK_cross (i j : Nat) (h : i ≠ j) : ∀ c (f : List (Term R)), dP K j (creK K i c f) = creK K i c (dP K j f)
  | 0, _ => rfl
  | c + 1, f => by show dP K j (cre K i (creK K i c f)) = cre K i (creK K i c (dP K j f)); rw [dP_cre_cross K i j h, dP_creK_cross i j h c f]

theorem dPk_creK_cross (i j : Nat) (h : i ≠ j) (c : Nat) : ∀ a (f : List (Term R)), dPk K j a (creK K i c f) = creK K i c (dPk K j a f)
  | 0, _ => rfl
  | a + 1, f => by show dP K j (dPk K j a (creK K i c f)) = _; rw [dPk_creK_cross i j h c a f, dP_creK_cross K i j h]; rfl

theorem Dm_creK (k c : Nat) (X : List (Term R)) : ∀ (l : Nat) (α : List Nat), k < l →
    Dm K l α (creK K k c X) = creK K k c (Dm K l α X)
  | _, [], _ => rfl
  | l, a :: α, h => by
    show Dm K (l + 1) α (dPk K l a (creK K k c X)) = creK K k c (Dm K (l + 1) α (dPk K l a X))
    rw [dPk_creK_cross K k l (Nat.ne_of_lt h) c a X, Dm_creK k c _ (l + 1) α (Nat.lt_succ_of_lt h)]

theorem cre_nil (i : Nat) : cre K i ([] : List (Term R)) = [] := rfl

theorem creK_nil (i : Nat) : ∀ c, creK K i c ([] : List (Term R)) = []
  | 0 => rfl
  | c + 1 => by show cre K i (creK K i c []) = []; rw [creK_nil i c]; rfl

theorem eqv_creK (n i : Nat) (hi : i < n) : ∀ c (p q : List (Term R)), LenP n p → LenP n q → Eqv K n p q →
    Eqv K n (creK K i c p) (creK K i c q)
  | 0, _, _, _, _, h => h
  | c + 1, p, q, hp, hq, h =>
    eqv_cre K n i hi _ _ (lenP_creK K n i c p hp) (lenP_creK K n i c q hq) (eqv_creK n i hi c p q hp hq h)

/-- ∂_k He_β(x_l, …) ≡ 0 for k < l -/
theorem dP_Hm_low (n k : Nat) : ∀ (l : Nat) (β : List Nat), k < l → l + β.length ≤ n → Eqv K n (dP K k (Hm K n l β)) []
  | _, [], _, _ => dP_one K n k
  | l, b :: β, h, hl => by
    have hln : l < n := Nat.lt_of_lt_of_le (Nat.lt_succ_of_le (Nat.le_add_right l β.length)) hl
    have hl' : l + 1 + β.length ≤ n := by
      have : l + 1 + β.length = l + (β.length + 1) := by lib_nat
      rw [this]; exact hl
    show Eqv K n (dP K k (creK K l b (Hm K n (l + 1) β))) []
    rw [dP_creK_cross K l k (fun e => Nat.ne_of_lt h e.symm)]
    have := eqv_creK K n l hln b _ [] (lenP_dP K n k _ (lenP_Hm K n (l + 1) β)) trivial
      (dP_Hm_low n k (l + 1) β (Nat.lt_succ_of_lt h) hl')
    rw [creK_nil] at this; exact this

/-! ### the ladder on a factor independent of x_k -/

theorem dP_creK_F (n k : Nat) (hk : k < n) (F : List (Term R)) (hF : LenP n F) (h0 : Eqv K n (dP K k F) []) :
    ∀ m, Eqv K n (dP K k (creK K k (m + 1) F)) (scaleT K (cN K (m + 1)) (creK K k m F))
  | 0 => by
    show Eqv K n (dP K k (cre K k F)) _
    refine eqv_trans K n _ _ _ (comm_cre K n k hk _ hF) ?_
    have h1 : Eqv K n (cre K k (dP K k F)) (cre K k []) := eqv_cre K n k hk _ _ (lenP_dP K n k _ hF) trivial h0
    refine eqv_trans K n _ _ _ (eqv_app K n _ _ _ _ h1 (eqv_refl K n F)) ?_
    show Eqv K n F (scaleT K (cN K 1) F)
    rw [SU2CharExp.cN_one]; exact eqv_symm K n _ _ (eqv_scale_one K n _)
  | m + 1 => by
    have ih := dP_creK_F n k hk F hF h0 m
    have hm := lenP_creK K n k m F hF
    have hm1 := lenP_creK K n k (m + 1) F hF
    show Eqv K n (dP K k (cre K k (creK K k (m + 1) F))) _
    refine eqv_trans K n _ _ _ (comm_cre K n k hk _ hm1) ?_
    have h1 := eqv_cre K n k hk _ _ (lenP_dP K n k _ hm1) (lenP_scale K n _ _ hm) ih
    have h2 := eqv_trans K n _ _ _ h1 (cre_scale K n k (cN K (m + 1)) (creK K k m F))
    refine eqv_trans K n _ _ _ (eqv_app K n _ _ _ _ h2 (eqv_refl K n (creK K k (m + 1) F))) ?_
    show Eqv K n (scaleT K (cN K (m + 1)) (creK K k (m + 1) F) ++ creK K k (m + 1) F) (scaleT K (cN K (m + 1 + 1)) (creK K k (m + 1) F))
    have e : cN K (m + 1 + 1) = K.add (cN K (m + 1)) K.one := by
      show K.add K.one (cN K (m + 1)) = _; rw [K.add_comm]
    rw [e]; exact eqv_add_scale K n _ _

theorem dPk_creK_F (n k : Nat) (hk : k < n) (F : List (Term R)) (hF : LenP n F) (h0 : Eqv K n (dP K k F) []) :
    ∀ a m, Eqv K n (dPk K k a (creK K k (m + a) F)) (scaleT K (cN K (ff m a)) (creK K k m F))
  | 0, m => by show Eqv K n (creK K k m F) (scaleT K (cN K 1) _); rw [SU2CharExp.cN_one]; exact eqv_symm K n _ _ (eqv_scale_one K n _)
  | a + 1, m => by
    have e : m + (a + 1) = (m + 1) + a := by lib_nat
    rw [e]
    have ih := dPk_creK_F n k hk F hF h0 a (m + 1)
    show Eqv K n (dP K k (dPk K k a (creK K k (m + 1 + a) F))) _
    refine eqv_trans K n _ _ _ (eqv_dP K n k hk _ _ (lenP_dPk K n k a _ (lenP_creK K n k _ F hF))
      (lenP_scale K n _ _ (lenP_creK K n k _ F hF)) ih) ?_
    rw [dP_scale]
    refine eqv_trans K n _ _ _ (eqv_scale K n _ _ _ (dP_creK_F K n k hk F hF h0 m)) ?_
    rw [scale_scale, ← SU2CharExp.cN_mul]
    exact eqv_refl K n _

theorem dPk_creK_low (n k : Nat) (hk : k < n) (F : List (Term R)) (hF : LenP n F) (h0 : Eqv K n (dP K k F) []) (m j : Nat) :
    Eqv K n (dPk K k (m + 1 + j) (creK K k m F)) [] := by
  rw [dPk_add]
  have h1 : Eqv K n (dPk K k (m + 1) (creK K k m F)) [] := by
    show Eqv K n (dP K k (dPk K k m (creK K k m F))) []
    have a := dPk_creK_F K n k hk F hF h0 m 0
    rw [Nat.zero_add] at a
    refine eqv_trans K n _ _ _ (eqv_dP K n k hk _ _ (lenP_dPk K n k m _ (lenP_creK K n k m F hF))
      (lenP_scale K n _ _ (lenP_creK K n k 0 F hF)) a) ?_
    rw [dP_scale]
    exact eqv_scale K n (cN K (ff 0 m)) _ _ h0
  have := eqv_dPk K n k hk j _ [] (lenP_dPk K n k (m + 1) _ (lenP_creK K n k m F hF)) trivial h1
  rw [dPk_nil] at this; exact this

/-! ### multi-index orthogonality -/

def factL : List Nat → Nat
  | [] => 1
  | a :: α => SU2CharExp.fact a * factL α

theorem Dm_scale (c : R) : ∀ (l : Nat) (α : List Nat) (Y : List (Term R)), Dm K l α (scaleT K c Y) = scaleT K c (Dm K l α Y)
  | _, [], _ => rfl
  | l, a :: α, Y => by show Dm K (l + 1) α (dPk K l a (scaleT K c Y)) = _; rw [dPk_scale, Dm_scale c (l + 1) α]; rfl

theorem Dm_nil : ∀ (l : Nat) (α : List Nat), Dm K l α ([] : List (Term R)) = []
  | _, [] => rfl
  | l, a :: α => by show Dm K (l + 1) α (dPk K l a []) = []; rw [dPk_nil, Dm_nil (l + 1) α]

theorem eqv_Dm (n : Nat) : ∀ (l : Nat) (α : List Nat) (p q : List (Term R)), l + α.length ≤ n → LenP n p → LenP n q →
    Eqv K n p q → Eqv K n (Dm K l α p) (Dm K l α q)
  | _, [], _, _, _, _, _, h => h
  | l, a :: α, p, q, hl, hp, hq, h => by
    have hln : l < n := Nat.lt_of_lt_of_le (Nat.lt_succ_of_le (Nat.le_add_right l α.length)) hl
    have hl' : l + 1 + α.length ≤ n := by
      have : l + 1 + α.length = l + (α.length + 1) := by lib_nat
      rw [this]; exact hl
    exact eqv_Dm n (l + 1) α _ _ hl' (lenP_dPk K n l a p hp) (lenP_dPk K n l a q hq) (eqv_dPk K n l hln a p q hp hq h)

theorem Gp_creK_pos (n k : Nat) (hk : k < n) (c : Nat) (X : List (Term R)) (hX : LenP n X) :
    Gp K (creK K k (c + 1) X) = K.zero := by
  have hY : Eqv K n (dPk K k (c + 1) (one K n)) [] := by
    have := dPk_creK_low K n k hk (one K n) (lenP_one K n) (dP_one K n k) 0 c
    rw [show 0 + 1 + c = c + 1 by lib_nat] at this; exact this
  rw [← Gp_mulP_one K n _ (lenP_creK K n k _ X hX), gp_comm, rodrigues K n k hk (c + 1) X _ hX (lenP_one K n), Gp_mulP,
    Bf_comm, hY X hX]
  rfl

theorem split_le (a : Nat) : ∀ b, a ≤ b → ∃ c, b = c + a
  | b, h => by
    cases Nat.lt_or_ge a b with
    | inl hl => obtain ⟨j, hj⟩ := split_lt a b hl; exact ⟨1 + j, by rw [hj]; lib_nat⟩
    | inr hg => exact ⟨0, by rw [Nat.zero_add]; exact Nat.le_antisymm hg h⟩

/-- one coordinate of the multi-index computation -/
theorem step_le (n k : Nat) (a c : Nat) (α β : List Nat) (hl : k + (β.length + 1) ≤ n) (hab : α.length = β.length) :
    Gp K (Dm K k (a :: α) (Hm K n k ((c + a) :: β)))
      = K.mul (cN K (ff c a)) (Gp K (creK K k c (Dm K (k + 1) α (Hm K n (k + 1) β)))) := by
  have hkn : k < n := Nat.lt_of_lt_of_le (Nat.lt_succ_of_le (Nat.le_add_right k β.length)) hl
  have hl' : k + 1 + α.length ≤ n := by
    rw [hab]; have : k + 1 + β.length = k + (β.length + 1) := by lib_nat
    rw [this]; exact hl
  have hl'' : k + 1 + β.length ≤ n := by rw [← hab]; exact hl'
  let H := Hm K n (k + 1) β
  have hH : LenP n H := lenP_Hm K n (k + 1) β
  have h0 := dP_Hm_low K n k (k + 1) β (Nat.lt_succ_self k) hl''
  show Gp K (Dm K (k + 1) α (dPk K k a (creK K k (c + a) H))) = _
  have e := dPk_creK_F K n k hkn H hH h0 a c
  have e2 := eqv_Dm K n (k + 1) α _ _ hl' (lenP_dPk K n k a _ (lenP_creK K n k _ H hH))
    (lenP_scale K n _ _ (lenP_creK K n k c H hH)) e
  rw [Gp_eqv K n _ _ (lenP_Dm K n _ α _ (lenP_dPk K n k a _ (lenP_creK K n k _ H hH)))
    (lenP_Dm K n _ α _ (lenP_scale K n _ _ (lenP_creK K n k c H hH))) e2, Dm_scale, Gp_scale,
    Dm_creK K k c H (k + 1) α (Nat.lt_succ_self k)]

theorem step_gt (n k : Nat) (b j : Nat) (α β : List Nat) (hl : k + (β.length + 1) ≤ n) (hab : α.length = β.length) :
    Gp K (Dm K k ((b + 1 + j) :: α) (Hm K n k (b :: β))) = K.zero := by
  have hkn : k < n := Nat.lt_of_lt_of_le (Nat.lt_succ_of_le (Nat.le_add_right k β.length)) hl
  have hl' : k + 1 + α.length ≤ n := by
    rw [hab]; have : k + 1 + β.length = k + (β.length + 1) := by lib_nat
    rw [this]; exact hl
  have hl'' : k + 1 + β.length ≤ n := by rw [← hab]; exact hl'
  let H := Hm K n (k + 1) β
  have hH : LenP n H := lenP_Hm K n (k + 1) β
  have h0 := dP_Hm_low K n k (k + 1) β (Nat.lt_succ_self k) hl''
  show Gp K (Dm K (k + 1) α (dPk K k (b + 1 + j) (creK K k b H))) = _
  have e := eqv_Dm K n (k + 1) α _ [] hl' (lenP_dPk K n k _ _ (lenP_creK K n k b H hH)) trivial
    (dPk_creK_low K n k hkn H hH h0 b j)
  rw [Dm_nil] at e
  rw [Gp_eqv K n _ [] (lenP_Dm K n _ α _ (lenP_dPk K n k _ _ (lenP_creK K n k b H hH))) trivial e]; rfl

/-- **Multi-index orthogonality, diagonal:** G(∂^α He_α) = α!. -/
theorem diag_m (n : Nat) : ∀ (k : Nat) (α : List Nat), k + α.length ≤ n → Gp K (Dm K k α (Hm K n k α)) = cN K (factL α)
  | _, [], _ => by
    show K.add (K.mul K.one (cN K (GM (zerosL n)))) K.zero = cN K 1
    rw [GM_zeros, K.one_mul, DetChain.add_zero']
  | k, a :: α, hl => by
    have hl' : k + 1 + α.length ≤ n := by
      have : k + 1 + α.length = k + (α.length + 1) := by lib_nat
      rw [this]; exact hl
    have s := step_le K n k a 0 α α hl rfl
    rw [Nat.zero_add] at s
    rw [s]
    show K.mul _ (Gp K (Dm K (k + 1) α (Hm K n (k + 1) α))) = cN K (SU2CharExp.fact a * factL α)
    rw [diag_m n (k + 1) α hl', SU2CharExp.cN_mul]
    have f := ff_fact a 0
    rw [Nat.zero_add] at f
    rw [← f]; exact congrArg (fun z => K.mul (cN K z) _) (Nat.mul_one _).symm

/-- **Multi-index orthogonality, off-diagonal:** G(∂^α He_β) = 0 for α ≠ β of the same length. -/
theorem off_m (n : Nat) : ∀ (k : Nat) (α β : List Nat), α.length = β.length → k + β.length ≤ n → α ≠ β →
    Gp K (Dm K k α (Hm K n k β)) = K.zero
  | _, [], [], _, _, h => absurd rfl h
  | _, [], _ :: _, hl, _, _ => Nat.noConfusion hl
  | _, _ :: _, [], hl, _, _ => Nat.noConfusion hl
  | k, a :: α, b :: β, hl, hn, h => by
    have hab : α.length = β.length := Nat.succ.inj hl
    have hn' : k + 1 + β.length ≤ n := by
      have : k + 1 + β.length = k + (β.length + 1) := by lib_nat
      rw [this]; exact hn
    cases Nat.lt_or_ge b a with
    | inl hgt =>
      obtain ⟨j, hj⟩ := split_lt b a hgt
      rw [hj]; exact step_gt K n k b j α β hn hab
    | inr hle =>
      obtain ⟨c, hc⟩ := split_le a b hle
      rw [hc, step_le K n k a c α β hn hab]
      cases c with
      | succ c' =>
        rw [Gp_creK_pos K n k (Nat.lt_of_lt_of_le (Nat.lt_succ_of_le (Nat.le_add_right k β.length)) hn) c' _
          (lenP_Dm K n _ α _ (lenP_Hm K n (k + 1) β)), DetChain.mul_zero]
      | zero =>
        have hαβ : α ≠ β := fun e => h (by rw [hc, Nat.zero_add, e])
        show K.mul _ (Gp K (Dm K (k + 1) α (Hm K n (k + 1) β))) = K.zero
        rw [off_m n (k + 1) α β hab hn' hαβ, DetChain.mul_zero]

/-- **G(He_α He_β) = α! δ_αβ** on ℝⁿ (α, β of length n). -/
theorem herm_m (n : Nat) (α β : List Nat) (ha : α.length = n) (hb : β.length = n) :
    Gp K (mulP K (Hm K n 0 α) (Hm K n 0 β)) = (if α = β then cN K (factL α) else K.zero) := by
  rw [rodrigues_m K n 0 α _ (by rw [Nat.zero_add, ha]; exact Nat.le_refl n) (lenP_Hm K n 0 β)]
  by_cases h : α = β
  · rw [if_pos h, ← h]; exact diag_m K n 0 α (by rw [Nat.zero_add, ha]; exact Nat.le_refl n)
  · rw [if_neg h]; exact off_m K n 0 α β (ha.trans hb.symm) (by rw [Nat.zero_add, hb]; exact Nat.le_refl n) h

/-! ### x_i He_α ≡ He_{α+e_i} + α_i He_{α−e_i} -/

theorem inc_inc_comm : ∀ (i k : Nat) (α : List Nat), incAt i (incAt k α) = incAt k (incAt i α)
  | 0, 0, _ => rfl
  | 0, _ + 1, [] => rfl
  | _ + 1, 0, [] => rfl
  | _ + 1, _ + 1, [] => rfl
  | 0, _ + 1, _ :: _ => rfl
  | _ + 1, 0, _ :: _ => rfl
  | i + 1, k + 1, a :: α => by
    show a :: incAt i (incAt k α) = a :: incAt k (incAt i α); rw [inc_inc_comm i k α]

theorem xi_xi_comm (i k : Nat) : ∀ f : List (Term R), xi i (xi k f) = xi k (xi i f)
  | [] => rfl
  | t :: f => by
    show (t.1, incAt i (incAt k t.2)) :: xi i (xi k f) = (t.1, incAt k (incAt i t.2)) :: xi k (xi i f)
    rw [inc_inc_comm i k t.2, xi_xi_comm i k f]

theorem xi_cre_cross (i k : Nat) (h : k ≠ i) (f : List (Term R)) : xi i (cre K k f) = cre K k (xi i f) := by
  show xi i (xi k f ++ scaleT K (K.neg K.one) (dP K k f)) = xi k (xi i f) ++ scaleT K (K.neg K.one) (dP K k (xi i f))
  rw [xi_app, xi_xi_comm i k, xi_scale, dP_xi_cross K i k (fun e => h e.symm)]

theorem xi_creK_cross (i k : Nat) (h : k ≠ i) : ∀ a (f : List (Term R)), xi i (creK K k a f) = creK K k a (xi i f)
  | 0, _ => rfl
  | a + 1, f => by
    show xi i (cre K k (creK K k a f)) = cre K k (creK K k a (xi i f))
    rw [xi_cre_cross K i k h, xi_creK_cross i k h a f]

theorem eqv_cre_app (n k : Nat) (p q : List (Term R)) : Eqv K n (cre K k (p ++ q)) (cre K k p ++ cre K k q) := fun r _ => by
  show Bf K (xi k (p ++ q) ++ scaleT K (K.neg K.one) (dP K k (p ++ q))) r
    = Bf K ((xi k p ++ scaleT K (K.neg K.one) (dP K k p)) ++ (xi k q ++ scaleT K (K.neg K.one) (dP K k q))) r
  rw [xi_app, dP_app]
  simp only [Bf_app_l, scale_app]
  generalize Bf K (xi k p) r = a; generalize Bf K (xi k q) r = b
  generalize Bf K (scaleT K (K.neg K.one) (dP K k p)) r = c; generalize Bf K (scaleT K (K.neg K.one) (dP K k q)) r = d
  lib_ring

theorem eqv_creK_app (n k : Nat) (hk : k < n) : ∀ a (p q : List (Term R)), LenP n p → LenP n q →
    Eqv K n (creK K k a (p ++ q)) (creK K k a p ++ creK K k a q)
  | 0, _, _, _, _ => eqv_refl K n _
  | a + 1, p, q, hp, hq =>
    eqv_trans K n _ _ _ (eqv_cre K n k hk _ _ (lenP_creK K n k a _ (lenP_app n p q hp hq))
      (lenP_app n _ _ (lenP_creK K n k a p hp) (lenP_creK K n k a q hq)) (eqv_creK_app n k hk a p q hp hq))
      (eqv_cre_app K n k _ _)

theorem eqv_creK_scale (n k : Nat) (hk : k < n) (c : R) : ∀ a (p : List (Term R)), LenP n p →
    Eqv K n (creK K k a (scaleT K c p)) (scaleT K c (creK K k a p))
  | 0, _, _ => eqv_refl K n _
  | a + 1, p, hp =>
    eqv_trans K n _ _ _ (eqv_cre K n k hk _ _ (lenP_creK K n k a _ (lenP_scale K n c p hp))
      (lenP_scale K n c _ (lenP_creK K n k a p hp)) (eqv_creK_scale n k hk c a p hp)) (cre_scale K n k c _)

theorem xi_eq_cre (n i : Nat) (f : List (Term R)) : Eqv K n (xi i f) (cre K i f ++ dP K i f) := fun r _ => by
  show Bf K (xi i f) r = Bf K ((xi i f ++ scaleT K (K.neg K.one) (dP K i f)) ++ dP K i f) r
  rw [Bf_app_l, Bf_app_l, Bf_scale]
  generalize Bf K (xi i f) r = a; generalize Bf K (dP K i f) r = b
  lib_ring

/-- **x_{k+j} He_γ ≡ He_{γ+e_j} + γ_j He_{γ−e_j}.** -/
theorem xi_Hm (n : Nat) : ∀ (k : Nat) (γ : List Nat) (j : Nat), j < γ.length → k + γ.length ≤ n →
    Eqv K n (xi (k + j) (Hm K n k γ)) (Hm K n k (incAt j γ) ++ scaleT K (cN K (nthE j γ)) (Hm K n k (decAt j γ)))
  | _, [], _, h, _ => absurd h (Nat.not_lt_zero _)
  | k, a :: γ, 0, _, hl => by
    have hkn : k < n := Nat.lt_of_lt_of_le (Nat.lt_succ_of_le (Nat.le_add_right k γ.length)) hl
    have hl' : k + 1 + γ.length ≤ n := by
      have : k + 1 + γ.length = k + (γ.length + 1) := by lib_nat
      rw [this]; exact hl
    let H := Hm K n (k + 1) γ
    have hH : LenP n H := lenP_Hm K n (k + 1) γ
    have h0 := dP_Hm_low K n k (k + 1) γ (Nat.lt_succ_self k) hl'
    show Eqv K n (xi k (creK K k a H)) (creK K k (a + 1) H ++ scaleT K (cN K a) (creK K k (a - 1) H))
    refine eqv_trans K n _ _ _ (xi_eq_cre K n k _) (eqv_app K n _ _ _ _ (eqv_refl K n _) ?_)
    cases a with
    | zero =>
      refine eqv_trans K n _ _ _ h0 (eqv_symm K n _ _ ?_)
      exact eqv_scale_zero K n _
    | succ m => exact dP_creK_F K n k hkn H hH h0 m
  | k, a :: γ, j + 1, hj, hl => by
    have hkn : k < n := Nat.lt_of_lt_of_le (Nat.lt_succ_of_le (Nat.le_add_right k γ.length)) hl
    have hl' : k + 1 + γ.length ≤ n := by
      have : k + 1 + γ.length = k + (γ.length + 1) := by lib_nat
      rw [this]; exact hl
    have ih := xi_Hm n (k + 1) γ j (Nat.lt_of_succ_lt_succ hj) hl'
    have e : k + (j + 1) = k + 1 + j := by lib_nat
    rw [e]
    have hne : k ≠ k + 1 + j := Nat.ne_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self k) (Nat.le_add_right (k + 1) j))
    show Eqv K n (xi (k + 1 + j) (creK K k a (Hm K n (k + 1) γ)))
      (creK K k a (Hm K n (k + 1) (incAt j γ)) ++ scaleT K (cN K (nthE j γ)) (creK K k a (Hm K n (k + 1) (decAt j γ))))
    rw [xi_creK_cross K _ k hne]
    have l1 := lenP_Hm K n (k + 1) (incAt j γ)
    have l2 := lenP_Hm K n (k + 1) (decAt j γ)
    refine eqv_trans K n _ _ _ (eqv_creK K n k hkn a _ _ (lenP_xi n _ _ (lenP_Hm K n (k + 1) γ))
      (lenP_app n _ _ l1 (lenP_scale K n _ _ l2)) ih) ?_
    refine eqv_trans K n _ _ _ (eqv_creK_app K n k hkn a _ _ l1 (lenP_scale K n _ _ l2)) ?_
    exact eqv_app K n _ _ _ _ (eqv_refl K n _) (eqv_creK_scale K n k hkn _ a _ l2)

end GaussHermite

#print axioms GaussHermite.adj
#print axioms GaussHermite.rodrigues
#print axioms GaussHermite.herm_dk
#print axioms GaussHermite.comm_cre
#print axioms GaussHermite.dP_He
#print axioms GaussHermite.herm_sq
#print axioms GaussHermite.herm_orth
#print axioms GaussHermite.rodrigues_m
#print axioms GaussHermite.dPk_creK_low
#print axioms GaussHermite.Dm_creK
#print axioms GaussHermite.dP_Hm_low
#print axioms GaussHermite.herm_m
#print axioms GaussHermite.xi_Hm
