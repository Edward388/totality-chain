/-
  ym/GaussPos — T45, H0 positivity, step 6: every polynomial is a Hermite combination, and G(p²) ≥ 0.

    poly_exp     p ≡ Σ_s c_s He_{α_s}                    (x_i He_α ≡ He_{α+e_i} + α_i He_{α−e_i}, by induction on degree)
    Gp_ev        G(Σ_s c_s He_{α_s} · Σ_t d_t He_{β_t}) = Σ_{s,t} c_s d_t α_s! [α_s = β_t]
    Qf_nn        Σ_{s,t} c_s c_t α_s! [α_s = α_t] = Σ_α α! (Σ_{α_s = α} c_s)² ≥ 0
    gauss_pos    G(p²) ≥ 0 for every polynomial p, in any ordered ring
  (Sum-of-squares positivity of the Gaussian, hence of the sphere functional on squares of polynomials.)
  Lean 4 core only, proofs by hand, no axioms.
-/
import ym.GaussHermite
import ym.QuatUnit

namespace GaussPos

open SU2Char Gauss GaussPoly GaussSubst GaussRot GaussHermite YMChain

variable {R : Type} (K : DetChain.CRing R)

def ev (n : Nat) : List (R × List Nat) → List (Term R)
  | [] => []
  | t :: E => scaleT K t.1 (Hm K n 0 t.2) ++ ev n E

def LenH (n : Nat) : List (R × List Nat) → Prop
  | [] => True
  | t :: E => t.2.length = n ∧ LenH n E

theorem lenP_ev (n : Nat) : ∀ E, LenP n (ev K n E)
  | [] => trivial
  | t :: E => lenP_app n _ _ (lenP_scale K n _ _ (lenP_Hm K n 0 t.2)) (lenP_ev n E)

theorem lenH_app (n : Nat) : ∀ E F : List (R × List Nat), LenH n E → LenH n F → LenH n (E ++ F)
  | [], _, _, h => h
  | _ :: E, F, h, g => ⟨h.1, lenH_app n E F h.2 g⟩

theorem ev_app (n : Nat) : ∀ E F, ev K n (E ++ F) = ev K n E ++ ev K n F
  | [], _ => rfl
  | t :: E, F => by
    show scaleT K t.1 (Hm K n 0 t.2) ++ ev K n (E ++ F) = (scaleT K t.1 (Hm K n 0 t.2) ++ ev K n E) ++ ev K n F
    rw [ev_app n E F, app_assoc']

def xiH (i : Nat) : List (R × List Nat) → List (R × List Nat)
  | [] => []
  | t :: E => (t.1, incAt i t.2) :: (K.mul t.1 (cN K (nthE i t.2)), decAt i t.2) :: xiH i E

theorem lenH_xiH (n i : Nat) : ∀ E, LenH n E → LenH n (xiH K i E)
  | [], _ => trivial
  | t :: E, h => ⟨(len_incAt i t.2).trans h.1, (len_decAt i t.2).trans h.1, lenH_xiH n i E h.2⟩

theorem xi_ev (n i : Nat) (hi : i < n) : ∀ E, LenH n E → Eqv K n (xi i (ev K n E)) (ev K n (xiH K i E))
  | [], _ => eqv_refl K n []
  | t :: E, h => by
    show Eqv K n (xi i (scaleT K t.1 (Hm K n 0 t.2) ++ ev K n E))
      (scaleT K t.1 (Hm K n 0 (incAt i t.2)) ++ (scaleT K (K.mul t.1 (cN K (nthE i t.2))) (Hm K n 0 (decAt i t.2))
        ++ ev K n (xiH K i E)))
    rw [xi_app, xi_scale, ← app_assoc']
    refine eqv_app K n _ _ _ _ ?_ (xi_ev n i hi E h.2)
    have x := xi_Hm K n 0 t.2 i (by rw [h.1]; exact hi) (by rw [Nat.zero_add, h.1]; exact Nat.le_refl n)
    rw [Nat.zero_add] at x
    refine eqv_trans K n _ _ _ (eqv_scale K n t.1 _ _ x) ?_
    rw [scale_app, scale_scale]
    exact eqv_refl K n _

theorem Hm_zeros (n : Nat) : ∀ m k, Hm K n k (zerosL m) = one K n
  | 0, _ => rfl
  | m + 1, k => Hm_zeros n m (k + 1)

theorem mono_exp (n : Nat) (c : R) : ∀ d (α : List Nat), α.length = n → sumL α ≤ d →
    ∃ E, LenH n E ∧ Eqv K n [(c, α)] (ev K n E) := by
  intro d
  induction d with
  | zero =>
    intro α hl hs
    have h0 : sumL α = 0 := Nat.le_antisymm hs (Nat.zero_le _)
    refine ⟨[(c, α)], ⟨hl, trivial⟩, fun r _ => ?_⟩
    have ez : α = zerosL n := by rw [zero_sum α h0, hl]
    show Bf K [(c, α)] r = Bf K (scaleT K c (Hm K n 0 α) ++ []) r
    rw [ez, Hm_zeros, app_nil]
    show K.add (row K (c, zerosL n) r) K.zero = K.add (row K (K.mul c K.one, zerosL n) r) K.zero
    rw [row_coef K (K.mul c K.one) c _ (by lib_ring)]
  | succ d ih =>
    intro α hl hs
    cases Nat.lt_or_ge (sumL α) 1 with
    | inl h0 =>
      have z : sumL α = 0 := Nat.le_antisymm (Nat.le_of_lt_succ h0) (Nat.zero_le _)
      exact ih α hl (by rw [z]; exact Nat.zero_le _)
    | inr hpos =>
      obtain ⟨i, hi, hp⟩ := exists_pos α hpos
      have hβl : (decAt i α).length = n := (len_decAt i α).trans hl
      have hsb : sumL (decAt i α) + 1 = sumL α := sum_decAt i α hp
      obtain ⟨E, hE, eq⟩ := ih (decAt i α) hβl (Nat.le_of_succ_le_succ (show sumL (decAt i α) + 1 ≤ d + 1 by rw [hsb]; exact hs))
      refine ⟨xiH K i E, lenH_xiH K n i E hE, ?_⟩
      have hin : i < n := by rw [← hl]; exact hi
      have x : xi i [(c, decAt i α)] = [(c, α)] := by
        show [(c, incAt i (decAt i α))] = _; rw [incAt_decAt i α hp]
      rw [← x]
      exact eqv_trans K n _ _ _ (eqv_xi K n i hin _ _ ⟨hβl, trivial⟩ (lenP_ev K n E) eq) (xi_ev K n i hin E hE)

/-- **Every polynomial is a combination of Hermite polynomials.** -/
theorem poly_exp (n : Nat) : ∀ p : List (Term R), LenP n p → ∃ E, LenH n E ∧ Eqv K n p (ev K n E)
  | [], _ => ⟨[], trivial, eqv_refl K n []⟩
  | t :: p, h => by
    obtain ⟨E1, h1, e1⟩ := mono_exp K n t.1 (sumL t.2) t.2 h.1 (Nat.le_refl _)
    obtain ⟨E2, h2, e2⟩ := poly_exp n p h.2
    refine ⟨E1 ++ E2, lenH_app n E1 E2 h1 h2, ?_⟩
    rw [ev_app]
    show Eqv K n ([(t.1, t.2)] ++ p) _
    exact eqv_app K n _ _ _ _ e1 e2

/-! ### the Gram form in the Hermite basis -/

def kr (α β : List Nat) : R := if α = β then cN K (factL α) else K.zero

def rowQ (s : R × List Nat) : List (R × List Nat) → R
  | [] => K.zero
  | t :: F => K.add (K.mul (K.mul s.1 t.1) (kr K s.2 t.2)) (rowQ s F)

def Qf : List (R × List Nat) → List (R × List Nat) → R
  | [], _ => K.zero
  | s :: E, F => K.add (rowQ K s F) (Qf E F)

theorem gp_app_r (X A B : List (Term R)) : Gp K (mulP K X (A ++ B)) = K.add (Gp K (mulP K X A)) (Gp K (mulP K X B)) := by
  rw [gp_comm, mulP_app_l, Gp_app, gp_comm K A, gp_comm K B]

theorem g_row (n : Nat) (s : R × List Nat) (hs : s.2.length = n) : ∀ F, LenH n F →
    Gp K (mulP K (scaleT K s.1 (Hm K n 0 s.2)) (ev K n F)) = rowQ K s F
  | [], _ => by
    show Gp K (mulP K _ []) = K.zero
    rw [gp_comm]; rfl
  | t :: F, h => by
    show Gp K (mulP K _ (scaleT K t.1 (Hm K n 0 t.2) ++ ev K n F)) = K.add _ (rowQ K s F)
    rw [gp_app_r, g_row n s hs F h.2, scale_mulP, mulP_scale_r, Gp_scale, Gp_scale, herm_m K n s.2 t.2 hs h.1, ← K.mul_assoc]
    rfl

theorem Gp_ev (n : Nat) (F : List (R × List Nat)) (hF : LenH n F) : ∀ E, LenH n E →
    Gp K (mulP K (ev K n E) (ev K n F)) = Qf K E F
  | [], _ => rfl
  | s :: E, h => by
    show Gp K (mulP K (scaleT K s.1 (Hm K n 0 s.2) ++ ev K n E) (ev K n F)) = K.add (rowQ K s F) (Qf K E F)
    rw [mulP_app_l, Gp_app, g_row K n s h.1 F hF, Gp_ev n F hF E h.2]

/-! ### positivity of the Gram form -/

def sel (α : List Nat) : List (R × List Nat) → List (R × List Nat)
  | [] => []
  | t :: E => if t.2 = α then t :: sel α E else sel α E

def rej (α : List Nat) : List (R × List Nat) → List (R × List Nat)
  | [] => []
  | t :: E => if t.2 = α then rej α E else t :: rej α E

def sumC : List (R × List Nat) → R
  | [] => K.zero
  | t :: E => K.add t.1 (sumC E)

theorem rowQ_split (α : List Nat) (s : R × List Nat) : ∀ F, rowQ K s F = K.add (rowQ K s (sel α F)) (rowQ K s (rej α F))
  | [] => (K.zero_add _).symm
  | t :: F => by
    have ih := rowQ_split α s F
    by_cases h : t.2 = α
    · have e1 : sel α (t :: F) = t :: sel α F := if_pos h
      have e2 : rej α (t :: F) = rej α F := if_pos h
      rw [e1, e2]
      show K.add _ (rowQ K s F) = K.add (K.add _ (rowQ K s (sel α F))) _
      rw [ih]
      generalize K.mul (K.mul s.1 t.1) (kr K s.2 t.2) = a
      generalize rowQ K s (sel α F) = b; generalize rowQ K s (rej α F) = c
      lib_ring
    · have e1 : sel α (t :: F) = sel α F := if_neg h
      have e2 : rej α (t :: F) = t :: rej α F := if_neg h
      rw [e1, e2]
      show K.add _ (rowQ K s F) = K.add _ (K.add _ (rowQ K s (rej α F)))
      rw [ih]
      generalize K.mul (K.mul s.1 t.1) (kr K s.2 t.2) = a
      generalize rowQ K s (sel α F) = b; generalize rowQ K s (rej α F) = c
      lib_ring

theorem Qf_split_r (α : List Nat) (F : List (R × List Nat)) : ∀ E, Qf K E F = K.add (Qf K E (sel α F)) (Qf K E (rej α F))
  | [] => (K.zero_add _).symm
  | s :: E => by
    show K.add (rowQ K s F) (Qf K E F) = K.add (K.add (rowQ K s (sel α F)) (Qf K E (sel α F))) (K.add (rowQ K s (rej α F)) (Qf K E (rej α F)))
    rw [rowQ_split K α s F, Qf_split_r α F E]
    generalize rowQ K s (sel α F) = a; generalize rowQ K s (rej α F) = b
    generalize Qf K E (sel α F) = c; generalize Qf K E (rej α F) = d
    lib_ring

theorem Qf_split_l (α : List Nat) (F : List (R × List Nat)) : ∀ E, Qf K E F = K.add (Qf K (sel α E) F) (Qf K (rej α E) F)
  | [] => (K.zero_add _).symm
  | s :: E => by
    have ih := Qf_split_l α F E
    by_cases h : s.2 = α
    · have e1 : sel α (s :: E) = s :: sel α E := if_pos h
      have e2 : rej α (s :: E) = rej α E := if_pos h
      rw [e1, e2]
      show K.add (rowQ K s F) (Qf K E F) = K.add (K.add (rowQ K s F) (Qf K (sel α E) F)) _
      rw [ih]
      generalize rowQ K s F = a; generalize Qf K (sel α E) F = b; generalize Qf K (rej α E) F = c
      lib_ring
    · have e1 : sel α (s :: E) = sel α E := if_neg h
      have e2 : rej α (s :: E) = s :: rej α E := if_neg h
      rw [e1, e2]
      show K.add (rowQ K s F) (Qf K E F) = K.add _ (K.add (rowQ K s F) (Qf K (rej α E) F))
      rw [ih]
      generalize rowQ K s F = a; generalize Qf K (sel α E) F = b; generalize Qf K (rej α E) F = c
      lib_ring

theorem term_zero (a b : R) (r : R) : K.add (K.mul (K.mul a b) K.zero) r = r := by
  rw [DetChain.mul_zero, K.zero_add]

theorem rowQ_rej_zero (α : List Nat) (s : R × List Nat) (hs : s.2 = α) : ∀ F, rowQ K s (rej α F) = K.zero
  | [] => rfl
  | t :: F => by
    by_cases h : t.2 = α
    · have e : rej α (t :: F) = rej α F := if_pos h
      rw [e]; exact rowQ_rej_zero α s hs F
    · have e : rej α (t :: F) = t :: rej α F := if_neg h
      rw [e]
      show K.add (K.mul (K.mul s.1 t.1) (kr K s.2 t.2)) (rowQ K s (rej α F)) = K.zero
      have k0 : kr K s.2 t.2 = K.zero := if_neg (fun e => h (e.symm.trans hs))
      rw [k0, term_zero, rowQ_rej_zero α s hs F]

theorem rowQ_sel_zero (α : List Nat) (s : R × List Nat) (hs : s.2 ≠ α) : ∀ F, rowQ K s (sel α F) = K.zero
  | [] => rfl
  | t :: F => by
    by_cases h : t.2 = α
    · have e : sel α (t :: F) = t :: sel α F := if_pos h
      rw [e]
      show K.add (K.mul (K.mul s.1 t.1) (kr K s.2 t.2)) (rowQ K s (sel α F)) = K.zero
      have k0 : kr K s.2 t.2 = K.zero := if_neg (fun e => hs (e.trans h))
      rw [k0, term_zero, rowQ_sel_zero α s hs F]
    · have e : sel α (t :: F) = sel α F := if_neg h
      rw [e]; exact rowQ_sel_zero α s hs F

theorem Qf_sel_rej (α : List Nat) (F : List (R × List Nat)) : ∀ E, Qf K (sel α E) (rej α F) = K.zero
  | [] => rfl
  | s :: E => by
    by_cases h : s.2 = α
    · have e : sel α (s :: E) = s :: sel α E := if_pos h
      rw [e]; show K.add (rowQ K s (rej α F)) (Qf K (sel α E) (rej α F)) = K.zero
      rw [rowQ_rej_zero K α s h F, Qf_sel_rej α F E, K.zero_add]
    · have e : sel α (s :: E) = sel α E := if_neg h
      rw [e]; exact Qf_sel_rej α F E

theorem Qf_rej_sel (α : List Nat) (F : List (R × List Nat)) : ∀ E, Qf K (rej α E) (sel α F) = K.zero
  | [] => rfl
  | s :: E => by
    by_cases h : s.2 = α
    · have e : rej α (s :: E) = rej α E := if_pos h
      rw [e]; exact Qf_rej_sel α F E
    · have e : rej α (s :: E) = s :: rej α E := if_neg h
      rw [e]; show K.add (rowQ K s (sel α F)) (Qf K (rej α E) (sel α F)) = K.zero
      rw [rowQ_sel_zero K α s h F, Qf_rej_sel α F E, K.zero_add]

def AllI (α : List Nat) : List (R × List Nat) → Prop
  | [] => True
  | t :: E => t.2 = α ∧ AllI α E

theorem allI_sel (α : List Nat) : ∀ E : List (R × List Nat), AllI α (sel α E)
  | [] => trivial
  | t :: E => by
    by_cases h : t.2 = α
    · have e : sel α (t :: E) = t :: sel α E := if_pos h
      rw [e]; exact ⟨h, allI_sel α E⟩
    · have e : sel α (t :: E) = sel α E := if_neg h
      rw [e]; exact allI_sel α E

theorem rowQ_all (α : List Nat) (s : R × List Nat) (hs : s.2 = α) : ∀ F, AllI α F →
    rowQ K s F = K.mul (K.mul s.1 (sumC K F)) (cN K (factL α))
  | [], _ => by show K.zero = K.mul (K.mul s.1 K.zero) _; rw [DetChain.mul_zero, K.mul_comm, DetChain.mul_zero]
  | t :: F, h => by
    show K.add (K.mul (K.mul s.1 t.1) (kr K s.2 t.2)) (rowQ K s F) = K.mul (K.mul s.1 (K.add t.1 (sumC K F))) _
    have k1 : kr K s.2 t.2 = cN K (factL α) := by
      show (if s.2 = t.2 then cN K (factL s.2) else K.zero) = _
      rw [if_pos (hs.trans h.1.symm), hs]
    rw [k1, rowQ_all α s hs F h.2]
    generalize cN K (factL α) = w; generalize sumC K F = S
    lib_ring

theorem Qf_all (α : List Nat) (F : List (R × List Nat)) (hF : AllI α F) : ∀ E, AllI α E →
    Qf K E F = K.mul (K.mul (sumC K E) (sumC K F)) (cN K (factL α))
  | [], _ => by show K.zero = K.mul (K.mul K.zero _) _; rw [K.mul_comm K.zero, DetChain.mul_zero, K.mul_comm, DetChain.mul_zero]
  | s :: E, h => by
    show K.add (rowQ K s F) (Qf K E F) = K.mul (K.mul (K.add s.1 (sumC K E)) (sumC K F)) _
    rw [rowQ_all K α s h.1 F hF, Qf_all α F hF E h.2]
    generalize cN K (factL α) = w; generalize sumC K F = S; generalize sumC K E = T
    lib_ring

theorem len_rej (α : List Nat) : ∀ E : List (R × List Nat), (rej α E).length ≤ E.length
  | [] => Nat.le_refl 0
  | t :: E => by
    by_cases h : t.2 = α
    · have e : rej α (t :: E) = rej α E := if_pos h
      rw [e]; exact Nat.le_succ_of_le (len_rej α E)
    · have e : rej α (t :: E) = t :: rej α E := if_neg h
      rw [e]; exact Nat.succ_le_succ (len_rej α E)

variable (O : ORing K)

theorem one_nn : O.le K.zero K.one := by
  have := QuatUnit.sq_nn K O K.one; rw [K.one_mul] at this; exact this

/-- **The Gram form is positive:** Σ_{s,t} c_s c_t α_s! [α_s = α_t] ≥ 0. -/
theorem Qf_nn : ∀ (N : Nat) (E : List (R × List Nat)), E.length ≤ N → O.le K.zero (Qf K E E)
  | 0, [], _ => O.le_refl _
  | 0, _ :: _, h => absurd h (Nat.not_succ_le_zero _)
  | _ + 1, [], _ => O.le_refl _
  | N + 1, s :: E, h => by
    let α := s.2
    have split : Qf K (s :: E) (s :: E) = K.add (Qf K (sel α (s :: E)) (sel α (s :: E))) (Qf K (rej α (s :: E)) (rej α (s :: E))) := by
      rw [Qf_split_l K α (s :: E) (s :: E), Qf_split_r K α (s :: E) (sel α (s :: E)), Qf_split_r K α (s :: E) (rej α (s :: E)),
        Qf_sel_rej, Qf_rej_sel, DetChain.add_zero', K.zero_add]
    rw [split]
    have A : O.le K.zero (Qf K (sel α (s :: E)) (sel α (s :: E))) := by
      rw [Qf_all K α _ (allI_sel α _) _ (allI_sel α _)]
      exact O.mul_nonneg _ _ (QuatUnit.sq_nn K O _) (SU2CharExp.cN_nn K O (one_nn K O) _)
    have e : rej α (s :: E) = rej α E := if_pos rfl
    have B : O.le K.zero (Qf K (rej α (s :: E)) (rej α (s :: E))) := by
      rw [e]; exact Qf_nn N (rej α E) (Nat.le_trans (len_rej α E) (Nat.le_of_succ_le_succ h))
    have := O.add_le_add _ _ _ _ A B
    rw [K.zero_add] at this; exact this

/-- **Positivity of the Gaussian functional on squares:** G(p²) ≥ 0. -/
theorem gauss_pos (n : Nat) (p : List (Term R)) (hp : LenP n p) : O.le K.zero (Gp K (mulP K p p)) := by
  obtain ⟨E, hE, e⟩ := poly_exp K n p hp
  have hv := lenP_ev K n E
  have q : Gp K (mulP K p p) = Gp K (mulP K (ev K n E) (ev K n E)) := by
    rw [Gp_mulP, Gp_mulP, e p hp, Bf_comm, e _ hv]
  rw [q, Gp_ev K n E hE E hE]
  exact Qf_nn K O E.length E (Nat.le_refl _)

end GaussPos

#print axioms GaussPos.poly_exp
#print axioms GaussPos.Qf_nn
#print axioms GaussPos.gauss_pos
