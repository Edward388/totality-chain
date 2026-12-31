/-
  lib/TowCoef.lean — T46 shared library: coefficients in the tower Z[X_0, …, X_(m−1)] of lib/FrobTower (first part of
  path (a) of the open step L-WITTPOLY: reading the coefficients of a value in the tower).
    coefT m a e          the coefficient of the monomial Π X_j^(e j) (j < m) in a
    coefT_ext            depends only on e j for j < m
    coefT_add, coefT_zero, coefT_neg     additive
    incE e i             the exponent function e with e i raised by one
    coefT_var_inc        coefT (X_i · Q) (incE e i) = coefT Q e       (i < m)
    coefT_var_zero       coefT (X_i · Q) e = 0 when e i = 0           (i < m)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.FrobTower

namespace LibTowCoef
open DetChain LibRing LibZp LibPoly LibSylvRes LibCfMul LibSylvScal LibCfRing LibPolyNorm LibPolyCRing LibPolyEv
  LibFrobTower

variable {k : Nat} (hp : Prime1 (k + 1))

/-- the coefficient of Π X_j^(e j) (j < m). -/
def coefT : (m : Nat) → (tw hp m).T → (Nat → Nat) → Int
  | 0, c, _ => c
  | m + 1, P, e => letI := (tw hp m).dec; coefT m (cf (tw hp m).K (P : Pt (tw hp m).K).1 (e m)) e

theorem coefT_ext : ∀ (m : Nat) (a : (tw hp m).T) (e e' : Nat → Nat), (∀ j, j < m → e j = e' j) → coefT hp m a e = coefT hp m a e'
  | 0, _, _, _, _ => rfl
  | m + 1, P, e, e', h => by
    show coefT hp m _ e = coefT hp m _ e'
    rw [h m (Nat.lt_succ_self m)]
    exact coefT_ext m _ e e' (fun j hj => h j (Nat.lt_succ_of_lt hj))

theorem coefT_add : ∀ (m : Nat) (a b : (tw hp m).T) (e : Nat → Nat),
    coefT hp m ((tw hp m).K.add a b) e = coefT hp m a e + coefT hp m b e
  | 0, _, _, _ => rfl
  | m + 1, a, b, e => by
    letI := (tw hp m).dec
    show coefT hp m (cf (tw hp m).K (emb (tw hp m).K (addP (tw hp m).K (a : Pt (tw hp m).K).1 (b : Pt (tw hp m).K).1)).1 (e m)) e = _
    rw [val_emb, cf_addP, coefT_add m]
    rfl

theorem coefT_zero : ∀ (m : Nat) (e : Nat → Nat), coefT hp m (tw hp m).K.zero e = 0
  | 0, _ => rfl
  | m + 1, e => by
    letI := (tw hp m).dec
    show coefT hp m (cf (tw hp m).K ([] : List (tw hp m).T) (e m)) e = 0
    exact coefT_zero m e

theorem coefT_neg (m : Nat) (a : (tw hp m).T) (e : Nat → Nat) : coefT hp m ((tw hp m).K.neg a) e = - coefT hp m a e := by
  have h := coefT_add hp m a ((tw hp m).K.neg a) e
  rw [show (tw hp m).K.add a ((tw hp m).K.neg a) = (tw hp m).K.zero from (tw hp m).K.add_neg a, coefT_zero] at h
  generalize coefT hp m a e = u at h ⊢; generalize coefT hp m ((tw hp m).K.neg a) e = v at h ⊢
  calc v = (u + v) + -u := by lib_int
    _ = -u := by rw [← h]; lib_int

/-- e with e i raised by one. -/
def incE (e : Nat → Nat) (i : Nat) : Nat → Nat := fun j => cond (Nat.beq j i) (e j + 1) (e j)

theorem beq_self : ∀ n : Nat, Nat.beq n n = true
  | 0 => rfl
  | n + 1 => beq_self n

theorem beq_lt : ∀ i m : Nat, i < m → Nat.beq m i = false
  | _, 0, h => absurd h (Nat.not_lt_zero _)
  | 0, _ + 1, _ => rfl
  | i + 1, m + 1, h => beq_lt i m (Nat.lt_of_succ_lt_succ h)

theorem beq_lt' : ∀ i m : Nat, i < m → Nat.beq i m = false
  | _, 0, h => absurd h (Nat.not_lt_zero _)
  | 0, _ + 1, _ => rfl
  | i + 1, m + 1, h => beq_lt' i m (Nat.lt_of_succ_lt_succ h)

theorem incE_self (e : Nat → Nat) (i : Nat) : incE e i i = e i + 1 := by
  show cond (Nat.beq i i) _ _ = _; rw [beq_self]; rfl

theorem incE_lt (e : Nat → Nat) (i j : Nat) (h : j < i) : incE e i j = e j := by
  show cond (Nat.beq j i) _ _ = _; rw [beq_lt' j i h]; rfl

theorem incE_gt (e : Nat → Nat) (i j : Nat) (h : i < j) : incE e i j = e j := by
  show cond (Nat.beq j i) _ _ = _; rw [beq_lt i j h]; rfl

section Lev
variable {R : Type} [DecidableEq R] (K : CRing R)

/-- coefficients of X · Q. -/
theorem cf_X_mul (Q : List R) : ∀ j, cf K (mulP K (Xp K).1 Q) (j + 1) = cf K Q j := fun j => by
  rw [cf_mulP_congr K (Xp K).1 [K.zero, K.one] Q Q (val_emb K _) (fun _ => rfl)]
  show cf K (addP K (mulC K K.zero Q) (K.zero :: addP K (mulC K K.one Q) (K.zero :: mulP K [] Q))) (j + 1) = _
  rw [cf_addP, cf_mulC]
  show K.add (K.mul K.zero _) (cf K (addP K (mulC K K.one Q) (K.zero :: [])) j) = _
  rw [cf_addP, cf_mulC]
  have : cf K (K.zero :: ([] : List R)) j = K.zero := by cases j <;> rfl
  rw [this]; generalize cf K Q j = u; generalize cf K Q (j + 1) = v; lib_ring

theorem cf_X_mul0 (Q : List R) : cf K (mulP K (Xp K).1 Q) 0 = K.zero := by
  rw [cf_mulP_congr K (Xp K).1 [K.zero, K.one] Q Q (val_emb K _) (fun _ => rfl)]
  show cf K (addP K (mulC K K.zero Q) (K.zero :: addP K (mulC K K.one Q) (K.zero :: mulP K [] Q))) 0 = _
  rw [cf_addP, cf_mulC]
  show K.add (K.mul K.zero _) K.zero = K.zero
  generalize cf K Q 0 = u; lib_ring

/-- coefficients of c · Q. -/
theorem cf_C_mul (c : R) (Q : List R) (j : Nat) : cf K (mulP K (Cp K c).1 Q) j = K.mul c (cf K Q j) := by
  rw [cf_mulP_congr K (Cp K c).1 [c] Q Q (val_emb K _) (fun _ => rfl)]
  show cf K (addP K (mulC K c Q) (K.zero :: mulP K [] Q)) j = _
  rw [cf_addP, cf_mulC]
  have : cf K (K.zero :: mulP K [] Q) j = K.zero := by cases j <;> rfl
  rw [this]; generalize cf K Q j = u; lib_ring

end Lev

theorem vr_top (m : Nat) : vr hp (m + 1) m = (letI := (tw hp m).dec; Xp (tw hp m).K) := by
  show (letI := (tw hp m).dec; cond (Nat.beq m m) (Xp (tw hp m).K) (Cp (tw hp m).K (vr hp m m))) = _
  rw [beq_self]; rfl

theorem vr_low (m i : Nat) (h : i < m) : vr hp (m + 1) i = (letI := (tw hp m).dec; Cp (tw hp m).K (vr hp m i)) := by
  show (letI := (tw hp m).dec; cond (Nat.beq i m) (Xp (tw hp m).K) (Cp (tw hp m).K (vr hp m i))) = _
  rw [beq_lt' i m h]; rfl

/-- **Multiplying by X_i shifts the exponent of X_i.** -/
theorem coefT_var : ∀ (m i : Nat), i < m → ∀ (Q : (tw hp m).T) (e : Nat → Nat),
    coefT hp m ((tw hp m).K.mul (vr hp m i) Q) (incE e i) = coefT hp m Q e ∧
    (e i = 0 → coefT hp m ((tw hp m).K.mul (vr hp m i) Q) e = 0)
  | 0, i, h, _, _ => absurd h (Nat.not_lt_zero i)
  | m + 1, i, h, Q, e => by
    letI := (tw hp m).dec
    cases Nat.lt_or_ge i m with
    | inl hl =>
      rw [vr_low hp m i hl]
      have key : ∀ e' : Nat → Nat, coefT hp (m + 1) ((tw hp (m + 1)).K.mul (Cp (tw hp m).K (vr hp m i)) Q) e' =
          coefT hp m ((tw hp m).K.mul (vr hp m i) (cf (tw hp m).K (Q : Pt (tw hp m).K).1 (e' m))) e' := fun e' => by
        show coefT hp m (cf (tw hp m).K (emb (tw hp m).K (mulP (tw hp m).K (Cp (tw hp m).K (vr hp m i)).1 (Q : Pt (tw hp m).K).1)).1 (e' m)) e' = _
        rw [val_emb, cf_C_mul]
      refine ⟨?_, fun h0 => ?_⟩
      · rw [key, incE_gt e i m hl]
        exact (coefT_var m i hl _ e).1.trans (by
          show coefT hp m (cf (tw hp m).K (Q : Pt (tw hp m).K).1 (e m)) e = coefT hp (m + 1) Q e; rfl)
      · rw [key]; exact (coefT_var m i hl _ e).2 h0
    | inr hg =>
      have him : i = m := Nat.le_antisymm (Nat.le_of_lt_succ h) hg
      subst him
      rw [vr_top hp i]
      have key : ∀ e' : Nat → Nat, coefT hp (i + 1) ((tw hp (i + 1)).K.mul (Xp (tw hp i).K) Q) e' =
          coefT hp i (cf (tw hp i).K (mulP (tw hp i).K (Xp (tw hp i).K).1 (Q : Pt (tw hp i).K).1) (e' i)) e' := fun e' => by
        show coefT hp i (cf (tw hp i).K (emb (tw hp i).K (mulP (tw hp i).K (Xp (tw hp i).K).1 (Q : Pt (tw hp i).K).1)).1 (e' i)) e' = _
        rw [val_emb]
      refine ⟨?_, fun h0 => ?_⟩
      · rw [key, incE_self, cf_X_mul]
        exact coefT_ext hp i _ _ _ (fun j hj => incE_lt e i j hj)
      · rw [key, h0, cf_X_mul0]; exact coefT_zero hp i e

end LibTowCoef

#print axioms LibTowCoef.coefT
#print axioms LibTowCoef.coefT_ext
#print axioms LibTowCoef.coefT_add
#print axioms LibTowCoef.coefT_zero
#print axioms LibTowCoef.coefT_neg
#print axioms LibTowCoef.incE
#print axioms LibTowCoef.beq_self
#print axioms LibTowCoef.beq_lt
#print axioms LibTowCoef.beq_lt'
#print axioms LibTowCoef.incE_self
#print axioms LibTowCoef.incE_lt
#print axioms LibTowCoef.incE_gt
#print axioms LibTowCoef.cf_X_mul
#print axioms LibTowCoef.cf_X_mul0
#print axioms LibTowCoef.cf_C_mul
#print axioms LibTowCoef.vr_top
#print axioms LibTowCoef.vr_low
#print axioms LibTowCoef.coefT_var
