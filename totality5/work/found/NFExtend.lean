/-
  T106 (b), slice N4d(iv). found/NFExtend — in the classical point, the
  cardinal base of con-nf's freedom of action:
  * the complement of a small subset of κ contains a copy of κ;
  * (with ℕ ↪ μ) the complement of a small subset of μ contains a copy of
    μ (some column of μ × μ ↪ μ misses it);
  * on any type whose small complements are this big, a bijection between
    two small subsets extends to a permutation of the whole type
    (Cantor–Schröder–Bernstein on the complements); so on κ and on μ.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.NFCount
import found.NFLift

namespace Found

namespace NFE

open CP WO Card NFP NFPO NFB NFS NFC NFLi

variable (K : Classical') (P : ParamsO)

include K in
/-- the complement of a small subset of κ contains a copy of κ -/
theorem compl_kappa (D : P.κ → Prop) (hD : Small P {x // D x}) : ∃ f : P.κ → {x // ¬ D x}, Inj f := by
  refine dne K _ (fun hn => ?_)
  have hc : Small P {x // ¬ D x} := ⟨⟨fun x => x.val, fun x y e => Subtype.ext e⟩, hn⟩
  have hs := small_sum K P _ _ hD hc
  have ex : ∀ x : P.κ, ∃ s : {x // D x} ⊕ {x // ¬ D x}, (match s with | .inl a => a.val | .inr b => b.val) = x :=
    fun x => (K.lem (D x)).elim (fun h => ⟨.inl ⟨x, h⟩, rfl⟩) (fun h => ⟨.inr ⟨x, h⟩, rfl⟩)
  exact hs.2 ⟨fun x => K.ch _ (ex x), fun x y e => by
    have hx := K.ch_spec _ (ex x)
    have hy := K.ch_spec _ (ex y)
    have e' : K.ch _ (ex x) = K.ch _ (ex y) := e
    rw [e'] at hx
    exact hx.symm.trans hy⟩

variable {e : Nat → P.μ} (he : Inj e)

include K he in
/-- the complement of a small subset of μ contains a copy of μ -/
theorem compl_mu (D : P.μ → Prop) (hD : Small P {x // D x}) : ∃ f : P.μ → {x // ¬ D x}, Inj f := by
  have col : ∃ i, ∀ j, ¬ D (pair K P he (i, j)) := dne K _ (fun hn => by
    have hall : ∀ i, ∃ j, D (pair K P he (i, j)) := fun i => dne K _ (fun hj => hn ⟨i, fun j hd => hj ⟨j, hd⟩⟩)
    match hD.1 with
    | ⟨g, hg⟩ => exact P.κ_lt_μ.2 ⟨fun i => g ⟨_, K.ch_spec _ (hall i)⟩, fun i i' eq => by
        have e1 := congrArg Subtype.val (hg _ _ eq)
        have e2 := pair_inj K P he _ _ e1
        exact congrArg Prod.fst e2⟩)
  match col with
  | ⟨i, hi⟩ => exact ⟨fun j => ⟨pair K P he (i, j), hi j⟩, fun j j' eq => by
      have e1 := congrArg Subtype.val eq
      have e2 := pair_inj K P he _ _ e1
      exact congrArg Prod.snd e2⟩

/-! ## extending small partial bijections -/

theorem bcase_false {A : Sort _} : (b : Bool) → (t : b = true → A) → (f : b = false → A) → (h : b = false) →
    bcase b t f = f h
  | false, _, _, rfl => rfl

theorem bool_false : (b : Bool) → (b = true → False) → b = false
  | true, h => (h rfl).elim
  | false, _ => rfl

section Ext

variable {X : Type} (D R : X → Prop)
  (bigD : ∃ f : X → {x // ¬ D x}, Inj f) (bigR : ∃ f : X → {x // ¬ R x}, Inj f)
  (f : {x // D x} → {x // R x}) (g : {x // R x} → {x // D x})
  (fg : ∀ y, f (g y) = y) (gf : ∀ x, g (f x) = x)

include K bigD bigR in
theorem compl_iso : ∃ h : {x // ¬ D x} → {x // ¬ R x}, ∃ k : {x // ¬ R x} → {x // ¬ D x},
    (∀ y, h (k y) = y) ∧ (∀ x, k (h x) = x) :=
  match bigD, bigR with
  | ⟨a, ha⟩, ⟨b, hb⟩ =>
    let u : {x // ¬ D x} → {x // ¬ R x} := fun x => b x.val
    let v : {x // ¬ R x} → {x // ¬ D x} := fun y => a y.val
    have hu : Inj u := fun _ _ e => Subtype.ext (hb _ _ e)
    have hv : Inj v := fun _ _ e => Subtype.ext (ha _ _ e)
    ⟨csb K u v, csbInv K u v hv, csb_inv_right K u v hv, csb_inv_left K u v hu hv⟩

include K bigD bigR fg gf in
/-- a bijection between small subsets extends to a permutation -/
theorem extend : ∃ p q : X → X, (∀ x, p (q x) = x) ∧ (∀ x, q (p x) = x) ∧ ∀ x (hx : D x), p x = (f ⟨x, hx⟩).val :=
  match compl_iso K D R bigD bigR with
  | ⟨h, k, hk, kh⟩ =>
    let p : X → X := fun x => bcase (dec K (D x)) (fun c => (f ⟨x, (dec_spec K _).1 c⟩).val)
      (fun c => (h ⟨x, fun d => Bool.noConfusion (c.symm.trans ((dec_spec K _).2 d))⟩).val)
    let q : X → X := fun y => bcase (dec K (R y)) (fun c => (g ⟨y, (dec_spec K _).1 c⟩).val)
      (fun c => (k ⟨y, fun d => Bool.noConfusion (c.symm.trans ((dec_spec K _).2 d))⟩).val)
    have p_in : ∀ x (hx : D x), p x = (f ⟨x, hx⟩).val := fun x hx =>
      bcase_true _ _ _ ((dec_spec K _).2 hx)
    have p_out : ∀ x (hx : ¬ D x), p x = (h ⟨x, hx⟩).val := fun x hx =>
      bcase_false _ _ _ (bool_false _ (fun c => hx ((dec_spec K _).1 c)))
    have q_in : ∀ y (hy : R y), q y = (g ⟨y, hy⟩).val := fun y hy =>
      bcase_true _ _ _ ((dec_spec K _).2 hy)
    have q_out : ∀ y (hy : ¬ R y), q y = (k ⟨y, hy⟩).val := fun y hy =>
      bcase_false _ _ _ (bool_false _ (fun c => hy ((dec_spec K _).1 c)))
    ⟨p, q,
     fun y => (K.lem (R y)).elim
       (fun hy => by
         rw [q_in y hy, p_in _ (g ⟨y, hy⟩).property]
         exact congrArg Subtype.val (fg ⟨y, hy⟩))
       (fun hy => by
         rw [q_out y hy, p_out _ (k ⟨y, hy⟩).property]
         exact congrArg Subtype.val (hk ⟨y, hy⟩)),
     fun x => (K.lem (D x)).elim
       (fun hx => by
         rw [p_in x hx, q_in _ (f ⟨x, hx⟩).property]
         exact congrArg Subtype.val (gf ⟨x, hx⟩))
       (fun hx => by
         rw [p_out x hx, q_out _ (h ⟨x, hx⟩).property]
         exact congrArg Subtype.val (kh ⟨x, hx⟩)),
     p_in⟩

end Ext

include K in
/-- small partial bijections of κ extend to permutations of κ -/
theorem extend_kappa (D R : P.κ → Prop) (hD : Small P {x // D x}) (hR : Small P {x // R x})
    (f : {x // D x} → {x // R x}) (g : {x // R x} → {x // D x}) (fg : ∀ y, f (g y) = y) (gf : ∀ x, g (f x) = x) :
    ∃ p q : P.κ → P.κ, (∀ x, p (q x) = x) ∧ (∀ x, q (p x) = x) ∧ ∀ x (hx : D x), p x = (f ⟨x, hx⟩).val :=
  extend K D R (compl_kappa K P D hD) (compl_kappa K P R hR) f g fg gf

include K he in
/-- small partial bijections of μ extend to permutations of μ -/
theorem extend_mu (D R : P.μ → Prop) (hD : Small P {x // D x}) (hR : Small P {x // R x})
    (f : {x // D x} → {x // R x}) (g : {x // R x} → {x // D x}) (fg : ∀ y, f (g y) = y) (gf : ∀ x, g (f x) = x) :
    ∃ p q : P.μ → P.μ, (∀ x, p (q x) = x) ∧ (∀ x, q (p x) = x) ∧ ∀ x (hx : D x), p x = (f ⟨x, hx⟩).val :=
  extend K D R (compl_mu K P he D hD) (compl_mu K P he R hR) f g fg gf

end NFE

end Found

#print axioms Found.NFE.compl_kappa
#print axioms Found.NFE.compl_mu
#print axioms Found.NFE.compl_iso
#print axioms Found.NFE.extend
#print axioms Found.NFE.extend_kappa
#print axioms Found.NFE.extend_mu
#print axioms Found.NFE.bcase_false
#print axioms Found.NFE.bool_false
