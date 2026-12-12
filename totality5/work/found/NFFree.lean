/-
  T106 (b), slice N4d(v). found/NFFree — in the classical point (ℕ ↪ μ),
  freedom of action for base permutations (con-nf): a small specification
  * a bijection φ between two small sets of litters,
  * for every litter i, a bijection ψ_i between two small sets of positions
    in κ (atoms (i, k) of litter i go to atoms (φ i, ψ_i k)),
  extends to a base permutation π: litters go to litters exactly
  (π[L_i] = L_{p i} with p a permutation of μ extending φ), near-litters to
  near-litters, and π(i, k) = (φ i, ψ_i k) on the specification.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.NFExtend

namespace Found

namespace NFF

open CP WO Card NFP NFPO NFB NFS NFC NFE

variable (K : Classical') (P : ParamsO) {e : Nat → P.μ} (he : Inj e)

/-- a permutation of a type extending given data -/
def PermExt {X : Type} (D R : X → Prop) (f : {x // D x} → {x // R x}) (pq : (X → X) × (X → X)) : Prop :=
  (∀ x, pq.1 (pq.2 x) = x) ∧ (∀ x, pq.2 (pq.1 x) = x) ∧ ∀ x (hx : D x), pq.1 x = (f ⟨x, hx⟩).val

variable (DL RL : P.μ → Prop) (hDL : Small P {x // DL x}) (hRL : Small P {x // RL x})
  (φ : {x // DL x} → {x // RL x}) (φ' : {x // RL x} → {x // DL x})
  (φφ : ∀ y, φ (φ' y) = y) (φ'φ : ∀ x, φ' (φ x) = x)
  (Da Ra : P.μ → P.κ → Prop) (hDa : ∀ i, Small P {x // Da i x}) (hRa : ∀ i, Small P {x // Ra i x})
  (ψ : ∀ i, {x // Da i x} → {x // Ra i x}) (ψ' : ∀ i, {x // Ra i x} → {x // Da i x})
  (ψψ : ∀ i y, ψ i (ψ' i y) = y) (ψ'ψ : ∀ i x, ψ' i (ψ i x) = x)

include K he hDL hRL φφ φ'φ in
theorem lit_ex : ∃ pq, PermExt DL RL φ pq :=
  match extend_mu K P he DL RL hDL hRL φ φ' φφ φ'φ with
  | ⟨p, q, h1, h2, h3⟩ => ⟨(p, q), h1, h2, h3⟩

include K hDa hRa ψψ ψ'ψ in
theorem pos_ex (i : P.μ) : ∃ st, PermExt (Da i) (Ra i) (ψ i) st :=
  match extend_kappa K P (Da i) (Ra i) (hDa i) (hRa i) (ψ i) (ψ' i) (ψψ i) (ψ'ψ i) with
  | ⟨p, q, h1, h2, h3⟩ => ⟨(p, q), h1, h2, h3⟩

include K he hDL hRL φφ φ'φ hDa hRa ψψ ψ'ψ in
/-- freedom of action for base permutations -/
theorem free_base : ∃ π : BPerm P, (∀ i (hi : DL i) k (hk : Da i k),
      π.f (i, k) = ((φ ⟨i, hi⟩).val, (ψ i ⟨k, hk⟩).val)) ∧
    ∃ p : P.μ → P.μ, ∀ i a, (img P π.g (litter P i) a ↔ litter P (p i) a) := by
  obtain ⟨⟨p, q⟩, hpq1', hpq2', hpq3'⟩ := lit_ex K P he DL RL hDL hRL φ φ' φφ φ'φ
  have hpq1 : ∀ x, p (q x) = x := hpq1'
  have hpq2 : ∀ x, q (p x) = x := hpq2'
  have hpq3 : ∀ x (hx : DL x), p x = (φ ⟨x, hx⟩).val := hpq3'
  let st : ∀ i : P.μ, (P.κ → P.κ) × (P.κ → P.κ) := fun i => K.ch _ (pos_ex K P Da Ra hDa hRa ψ ψ' ψψ ψ'ψ i)
  have hst : ∀ i, PermExt (Da i) (Ra i) (ψ i) (st i) := fun i => K.ch_spec _ (pos_ex K P Da Ra hDa hRa ψ ψ' ψψ ψ'ψ i)
  let F : Atom P → Atom P := fun a => (p a.1, (st a.1).1 a.2)
  let G : Atom P → Atom P := fun a => (q a.1, (st (q a.1)).2 a.2)
  have FG : ∀ a, F (G a) = a := fun a => by
    show (p (q a.1), (st (q a.1)).1 ((st (q a.1)).2 a.2)) = a
    rw [hpq1 a.1, (hst (q a.1)).1 a.2]
  have GF : ∀ a, G (F a) = a := fun a => by
    show (q (p a.1), (st (q (p a.1))).2 ((st a.1).1 a.2)) = a
    rw [hpq2 a.1, (hst a.1).2.1 a.2]
  -- litters go exactly to litters
  have litG : ∀ i a, litter P i (G a) ↔ litter P (p i) a := fun i a =>
    ⟨fun h => by
      have h' : q a.1 = i := h
      show a.1 = p i
      rw [← h', hpq1 a.1],
     fun h => by
      have h' : a.1 = p i := h
      show q a.1 = i
      rw [h', hpq2 i]⟩
  have litF : ∀ i a, litter P i (F a) ↔ litter P (q i) a := fun i a =>
    ⟨fun h => by
      have h' : p a.1 = i := h
      show a.1 = q i
      rw [← h', hpq2 a.1],
     fun h => by
      have h' : a.1 = q i := h
      show p a.1 = i
      rw [h', hpq1 i]⟩
  have nearG : ∀ S, NearLitter P S → NearLitter P (img P G S) := fun S ⟨i, hi⟩ =>
    ⟨p i, small_of_inj P (fun x => (⟨G x.val, x.property.elim
        (fun h => Or.inl ⟨h.1, fun l => h.2 ((litG i x.val).1 l)⟩)
        (fun h => Or.inr ⟨(litG i x.val).2 h.1, h.2⟩)⟩ : SymDiff P S (litter P i)))
      (fun x y eq => Subtype.ext (by
        have e1 : G x.val = G y.val := congrArg Subtype.val eq
        have e2 := congrArg F e1
        rw [FG, FG] at e2
        exact e2)) hi⟩
  have nearF : ∀ S, NearLitter P S → NearLitter P (img P F S) := fun S ⟨i, hi⟩ =>
    ⟨q i, small_of_inj P (fun x => (⟨F x.val, x.property.elim
        (fun h => Or.inl ⟨h.1, fun l => h.2 ((litF i x.val).1 l)⟩)
        (fun h => Or.inr ⟨(litF i x.val).2 h.1, h.2⟩)⟩ : SymDiff P S (litter P i)))
      (fun x y eq => Subtype.ext (by
        have e1 : F x.val = F y.val := congrArg Subtype.val eq
        have e2 := congrArg G e1
        rw [GF, GF] at e2
        exact e2)) hi⟩
  refine ⟨⟨F, G, FG, GF, nearG, nearF⟩, fun i hi k hk => ?_, p, litG⟩
  show (p i, (st i).1 k) = _
  rw [hpq3 i hi, (hst i).2.2 k hk]

end NFF

end Found

#print axioms Found.NFF.lit_ex
#print axioms Found.NFF.pos_ex
#print axioms Found.NFF.free_base
