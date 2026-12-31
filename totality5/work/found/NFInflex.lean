/-
  T106 (b), slice N4d(vi). found/NFInflex — in the classical point, freedom
  of action on inflexible litters (con-nf): given lower levels i with
  tangles T_i (an equivalence as equality), jointly injective f-maps
  fz_i : T_i → μ (different levels have disjoint images), and permutations
  r_i of every T_i (up to the equivalence), the litter map
      fz_i t ↦ fz_i (r_i t)  on the inflexible litters, identity on the
      flexible ones (not in any image)
  is a permutation of μ, and a base permutation realises it exactly
  (litters to litters); hence its induced litter map π̂ satisfies the
  coherence π̂ (fz_i t) = fz_i (r_i t) required of allowable permutations.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.NFLitter

namespace Found

namespace NFI

open CP WO Card NFP NFPO NFB NFS NFL

variable (K : Classical') {P : ParamsO}

/-- every permutation of μ gives a base permutation moving litters exactly -/
def ofLit (p q : P.μ → P.μ) (pq : ∀ i, p (q i) = i) (qp : ∀ i, q (p i) = i) : BPerm P where
  f a := (p a.1, a.2)
  g a := (q a.1, a.2)
  fg a := by
    show (p (q a.1), a.2) = a
    rw [pq]
  gf a := by
    show (q (p a.1), a.2) = a
    rw [qp]
  near S := fun ⟨i, hi⟩ => ⟨p i, small_of_inj P (fun x => (⟨(q x.val.1, x.val.2), x.property.elim
      (fun h => Or.inl ⟨h.1, fun l => h.2 (show x.val.1 = p i from
        (pq x.val.1).symm.trans (congrArg p (show q x.val.1 = i from l)))⟩)
      (fun h => Or.inr ⟨show q x.val.1 = i from
        (congrArg q (show x.val.1 = p i from h.1)).trans (qp i), h.2⟩)⟩ : SymDiff P S (litter P i)))
    (fun x y eq => Subtype.ext (by
      have e1 : ((q x.val.1, x.val.2) : Atom P) = (q y.val.1, y.val.2) := congrArg Subtype.val eq
      have e2 := congrArg (fun a : Atom P => (p a.1, a.2)) e1
      show x.val = y.val
      have ex : (p (q x.val.1), x.val.2) = x.val := by rw [pq]
      have ey : (p (q y.val.1), y.val.2) = y.val := by rw [pq]
      exact ex.symm.trans (e2.trans ey))) hi⟩
  near_inv S := fun ⟨i, hi⟩ => ⟨q i, small_of_inj P (fun x => (⟨(p x.val.1, x.val.2), x.property.elim
      (fun h => Or.inl ⟨h.1, fun l => h.2 (show x.val.1 = q i from
        (qp x.val.1).symm.trans (congrArg q (show p x.val.1 = i from l)))⟩)
      (fun h => Or.inr ⟨show p x.val.1 = i from
        (congrArg p (show x.val.1 = q i from h.1)).trans (pq i), h.2⟩)⟩ : SymDiff P S (litter P i)))
    (fun x y eq => Subtype.ext (by
      have e1 : ((p x.val.1, x.val.2) : Atom P) = (p y.val.1, y.val.2) := congrArg Subtype.val eq
      have e2 := congrArg (fun a : Atom P => (q a.1, a.2)) e1
      show x.val = y.val
      have ex : (q (p x.val.1), x.val.2) = x.val := by rw [qp]
      have ey : (q (p y.val.1), y.val.2) = y.val := by rw [qp]
      exact ex.symm.trans (e2.trans ey))) hi⟩

/-- its induced litter map is p -/
theorem lmap_ofLit (p q : P.μ → P.μ) (pq : ∀ i, p (q i) = i) (qp : ∀ i, q (p i) = i) (i : P.μ) :
    lmap K (ofLit p q pq qp) i = p i :=
  lmap_eq K _ i _ (congr_small P (litter P (p i)) _ _ (fun a =>
      ⟨fun h => by
        have h' : a.1 = p i := h
        show q a.1 = i
        rw [h', qp],
       fun h => by
        have h' : q a.1 = i := h
        show a.1 = p i
        rw [← h', pq]⟩)
    (small_empty K P _ (symm_self_empty P _)))

section Inflex

variable {I : Type} (T : I → Type) (eqv : ∀ i, T i → T i → Prop)
  (esymm : ∀ i {t t'}, eqv i t t' → eqv i t' t)
  (fz : ∀ i, T i → P.μ) (fz_resp : ∀ i t t', eqv i t t' → fz i t = fz i t')
  (fz_inj : ∀ i t t', fz i t = fz i t' → eqv i t t')
  (fz_disj : ∀ i j t t', fz i t = fz j t' → i = j)
  (r r' : ∀ i, T i → T i) (r_resp : ∀ i t t', eqv i t t' → eqv i (r i t) (r i t'))
  (r'_resp : ∀ i t t', eqv i t t' → eqv i (r' i t) (r' i t'))
  (rr' : ∀ i t, eqv i (r i (r' i t)) t) (r'r : ∀ i t, eqv i (r' i (r i t)) t)

/-- the forced litter map: on images of f-maps, transport by r; identity elsewhere -/
def Spec (s : ∀ i, T i → T i) (i0 j : P.μ) : Prop :=
  (∃ i t, fz i t = i0 ∧ fz i (s i t) = j) ∨ ((¬ ∃ i t, fz i t = i0) ∧ j = i0)

include K in
theorem spec_ex (s : ∀ i, T i → T i) (i0 : P.μ) : ∃ j, Spec T fz s i0 j :=
  (K.lem (∃ i t, fz i t = i0)).elim (fun ⟨i, t, h⟩ => ⟨_, Or.inl ⟨i, t, h, rfl⟩⟩) (fun hn => ⟨i0, Or.inr ⟨hn, rfl⟩⟩)

def lit (s : ∀ i, T i → T i) (i0 : P.μ) : P.μ := K.ch _ (spec_ex K T fz s i0)

include K fz_resp fz_inj fz_disj in
theorem lit_in (s : ∀ i, T i → T i) (s_resp : ∀ i t t', eqv i t t' → eqv i (s i t) (s i t'))
    (i : I) (t : T i) : lit K T fz s (fz i t) = fz i (s i t) :=
  (K.ch_spec _ (spec_ex K T fz s (fz i t))).elim
    (fun ⟨j, u, hu, hj⟩ => by
      have eij := fz_disj _ _ _ _ hu
      subst eij
      exact (show lit K T fz s (fz _ t) = fz _ (s _ u) from hj.symm).trans
        (fz_resp _ _ _ (s_resp _ _ _ (fz_inj _ _ _ hu))))
    (fun ⟨hn, _⟩ => (hn ⟨i, t, rfl⟩).elim)

include K in
theorem lit_out (s : ∀ i, T i → T i) (i0 : P.μ) (hn : ¬ ∃ i t, fz i t = i0) : lit K T fz s i0 = i0 :=
  (K.ch_spec _ (spec_ex K T fz s i0)).elim (fun ⟨i, t, hu, _⟩ => (hn ⟨i, t, hu⟩).elim) (fun ⟨_, h⟩ => h)

include K fz_resp fz_inj fz_disj r_resp r'_resp rr' in
theorem lit_inv_r (i0 : P.μ) : lit K T fz r (lit K T fz r' i0) = i0 :=
  (K.lem (∃ i t, fz i t = i0)).elim
    (fun ⟨i, t, h⟩ => by
      rw [← h, lit_in K T eqv fz fz_resp fz_inj fz_disj r' r'_resp, lit_in K T eqv fz fz_resp fz_inj fz_disj r r_resp]
      exact fz_resp _ _ _ (rr' i t))
    (fun hn => by rw [lit_out K T fz r' i0 hn, lit_out K T fz r i0 hn])

include K fz_resp fz_inj fz_disj r_resp r'_resp r'r in
theorem lit_inv_l (i0 : P.μ) : lit K T fz r' (lit K T fz r i0) = i0 :=
  (K.lem (∃ i t, fz i t = i0)).elim
    (fun ⟨i, t, h⟩ => by
      rw [← h, lit_in K T eqv fz fz_resp fz_inj fz_disj r r_resp, lit_in K T eqv fz fz_resp fz_inj fz_disj r' r'_resp]
      exact fz_resp _ _ _ (r'r i t))
    (fun hn => by rw [lit_out K T fz r i0 hn, lit_out K T fz r' i0 hn])

include K fz_resp fz_inj fz_disj r_resp r'_resp rr' r'r in
/-- freedom of action on inflexible litters: a base permutation with the forced litter map -/
theorem free_inflex : ∃ π : BPerm P, ∀ i t, lmap K π (fz i t) = fz i (r i t) :=
  ⟨ofLit (lit K T fz r) (lit K T fz r')
      (lit_inv_r K T eqv fz fz_resp fz_inj fz_disj r r' r_resp r'_resp rr')
      (lit_inv_l K T eqv fz fz_resp fz_inj fz_disj r r' r_resp r'_resp r'r),
   fun i t => (lmap_ofLit K _ _ _ _ _).trans (lit_in K T eqv fz fz_resp fz_inj fz_disj r r_resp i t)⟩

end Inflex

end NFI

end Found

#print axioms Found.NFI.ofLit
#print axioms Found.NFI.lmap_ofLit
#print axioms Found.NFI.lit_in
#print axioms Found.NFI.lit_inv_r
#print axioms Found.NFI.lit_inv_l
#print axioms Found.NFI.free_inflex
#print axioms Found.NFI.spec_ex
#print axioms Found.NFI.lit_out
