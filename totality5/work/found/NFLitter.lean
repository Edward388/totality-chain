/-
  T106 (b), slice N4c(iii). found/NFLitter — in the classical point, the
  action of base permutations on litters (con-nf):
  * two distinct litters are not near each other (their symmetric
    difference contains a copy of κ), so a set near a litter is near
    exactly one litter;
  * every base permutation π induces a map on litters π̂ with
    π[L_i] near L_{π̂ i}; π̂ respects identity and products, and π̂ of the
    inverse is a two-sided inverse: π̂ is a permutation of μ;
  * the coherence of allowable permutations (found/NFStruct), stated up to
    near-ness, holds exactly on litter indices: π̂_γ (fuzz t) = fuzz (π_β • t).

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.NFStruct

namespace Found

namespace NFL

open CP WO Card NFP NFPO NFB NFS

variable (K : Classical') {P : ParamsO}

include K in
/-- distinct litters are not near: near litters are equal -/
theorem litter_near_eq (i j : P.μ) (h : Small P (SymDiff P (litter P i) (litter P j))) : i = j :=
  dne K _ (fun ne => h.2 ⟨fun k => ⟨(i, k), Or.inl ⟨rfl, fun e => ne e⟩⟩, fun k l e => by
    have e' := congrArg Subtype.val e
    have e2 : ((i, k) : Atom P).2 = ((i, l) : Atom P).2 := congrArg Prod.snd e'
    exact e2⟩)

include K in
/-- a set is near at most one litter -/
theorem near_unique (S : Atom P → Prop) (i j : P.μ) (hi : NearTo P S i) (hj : NearTo P S j) : i = j :=
  litter_near_eq K i j (trans_small K P _ _ _ (symm_small P _ _ hi) hj)

include K in
theorem near_ex (π : BPerm P) (i : P.μ) : ∃ j, NearTo P (img P π.g (litter P i)) j :=
  π.near _ (⟨i, small_empty K P _ (symm_self_empty P _)⟩ : NearLitter P (litter P i))

/-- the induced action on litters -/
def lmap (π : BPerm P) (i : P.μ) : P.μ := K.ch (fun j => NearTo P (img P π.g (litter P i)) j) (near_ex K π i)

theorem lmap_spec (π : BPerm P) (i : P.μ) : NearTo P (img P π.g (litter P i)) (lmap K π i) :=
  K.ch_spec (fun j => NearTo P (img P π.g (litter P i)) j) (near_ex K π i)

/-- characterisation: π̂ i is the unique litter near π[L_i] -/
theorem lmap_eq (π : BPerm P) (i j : P.μ) (h : NearTo P (img P π.g (litter P i)) j) : lmap K π i = j :=
  near_unique K _ _ _ (lmap_spec K π i) h

theorem lmap_one (i : P.μ) : lmap K (BPerm.one P) i = i :=
  lmap_eq K _ i i (small_empty K P _ (symm_self_empty P _))

theorem lmap_mul (π ρ : BPerm P) (i : P.μ) : lmap K (BPerm.mul P π ρ) i = lmap K ρ (lmap K π i) :=
  lmap_eq K _ i _ (trans_small K P _ _ _ (img_small P ρ _ _ (lmap_spec K π i)) (lmap_spec K ρ (lmap K π i)))

/-- pointwise equal base permutations induce the same litter map -/
theorem lmap_congr (π ρ : BPerm P) (h : ∀ a, π.g a = ρ.g a) (i : P.μ) : lmap K π i = lmap K ρ i :=
  lmap_eq K π i _ (congr_small P _ _ _ (fun a => by
    show litter P i (ρ.g a) ↔ litter P i (π.g a)
    rw [h a]) (lmap_spec K ρ i))

theorem lmap_inv_left (π : BPerm P) (i : P.μ) : lmap K (BPerm.inv P π) (lmap K π i) = i := by
  rw [← lmap_mul]
  exact (lmap_congr K _ _ (fun a => π.gf a) i).trans (lmap_one K i)

theorem lmap_inv_right (π : BPerm P) (i : P.μ) : lmap K π (lmap K (BPerm.inv P π) i) = i := by
  rw [← lmap_mul]
  exact (lmap_congr K _ _ (fun a => π.fg a) i).trans (lmap_one K i)

/-- the near coherence of allowable permutations is exact on litter indices -/
theorem coherence_exact {α : P.Λ} (L : ∀ β, P.ltΛ β α → Lower P β) (π : StrPerm P α) (hπ : Allowable L π)
    (β : P.Λ) (hβ : P.ltΛ β α) (γ : P.Λ) (hγ : P.ltΛ γ α) (ne : β ≠ γ) (t : (L β hβ).T) :
    lmap K (atLit π hγ) ((L β hβ).fuzz t) = (L β hβ).fuzz ((L β hβ).act (deriv P π hβ) t) :=
  lmap_eq K _ _ _ (hπ.2 β hβ γ hγ ne t)

end NFL

end Found

#print axioms Found.NFL.litter_near_eq
#print axioms Found.NFL.near_unique
#print axioms Found.NFL.lmap_spec
#print axioms Found.NFL.lmap_one
#print axioms Found.NFL.lmap_mul
#print axioms Found.NFL.lmap_congr
#print axioms Found.NFL.lmap_inv_left
#print axioms Found.NFL.lmap_inv_right
#print axioms Found.NFL.coherence_exact
#print axioms Found.NFL.near_ex
#print axioms Found.NFL.lmap_eq
