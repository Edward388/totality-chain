/-
  T106 (b), slice N4a. found/NFBase — the base type of the tangled-type
  construction (con-nf), over a parameter value P (found/NFParamsO), in the
  classical point:
  * atoms = μ × κ, the litter L_i = {(i, k) | k : κ};
  * small = strictly smaller than κ; small sets are closed under binary
    unions (κ regular and linearly well-ordered);
  * near-litters: sets whose symmetric difference with some litter is small;
  * base permutations: bijections of atoms (inverse given) mapping
    near-litters to near-litters both ways; they form a group (identity,
    composition, inverse), with the laws holding pointwise.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.NFParamsO

namespace Found

namespace NFB

open CP WO Card NFP NFPO

variable (K : Classical') (P : ParamsO)

theorem irrefl_wf {α : Type} {r : α → α → Prop} (w : WellFounded r) (x : α) : ¬ r x x := fun h => by
  have := w.apply x
  induction this with
  | intro y _ ih => exact ih y h h

theorem asymm_wf {α : Type} {r : α → α → Prop} (w : WellFounded r) (x y : α) (h : r x y) : ¬ r y x := fun h' => by
  have := w.apply x
  induction this generalizing y with
  | intro z _ ih => exact ih y h' z h' h

def Small (A : Type) : Prop := Smaller A P.κ

include K in
/-- the union of two small sets is small -/
theorem small_sum (A B : Type) (hA : Small P A) (hB : Small P B) : Small P (A ⊕ B) := by
  have no : ¬ ∃ g : P.κ → A ⊕ B, Inj g := fun ⟨g, hg⟩ => by
    let SA : P.κ → Prop := fun x => ∃ a, g x = .inl a
    let SB : P.κ → Prop := fun x => ∃ b, g x = .inr b
    have sA : Smaller {x // SA x} P.κ := ⟨⟨fun x => x.val, fun x y e => Subtype.ext e⟩, fun ⟨f, hf⟩ =>
      hA.2 ⟨fun k => K.ch (fun a => g (f k).val = .inl a) (f k).property, fun k l e => hf _ _ (Subtype.ext (hg _ _ (by
        have h1 := K.ch_spec (fun a => g (f k).val = .inl a) (f k).property
        have h2 := K.ch_spec (fun a => g (f l).val = .inl a) (f l).property
        have e' : K.ch (fun a => g (f k).val = .inl a) (f k).property = K.ch (fun a => g (f l).val = .inl a) (f l).property := e
        rw [e'] at h1
        exact h1.trans h2.symm)))⟩⟩
    have sB : Smaller {x // SB x} P.κ := ⟨⟨fun x => x.val, fun x y e => Subtype.ext e⟩, fun ⟨f, hf⟩ =>
      hB.2 ⟨fun k => K.ch (fun b => g (f k).val = .inr b) (f k).property, fun k l e => hf _ _ (Subtype.ext (hg _ _ (by
        have h1 := K.ch_spec (fun b => g (f k).val = .inr b) (f k).property
        have h2 := K.ch_spec (fun b => g (f l).val = .inr b) (f l).property
        have e' : K.ch (fun b => g (f k).val = .inr b) (f k).property = K.ch (fun b => g (f l).val = .inr b) (f l).property := e
        rw [e'] at h1
        exact h1.trans h2.symm)))⟩⟩
    obtain ⟨bA, hbA⟩ := P.κ_regular SA sA
    obtain ⟨bB, hbB⟩ := P.κ_regular SB sB
    have side : ∀ x, P.ltκ x bA ∨ P.ltκ x bB := fun x => by
      cases hgx : g x with
      | inl a => exact Or.inl (hbA x ⟨a, hgx⟩)
      | inr b => exact Or.inr (hbB x ⟨b, hgx⟩)
    rcases P.linκ bA bB with h | h | h
    · exact (side bB).elim (fun h' => asymm_wf P.wfκ _ _ h h') (fun h' => irrefl_wf P.wfκ _ h')
    · subst h
      exact (side bA).elim (fun h' => irrefl_wf P.wfκ _ h') (fun h' => irrefl_wf P.wfκ _ h')
    · exact (side bA).elim (fun h' => irrefl_wf P.wfκ _ h') (fun h' => asymm_wf P.wfκ _ _ h h')
  exact (comparable K (α := A ⊕ B) (β := P.κ)).elim (fun h => ⟨h, no⟩) (fun h => (no h).elim)

/-! ## atoms, litters, near-litters -/

abbrev Atom : Type := P.μ × P.κ

def litter (i : P.μ) (a : Atom P) : Prop := a.1 = i

/-- the symmetric difference of two sets of atoms -/
def SymDiff (S T : Atom P → Prop) : Type := {a : Atom P // (S a ∧ ¬ T a) ∨ (T a ∧ ¬ S a)}

def NearLitter (S : Atom P → Prop) : Prop := ∃ i, Small P (SymDiff P S (litter P i))

include K in
theorem kappa_ne : ∃ _ : P.κ, True :=
  dne K _ (fun hn => P.Λ_small.2 ⟨fun x => (hn ⟨x, trivial⟩).elim, fun x _ _ => (hn ⟨x, trivial⟩).elim⟩)

include K in
/-- the empty type is small -/
theorem small_empty (E : Type) (hE : E → False) : Small P E :=
  ⟨⟨fun e => (hE e).elim, fun e _ _ => (hE e).elim⟩, fun ⟨g, _⟩ => match kappa_ne K P with
    | ⟨k, _⟩ => hE (g k)⟩

theorem symm_self_empty (S : Atom P → Prop) (a : SymDiff P S S) : False :=
  a.property.elim (fun h => h.2 h.1) (fun h => h.2 h.1)

include K in
theorem litter_near (i : P.μ) : NearLitter P (litter P i) :=
  ⟨i, small_empty K P _ (symm_self_empty P _)⟩

/-! ## base permutations -/

/-- the image of a set under a bijection with inverse g -/
def img (g : Atom P → Atom P) (S : Atom P → Prop) : Atom P → Prop := fun a => S (g a)

structure BPerm where
  f : Atom P → Atom P
  g : Atom P → Atom P
  fg : ∀ a, f (g a) = a
  gf : ∀ a, g (f a) = a
  near : ∀ S, NearLitter P S → NearLitter P (img P g S)
  near_inv : ∀ S, NearLitter P S → NearLitter P (img P f S)

def BPerm.one : BPerm P := ⟨id, id, fun _ => rfl, fun _ => rfl, fun _ h => h, fun _ h => h⟩

def BPerm.mul (π ρ : BPerm P) : BPerm P where
  f a := ρ.f (π.f a)
  g a := π.g (ρ.g a)
  fg a := by
    show ρ.f (π.f (π.g (ρ.g a))) = a
    rw [π.fg, ρ.fg]
  gf a := by
    show π.g (ρ.g (ρ.f (π.f a))) = a
    rw [ρ.gf, π.gf]
  near S h := ρ.near _ (π.near S h)
  near_inv S h := π.near_inv _ (ρ.near_inv S h)

def BPerm.inv (π : BPerm P) : BPerm P := ⟨π.g, π.f, π.gf, π.fg, π.near_inv, π.near⟩

/-- pointwise equality of base permutations -/
def BEq (π ρ : BPerm P) : Prop := ∀ a, π.f a = ρ.f a

theorem mul_assoc (π ρ σ : BPerm P) : BEq P (BPerm.mul P (BPerm.mul P π ρ) σ) (BPerm.mul P π (BPerm.mul P ρ σ)) :=
  fun _ => rfl
theorem one_mul (π : BPerm P) : BEq P (BPerm.mul P (BPerm.one P) π) π := fun _ => rfl
theorem mul_one (π : BPerm P) : BEq P (BPerm.mul P π (BPerm.one P)) π := fun _ => rfl
theorem mul_inv (π : BPerm P) : BEq P (BPerm.mul P π (BPerm.inv P π)) (BPerm.one P) := fun a => π.gf a
theorem inv_mul (π : BPerm P) : BEq P (BPerm.mul P (BPerm.inv P π) π) (BPerm.one P) := fun a => π.fg a

/-- base permutations act on near-litters -/
theorem act_near (π : BPerm P) (S : Atom P → Prop) (h : NearLitter P S) : NearLitter P (img P π.g S) :=
  π.near S h

theorem img_mem (π : BPerm P) (S : Atom P → Prop) (a : Atom P) : img P π.g S (π.f a) ↔ S a := by
  show S (π.g (π.f a)) ↔ S a
  rw [π.gf]

end NFB

end Found

#print axioms Found.NFB.small_sum
#print axioms Found.NFB.kappa_ne
#print axioms Found.NFB.small_empty
#print axioms Found.NFB.litter_near
#print axioms Found.NFB.BPerm.mul
#print axioms Found.NFB.mul_assoc
#print axioms Found.NFB.mul_inv
#print axioms Found.NFB.inv_mul
#print axioms Found.NFB.act_near
#print axioms Found.NFB.img_mem
#print axioms Found.NFB.irrefl_wf
#print axioms Found.NFB.asymm_wf
#print axioms Found.NFB.symm_self_empty
#print axioms Found.NFB.one_mul
#print axioms Found.NFB.mul_one
