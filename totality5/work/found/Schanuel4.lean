/-
  T210 slice L4d. found/Schanuel4 — the other round trip, sheaves →
  nominal sets → sheaves: for a presheaf with local action (found/Schanuel3)
  satisfying the atomic sheaf condition
  * mono: the extension maps F S → F T are injective;
  * descent: an element of F T whose glued class is fixed by every
    permutation fixing S ⊆ T comes from F S;
  the value F S is isomorphic (as setoids, compatibly with the action) to
  the elements of the glued nominal set supported by S.  The presheaves
  S ↦ X_S of nominal sets satisfy both conditions, so the two round trips
  close the line nominal sets = Schanuel topos.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.Schanuel3

namespace Found

namespace Nom

/-- the atomic sheaf condition (descent given as data) -/
structure Sheaf (A : Fam) where
  mono : ∀ {S T} (h : Sub' S T) (x y : A.F S), A.ext h x = A.ext h y → x = y
  desc : ∀ {S T} (_ : Sub' S T) (z : A.F T),
    (∀ π, Fixes π S → (glue A).eqv (gact A π ⟨T, z⟩) ⟨T, z⟩) → {x : A.F S // (glue A).eqv ⟨S, x⟩ ⟨T, z⟩}

/-- glued elements supported by S -/
def SuppG (A : Fam) (S : List Nat) (p : (glue A).car) : Prop :=
  ∀ π, Fixes π S → (glue A).eqv (gact A π p) p

def suppSet (A : Fam) (S : List Nat) : Setd.{0} where
  car := {p : (glue A).car // SuppG A S p}
  eqv p q := (glue A).eqv p.val q.val
  refl p := (glue A).refl p.val
  symm h := (glue A).symm h
  trans h k := (glue A).trans h k

def discF (A : Fam) (S : List Nat) : Setd.{0} := ⟨A.F S, Eq, fun _ => rfl, fun h => h.symm, fun h k => h.trans k⟩

theorem stage_supp (A : Fam) (S : List Nat) (x : A.F S) : SuppG A S ⟨S, x⟩ := fun π hf => glue_nominal A ⟨S, x⟩ π hf

/-- injectivity of F S → glue, from mono -/
theorem glue_inj (A : Fam) (hs : Sheaf A) (S : List Nat) (x y : A.F S) (h : (glue A).eqv ⟨S, x⟩ ⟨S, y⟩) : x = y :=
  match h with
  | ⟨_, h1, _, e⟩ => hs.mono h1 x y e

/-- an element supported by S, moved to the stage S ++ T, is still supported by S -/
theorem supp_move (A : Fam) (S : List Nat) (p : (glue A).car) (hp : SuppG A S p) :
    let h : Sub' p.1 (S ++ p.1) := fun _ m => Prp.mem_app_r S m
    SuppG A S ⟨S ++ p.1, A.ext h p.2⟩ ∧ (glue A).eqv ⟨S ++ p.1, A.ext h p.2⟩ p := by
  intro h
  have e : (glue A).eqv ⟨S ++ p.1, A.ext h p.2⟩ p :=
    ⟨S ++ p.1, sub_refl _, h, by rw [A.ext_id]⟩
  exact ⟨fun π hf => (glue A).trans (gact_resp A π e) ((glue A).trans (hp π hf) ((glue A).symm e)), e⟩

/-- descent of a supported glued element to the stage S -/
def descend (A : Fam) (hs : Sheaf A) (S : List Nat) (p : (suppSet A S).car) : A.F S :=
  (hs.desc (fun _ m => Prp.mem_app_l m) _ (supp_move A S p.val p.property).1).val

theorem descend_spec (A : Fam) (hs : Sheaf A) (S : List Nat) (p : (suppSet A S).car) :
    (glue A).eqv ⟨S, descend A hs S p⟩ p.val :=
  (glue A).trans (hs.desc (fun _ m => Prp.mem_app_l m) _ (supp_move A S p.val p.property).1).property
    (supp_move A S p.val p.property).2

/-- the round trip sheaf → nominal set → sheaf: F S ≅ (elements of the glue supported by S),
  compatibly with the action -/
theorem roundtrip2 (A : Fam) (hs : Sheaf A) (S : List Nat) :
    Core.Iso' (discF A S) (suppSet A S) ∧
      ∀ π (x : A.F S), (gact A π ⟨S, x⟩) = ⟨image π S, A.act π S x⟩ :=
  ⟨⟨⟨fun x => ⟨⟨S, x⟩, stage_supp A S x⟩, fun {x y} e => by cases e; exact (glue A).refl _⟩,
    ⟨descend A hs S, fun {p q} e => glue_inj A hs S _ _
      ((glue A).trans (descend_spec A hs S p) ((glue A).trans e ((glue A).symm (descend_spec A hs S q))))⟩,
    fun x => glue_inj A hs S _ _ (descend_spec A hs S ⟨⟨S, x⟩, stage_supp A S x⟩),
    fun p => descend_spec A hs S p⟩,
   fun _ _ => rfl⟩

/-- the presheaves S ↦ X_S of nominal sets are sheaves -/
def ofNSet_sheaf (N : NSet) (hc : ActComp N) : Sheaf (ofNSet N hc) where
  mono _ x y e := subtype_eq (by have e' := congrArg Subtype.val e; exact e')
  desc {S T} _ z hz := ⟨⟨z.val, fun π hf => match hz π hf with
      | ⟨_, _, _, e⟩ => congrArg Subtype.val e⟩, ⟨S ++ T, fun _ m => Prp.mem_app_l m, fun _ m => Prp.mem_app_r S m, subtype_eq rfl⟩⟩

end Nom

end Found

#print axioms Found.Nom.stage_supp
#print axioms Found.Nom.glue_inj
#print axioms Found.Nom.supp_move
#print axioms Found.Nom.descend_spec
#print axioms Found.Nom.roundtrip2
#print axioms Found.Nom.ofNSet_sheaf
