/-
  T210 slice L4c. found/Schanuel3 — the converse line, sheaves → nominal
  sets: a functor on finite atom sets with extensions along inclusions and
  a permutation action that is local (depends only on π restricted to S)
  is glued, as a colimit setoid (no quotient), into a nominal set; and for
  a nominal set with chosen supports the presheaf S ↦ X_S glues back to the
  original set (setoid iso, compatible with the action).

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.Schanuel
import found.Core

namespace Found

namespace Nom

theorem sub_refl (S : List Nat) : Sub' S S := fun _ m => m
theorem sub_trans {S T U : List Nat} (h1 : Sub' S T) (h2 : Sub' T U) : Sub' S U := fun a m => h2 a (h1 a m)

theorem mem_image_inv (π : Perm) {a : Nat} : (S : List Nat) → a ∈ image π S → ∃ b, b ∈ S ∧ a = π.f b
  | [], m => nomatch m
  | b :: S, m => by
    cases m with
    | head => exact ⟨b, .head _, rfl⟩
    | tail _ m' => exact match mem_image_inv π S m' with | ⟨c, hc, e⟩ => ⟨c, .tail _ hc, e⟩

theorem image_mono (π : Perm) {S T : List Nat} (h : Sub' S T) : Sub' (image π S) (image π T) := fun _ m =>
  match mem_image_inv π S m with
  | ⟨b, hb, e⟩ => e ▸ mem_image π T (h b hb)

theorem image_fixed {π : Perm} {S : List Nat} (hf : Fixes π S) : Sub' (image π S) S := fun _ m =>
  match mem_image_inv π S m with
  | ⟨b, hb, e⟩ => by rw [e, hf b hb]; exact hb

/-- a presheaf on finite atom sets with a local permutation action -/
structure Fam where
  F : List Nat → Type
  ext : {S T : List Nat} → Sub' S T → F S → F T
  ext_id : ∀ {S} (h : Sub' S S) x, ext h x = x
  ext_comp : ∀ {S T U} (h1 : Sub' S T) (h2 : Sub' T U) x, ext h2 (ext h1 x) = ext (sub_trans h1 h2) x
  act : (π : Perm) → (S : List Nat) → F S → F (image π S)
  act_ext : ∀ π {S T} (h : Sub' S T) x, act π T (ext h x) = ext (image_mono π h) (act π S x)
  loc : ∀ π S x (hf : Fixes π S), ext (image_fixed hf) (act π S x) = x

/-- gluing: the colimit setoid Σ S, F S -/
def glue (A : Fam) : Setd.{0} where
  car := (S : List Nat) × A.F S
  eqv p q := ∃ U, ∃ (h1 : Sub' p.1 U) (h2 : Sub' q.1 U), A.ext h1 p.2 = A.ext h2 q.2
  refl p := ⟨p.1, sub_refl _, sub_refl _, rfl⟩
  symm := fun ⟨U, h1, h2, e⟩ => ⟨U, h2, h1, e.symm⟩
  trans := fun {p q r} ⟨U, h1, h2, e⟩ ⟨U', k1, k2, e'⟩ => by
    refine ⟨U ++ U', sub_trans h1 (fun a m => Prp.mem_app_l m), sub_trans k2 (fun a m => Prp.mem_app_r U m), ?_⟩
    have l1 : Sub' U (U ++ U') := fun a m => Prp.mem_app_l m
    have l2 : Sub' U' (U ++ U') := fun a m => Prp.mem_app_r U m
    calc A.ext _ p.2 = A.ext l1 (A.ext h1 p.2) := (A.ext_comp h1 l1 p.2).symm
      _ = A.ext l1 (A.ext h2 q.2) := by rw [e]
      _ = A.ext (sub_trans h2 l1) q.2 := A.ext_comp h2 l1 q.2
      _ = A.ext (sub_trans k1 l2) q.2 := rfl
      _ = A.ext l2 (A.ext k1 q.2) := (A.ext_comp k1 l2 q.2).symm
      _ = A.ext l2 (A.ext k2 r.2) := by rw [e']
      _ = A.ext _ r.2 := A.ext_comp k2 l2 r.2

def gact (A : Fam) (π : Perm) (p : (glue A).car) : (glue A).car := ⟨image π p.1, A.act π p.1 p.2⟩

/-- the action respects gluing -/
theorem gact_resp (A : Fam) (π : Perm) {p q : (glue A).car} (h : (glue A).eqv p q) :
    (glue A).eqv (gact A π p) (gact A π q) :=
  match h with
  | ⟨U, h1, h2, e⟩ => ⟨image π U, image_mono π h1, image_mono π h2, by
      show A.ext _ (A.act π p.1 p.2) = A.ext _ (A.act π q.1 q.2)
      rw [← A.act_ext π h1, ← A.act_ext π h2, e]⟩

/-- every glued element is supported by its stage: the colimit is nominal -/
theorem glue_nominal (A : Fam) (p : (glue A).car) (π : Perm) (hf : Fixes π p.1) :
    (glue A).eqv (gact A π p) p :=
  ⟨p.1, image_fixed hf, sub_refl _, by
    show A.ext _ (A.act π p.1 p.2) = A.ext _ p.2
    rw [A.loc π p.1 p.2 hf, A.ext_id]⟩

/-! ## round trip: nominal set → presheaf S ↦ X_S → glue ≅ the set -/

theorem subtype_eq {α : Type} {P : α → Prop} {a b : {x : α // P x}} (h : a.val = b.val) : a = b := by
  cases a with
  | mk v hv => cases b with
    | mk w hw =>
      cases h
      rfl

def ofNSet (N : NSet) (hc : ActComp N) : Fam where
  F S := {x : N.X // XS N S x}
  ext h x := ⟨x.val, XS_mono N h x.val x.property⟩
  ext_id _ _ := rfl
  ext_comp _ _ _ := rfl
  act π S x := ⟨N.act π x.val, equivariant N hc π S x.val x.property⟩
  act_ext := fun _ {_ _} _ _ => rfl

  loc π _ x hf := subtype_eq (x.property π hf)

def discS (X : Type) : Setd.{0} := ⟨X, Eq, fun _ => rfl, fun h => h.symm, fun h k => h.trans k⟩

/-- the round trip: with chosen supports, gluing X_S gives back X (as setoids),
  and the identification commutes with the action -/
theorem roundtrip (N : NSet) (hc : ActComp N) (supp : ∀ x : N.X, {S : List Nat // XS N S x}) :
    Core.Iso' (glue (ofNSet N hc)) (discS N.X) ∧
      ∀ π (p : (glue (ofNSet N hc)).car), (gact (ofNSet N hc) π p).2.val = N.act π p.2.val :=
  ⟨⟨⟨fun p => p.2.val, fun {p q} h => match h with
      | ⟨_, _, _, e⟩ => congrArg Subtype.val e⟩,
    ⟨fun x => ⟨(supp x).val, ⟨x, (supp x).property⟩⟩, fun {x y} e => by cases e; exact (glue _).refl _⟩,
    fun p => ⟨(supp p.2.val).val ++ p.1, fun _ m => Prp.mem_app_l m, fun _ m => Prp.mem_app_r _ m,
      subtype_eq rfl⟩,
    fun _ => rfl⟩,
   fun _ _ => rfl⟩

end Nom

end Found

#print axioms Found.Nom.glue
#print axioms Found.Nom.gact_resp
#print axioms Found.Nom.glue_nominal
#print axioms Found.Nom.roundtrip
#print axioms Found.Nom.sub_refl
#print axioms Found.Nom.sub_trans
#print axioms Found.Nom.mem_image_inv
#print axioms Found.Nom.image_mono
#print axioms Found.Nom.image_fixed
#print axioms Found.Nom.subtype_eq
