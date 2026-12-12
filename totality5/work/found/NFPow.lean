/-
  T106 (b), slice N4d(x). found/NFPow — in the classical point, power sets
  of small types are coded into μ (the coding part of the orbit bound,
  found/NFOrbit):
  * a type injecting into a segment {x < m} of μ has its power set coded
    into μ, injectively up to ↔ (strong limit);
  * every small type (< κ) injects into some segment of μ (κ < μ, and
    cof μ ≥ κ bounds the image);
  * hence the power set of every small type is coded into μ.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.NFCount

namespace Found

namespace NFPw

open CP WO Card NFP NFPO NFB NFS NFC

variable (K : Classical') (P : ParamsO)

/-- power sets of types below a segment of μ are coded into μ -/
theorem pow_seg (R : Type) (m : P.μ) (f : R → {x // P.ltμ x m}) (hf : Inj f) :
    ∃ c : (R → Prop) → P.μ, ∀ Q Q', c Q = c Q' → ∀ r, Q r ↔ Q' r :=
  match seg_code P m with
  | ⟨g, hg⟩ => ⟨fun Q => g (fun s => ∃ r, f r = s ∧ Q r), fun _ _ e r =>
      ⟨fun hq => match (hg _ _ e (f r)).1 ⟨r, rfl, hq⟩ with
        | ⟨_, hr', hq'⟩ => (hf _ _ hr') ▸ hq',
       fun hq => match (hg _ _ e (f r)).2 ⟨r, rfl, hq⟩ with
        | ⟨_, hr', hq'⟩ => (hf _ _ hr') ▸ hq'⟩⟩

include K in
/-- every small type lies below a segment of μ -/
theorem small_seg (R : Type) (hR : Small P R) : ∃ m, ∃ f : R → {x // P.ltμ x m}, Inj f :=
  match hR.1, P.κ_lt_μ.1 with
  | ⟨a, ha⟩, ⟨b, hb⟩ =>
    let i : R → P.μ := fun r => b (a r)
    have hi : Inj i := fun r r' e => ha _ _ (hb _ _ e)
    let S : P.μ → Prop := fun x => ∃ r, i r = x
    have sS : Smaller {x // S x} P.κ := ⟨⟨fun x => a (K.ch (fun r => i r = x.val) x.property), fun x y e => by
        have e1 := ha _ _ e
        have hx := K.ch_spec (fun r => i r = x.val) x.property
        have hy := K.ch_spec (fun r => i r = y.val) y.property
        rw [e1] at hx
        exact Subtype.ext (hx.symm.trans hy)⟩,
      fun ⟨k, hk⟩ => hR.2 ⟨fun z => K.ch (fun r => i r = (k z).val) (k z).property, fun z w e => hk _ _ (Subtype.ext (by
        have hz := K.ch_spec (fun r => i r = (k z).val) (k z).property
        have hw := K.ch_spec (fun r => i r = (k w).val) (k w).property
        have e' : K.ch (fun r => i r = (k z).val) (k z).property = K.ch (fun r => i r = (k w).val) (k w).property := e
        rw [e'] at hz
        exact hz.symm.trans hw))⟩⟩
    match P.μ_cof S sS with
    | ⟨m, hm⟩ => ⟨m, fun r => ⟨i r, hm _ ⟨r, rfl⟩⟩, fun r r' e => hi _ _ (congrArg Subtype.val e)⟩

include K in
/-- power sets of small types are coded into μ -/
theorem pow_small (R : Type) (hR : Small P R) : ∃ c : (R → Prop) → P.μ, ∀ Q Q', c Q = c Q' → ∀ r, Q r ↔ Q' r :=
  match small_seg K P R hR with
  | ⟨m, f, hf⟩ => pow_seg P R m f hf

end NFPw

end Found

#print axioms Found.NFPw.pow_seg
#print axioms Found.NFPw.small_seg
#print axioms Found.NFPw.pow_small
