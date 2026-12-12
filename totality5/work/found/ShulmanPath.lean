/-
  T136. found/ShulmanPath — one arrow of the map, as a composite of proved
  stages (each stage is an existing point; only the last step is cited):
    ZFC + universes (T104: U closed under pairing, union, power)
    → classical logic via double negation (T66: Glivenko)
    → model categories (T133: every E-category, e.g. setoids, carries the
      trivial model structure; Ho = C on objects, T135)
    → HoTT model with an interval (T127/OrtonPitts: paths over an interval
      value, e.g. the two-point interval)
    → Shulman 2019 (every ∞-topos models HoTT with univalent universes): cited.
  The theorem below packages the four proved stages into one statement.

  Lean 4 core only, hand-written proofs, no axioms.
  CIC dependence: universe hierarchy, impredicative Prop (the T104 stage).
-/
import found.Grothendieck
import found.DNTrans
import found.Homotopy
import found.OrtonPitts

namespace Found

namespace Shulman

open WF

theorem path :
    -- stage 1: universe closure in V
    (∀ x y : V.{1}, Mem x Groth.U → Mem y Groth.U → Mem (IZF.pair x y) Groth.U) ∧
    -- stage 2: classical provability = intuitionistic provability of ¬¬
    (∀ φ : Prp.Form, Prp.CD (fun _ => False) φ ↔ Prp.PD true (fun _ => False) (Prp.N φ)) ∧
    -- stage 3: model structure on setoids, weak equivalences = isomorphisms
    (∃ M : Model.ModelStr SetdCat.{0}, ∀ {a b : SetdCat.{0}.Ob} (f : SetdCat.Hom a b), M.W f ↔ Model.IsIso f) ∧
    -- stage 4: interval paths exist and are reflexive (HoTT side, an interval value)
    (∀ (A : Type) (a : A), (OP.refl' OP.two a).p OP.two.i0 = a) :=
  ⟨Groth.U_pair, Prp.glivenko0, ⟨Model.trivialModel _, fun _ => Iff.rfl⟩, fun _ _ => rfl⟩

end Shulman

end Found

#print axioms Found.Shulman.path
