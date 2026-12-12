/-
  T194. found/GeometricLogic — geometric logic as a point: geometric
  (propositional) formulas use ⊤, ∧ and arbitrary disjunctions ⋁ (no →, ∀);
  their interpretation in a frame (T115) is preserved by frame
  homomorphisms (inverse images of geometric morphisms of locales/toposes).
  Classifying toposes (every geometric theory has one) are the known
  continuation (cited).

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.Locale

namespace Found

namespace Geo

universe u

inductive GF : Type (u + 1) where
  | atom : Nat → GF
  | top : GF
  | and : GF → GF → GF
  | sup : {I : Type u} → (I → GF) → GF

def interp (L : Loc.Frame.{u}) (v : Nat → L.car) : GF.{u} → L.car
  | .atom n => v n
  | .top => L.top
  | .and a b => L.meet (interp L v a) (interp L v b)
  | .sup f => L.sup (fun i => interp L v (f i))

structure FrameHom (L M : Loc.Frame.{u}) where
  h : L.car → M.car
  mono : ∀ {a b}, L.le a b → M.le (h a) (h b)
  top : M.le M.top (h L.top)
  meet : ∀ a b, M.le (M.meet (h a) (h b)) (h (L.meet a b))
  sup : ∀ {I : Type u} (f : I → L.car), M.le (h (L.sup f)) (M.sup (fun i => h (f i)))

/-- geometric formulas are preserved by frame homomorphisms (both inequalities) -/
theorem preserve (L M : Loc.Frame.{u}) (φ : FrameHom L M) (v : Nat → L.car) :
    (g : GF.{u}) → M.le (φ.h (interp L v g)) (interp M (fun n => φ.h (v n)) g) ∧
      M.le (interp M (fun n => φ.h (v n)) g) (φ.h (interp L v g))
  | .atom _ => ⟨M.le_refl _, M.le_refl _⟩
  | .top => ⟨M.le_top _, φ.top⟩
  | .and a b =>
    ⟨M.meet_univ (M.le_trans (φ.mono (L.meet_l _ _)) (preserve L M φ v a).1)
                 (M.le_trans (φ.mono (L.meet_r _ _)) (preserve L M φ v b).1),
     M.le_trans (M.meet_univ (M.le_trans (M.meet_l _ _) (preserve L M φ v a).2)
                             (M.le_trans (M.meet_r _ _) (preserve L M φ v b).2)) (φ.meet _ _)⟩
  | .sup f =>
    ⟨M.le_trans (φ.sup _) (M.sup_least _ _ (fun i =>
        M.le_trans (preserve L M φ v (f i)).1 (M.sup_ub (fun j => interp M (fun n => φ.h (v n)) (f j)) i))),
     M.sup_least _ _ (fun i => M.le_trans (preserve L M φ v (f i)).2
        (φ.mono (L.sup_ub (fun j => interp L v (f j)) i)))⟩

end Geo

end Found

#print axioms Found.Geo.preserve
