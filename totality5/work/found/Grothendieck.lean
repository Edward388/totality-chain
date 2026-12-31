/-
  T104. found/Grothendieck — Grothendieck universes as a point: the type
  universe levels of the meta-language give a universe set inside the next
  level of Aczel's V (T109, now universe-polymorphic).

  U := { lift a | a ∈ V.{0} } ∈ V.{1}.
  * lift respects ≈; membership in a lifted set is lifting of members.
  * U is transitive, and closed under pairing, union and power set (each via
    extensionality), so U is a Grothendieck universe; an inaccessible-like
    point in the set-theory coordinate.
  Lean 4 core only, hand-written proofs, no axioms.
  CIC dependence: universe levels Type 0 : Type 1 (the meta-language's hierarchy), impredicative Prop (power).
-/
import found.IZF

namespace Found

namespace Groth

open WF

def lift : V.{0} → V.{1}
  | .sup I f => .sup (ULift I) (fun i => lift (f i.down))

theorem lift_eq : (x y : V.{0}) → Eq' x y → Eq' (lift x) (lift y)
  | .sup _ _, .sup _ _, ⟨e1, e2⟩ =>
    ⟨fun i => match e1 i.down with | ⟨j, e⟩ => ⟨⟨j⟩, lift_eq _ _ e⟩,
     fun j => match e2 j.down with | ⟨i, e⟩ => ⟨⟨i⟩, lift_eq _ _ e⟩⟩

theorem mem_lift (z : V.{1}) (w : V.{0}) : Mem z (lift w) ↔ ∃ v : V.{0}, Mem v w ∧ Eq' z (lift v) := by
  cases w with
  | sup I f =>
    exact ⟨fun ⟨i, e⟩ => ⟨f i.down, ⟨i.down, eq_refl _⟩, e⟩,
           fun ⟨_, ⟨i, ev⟩, e⟩ => ⟨⟨i⟩, eq_trans _ _ _ e (lift_eq _ _ ev)⟩⟩

def U : V.{1} := .sup V.{0} lift

theorem mem_U (x : V.{1}) : Mem x U ↔ ∃ a : V.{0}, Eq' x (lift a) := Iff.rfl

/-- U is transitive -/
theorem U_trans (x y : V.{1}) (m : Mem x y) (hy : Mem y U) : Mem x U :=
  match hy with
  | ⟨a, e⟩ => match (mem_lift x a).mp (mem_resp_right m e) with
    | ⟨v, _, ev⟩ => ⟨v, ev⟩

/-- closure under pairing -/
theorem U_pair (x y : V.{1}) (hx : Mem x U) (hy : Mem y U) : Mem (IZF.pair x y) U :=
  match hx, hy with
  | ⟨a, ea⟩, ⟨b, eb⟩ => ⟨IZF.pair a b, extensionality _ _ (fun z =>
      ⟨fun m => match (IZF.pair_spec x y z).mp m with
         | Or.inl e => (mem_lift z _).mpr ⟨a, (IZF.pair_spec a b a).mpr (Or.inl (eq_refl _)), eq_trans _ _ _ e ea⟩
         | Or.inr e => (mem_lift z _).mpr ⟨b, (IZF.pair_spec a b b).mpr (Or.inr (eq_refl _)), eq_trans _ _ _ e eb⟩,
       fun m => match (mem_lift z _).mp m with
         | ⟨v, mv, e⟩ => (IZF.pair_spec x y z).mpr (((IZF.pair_spec a b v).mp mv).elim
             (fun ev => Or.inl (eq_trans _ _ _ e (eq_trans _ _ _ (lift_eq _ _ ev) (eq_symm _ _ ea))))
             (fun ev => Or.inr (eq_trans _ _ _ e (eq_trans _ _ _ (lift_eq _ _ ev) (eq_symm _ _ eb)))))⟩)⟩

/-- closure under union -/
theorem U_union (x : V.{1}) (hx : Mem x U) : Mem (IZF.union x) U :=
  match hx with
  | ⟨a, ea⟩ => ⟨IZF.union a, extensionality _ _ (fun z =>
      ⟨fun m => match (IZF.union_spec x z).mp m with
         | ⟨y, my, mz⟩ => match (mem_lift y a).mp (mem_resp_right my ea) with
           | ⟨v, mv, ev⟩ => match (mem_lift z v).mp (mem_resp_right mz ev) with
             | ⟨u, mu, eu⟩ => (mem_lift z _).mpr ⟨u, (IZF.union_spec a u).mpr ⟨v, mv, mu⟩, eu⟩,
       fun m => match (mem_lift z _).mp m with
         | ⟨u, mu, eu⟩ => match (IZF.union_spec a u).mp mu with
           | ⟨v, mv, muv⟩ => (IZF.union_spec x z).mpr ⟨lift v,
               mem_resp_right ((mem_lift (lift v) a).mpr ⟨v, mv, eq_refl _⟩) (eq_symm _ _ ea),
               mem_resp_left (eq_symm _ _ eu) ((mem_lift (lift u) v).mpr ⟨u, muv, eq_refl _⟩)⟩⟩)⟩

/-- closure under power set -/
theorem U_power (x : V.{1}) (hx : Mem x U) : Mem (IZF.power x) U :=
  match hx with
  | ⟨a, ea⟩ => ⟨IZF.power a, extensionality _ _ (fun z =>
      ⟨fun m =>
        have sub : ∀ w, Mem w z → Mem w x := (IZF.power_spec x z).mp m
        let φ : V.{0} → Prop := fun u => Mem (lift u) z
        have hφ : IZF.Resp φ := fun _ _ e h => mem_resp_left (lift_eq _ _ e) h
        (mem_lift z _).mpr ⟨IZF.sep a φ,
          (IZF.power_spec a _).mpr (fun u mu => ((IZF.sep_spec a φ hφ u).mp mu).1),
          extensionality _ _ (fun w =>
            ⟨fun mw => match (mem_lift w a).mp (mem_resp_right (sub w mw) ea) with
               | ⟨u, mu, eu⟩ => (mem_lift w _).mpr ⟨u, (IZF.sep_spec a φ hφ u).mpr
                   ⟨mu, mem_resp_left eu mw⟩, eu⟩,
             fun mw => match (mem_lift w _).mp mw with
               | ⟨u, mu, eu⟩ => mem_resp_left (eq_symm _ _ eu) ((IZF.sep_spec a φ hφ u).mp mu).2⟩)⟩,
       fun m => match (mem_lift z _).mp m with
         | ⟨v, mv, ev⟩ => (IZF.power_spec x z).mpr (fun w mw =>
             match (mem_lift w v).mp (mem_resp_right mw ev) with
             | ⟨u, mu, eu⟩ => mem_resp_right ((mem_lift w a).mpr
                 ⟨u, (IZF.power_spec a v).mp mv u mu, eu⟩) (eq_symm _ _ ea))⟩)⟩

end Groth

end Found

#print axioms Found.Groth.lift_eq
#print axioms Found.Groth.mem_lift
#print axioms Found.Groth.U_trans
#print axioms Found.Groth.U_pair
#print axioms Found.Groth.U_union
#print axioms Found.Groth.U_power
#print axioms Found.Groth.mem_U
