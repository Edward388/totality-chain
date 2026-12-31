/-
  T194 (classifying topos), part 11. found/Gt11 — forcing iterated
  existentials: extending valuations by lists of witnesses, the sieve of
  stages with witnesses, and (in a closed structure) ∃^m φ is forced at ρ
  iff that sieve covers.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.Gt10

namespace Found

namespace Gt

open Sh

variable {C : ECat.{0, 0}} (J : GTop C) (M : @GStr C)

/-- extending a valuation by a list of values (the last one becomes variable 0) -/
def extLV {c : C.Ob} (ρ : Nat → (M.P.obj c).car) : List (M.P.obj c).car → Nat → (M.P.obj c).car
  | [] => ρ
  | a :: ds => extLV (extV M ρ a) ds

def lenG {X : Type} : List X → Nat
  | [] => 0
  | _ :: l => lenG l + 1

theorem len_lmapG {X Y : Type} (f : X → Y) : (l : List X) → lenG (lmapG f l) = lenG l
  | [] => rfl
  | _ :: l => congrArg (· + 1) (len_lmapG f l)

theorem extLV_eqv {d : C.Ob} {ρ ρ' : Nat → (M.P.obj d).car} (h : ∀ n, (M.P.obj d).eqv (ρ n) (ρ' n)) :
    (ds : List (M.P.obj d).car) → ∀ n, (M.P.obj d).eqv (extLV M ρ ds n) (extLV M ρ' ds n)
  | [] => h
  | a :: ds => extLV_eqv (extV_eqv M h a) ds

theorem res_extLV {d e : C.Ob} (k : C.Hom e d) : (ρ0 : Nat → (M.P.obj d).car) → (ds : List (M.P.obj d).car) →
    ∀ n, (M.P.obj e).eqv (resV M k (extLV M ρ0 ds) n) (extLV M (resV M k ρ0) (lmapG (M.P.map k) ds) n)
  | _, [] => fun _ => (M.P.obj e).refl _
  | ρ0, a :: ds => fun n => (M.P.obj e).trans (res_extLV k (extV M ρ0 a) ds n)
      (extLV_eqv M (ext_res M k ρ0 a) _ n)

/-- the sieve of stages with witnesses -/
def witS {c : C.Ob} (ρ : Nat → (M.P.obj c).car) (m : Nat) (φ : GFm) : Sieve C c where
  S := fun g => ∃ ds, lenG ds = m ∧ force J M _ (extLV M (resV M g ρ) ds) φ
  resp := fun e ⟨ds, hl, f⟩ => ⟨ds, hl, force_resp J M φ (extLV_eqv M (fun n => M.P.map_resp (ρ n) e) ds) f⟩
  stable := fun {_ _} {g} ⟨ds, hl, f⟩ k => ⟨lmapG (M.P.map k) ds, (len_lmapG _ ds).trans hl,
    force_resp J M φ (fun n => (M.P.obj _).trans (res_extLV M k (resV M g ρ) ds n)
      (extLV_eqv M (res_comp M g k ρ) _ n)) (force_stable J M φ k _ f)⟩

/-- witnesses at the identity give ∃^m -/
theorem exN_of (φ : GFm) : (m : Nat) → ∀ {c : C.Ob} (ρ : Nat → (M.P.obj c).car) (ds : List (M.P.obj c).car),
    lenG ds = m → force J M c (extLV M ρ ds) φ → force J M c ρ (exN m φ)
  | 0, _, _, [], _, f => f
  | m + 1, _, ρ, a :: ds, e, f => ⟨maxS _, J.top _, fun d g _ => ⟨M.P.map g a, by
      have h := exN_of φ m (extV M ρ a) ds (Nat.succ.inj e) f
      exact force_resp J M (exN m φ) (ext_res M g ρ a) (force_stable J M (exN m φ) g _ h)⟩⟩
  | 0, _, _, _ :: _, e, _ => Nat.noConfusion e
  | _ + 1, _, _, [], e, _ => Nat.noConfusion e

/-- local witnesses give ∃^m in a closed structure -/
theorem exN_local (hc : Closed J M) (φ : GFm) (m : Nat) {c : C.Ob} (ρ : Nat → (M.P.obj c).car)
    (hW : J.cov (witS J M ρ m φ)) : force J M c ρ (exN m φ) :=
  force_local J M hc (exN m φ) ρ (witS J M ρ m φ) hW (fun _ _ ⟨ds, hl, f⟩ => exN_of J M φ m _ ds hl f)

/-- ∃^m forced gives local witnesses -/
theorem exN_wit (φ : GFm) : (m : Nat) → ∀ {c : C.Ob} (ρ : Nat → (M.P.obj c).car),
    force J M c ρ (exN m φ) → J.cov (witS J M ρ m φ)
  | 0, c, ρ, f => cov_mono J (J.top c) (fun _ g _ => ⟨[], rfl, force_stable J M φ g ρ f⟩)
  | m + 1, _, ρ, ⟨_, hS, g⟩ => J.trans hS (fun d f hf => match g d f hf with
      | ⟨a, fa⟩ => cov_mono J (exN_wit φ m (extV M (resV M f ρ) a) fa) (fun e k ⟨ds, hl, fk⟩ =>
          ⟨M.P.map k a :: ds, congrArg (· + 1) hl, force_resp J M φ (extLV_eqv M (ρ := resV M k (extV M (resV M f ρ) a))
            (ρ' := extV M (resV M (C.comp k f) ρ) (M.P.map k a)) (fun n => match n with
            | 0 => (M.P.obj e).refl _
            | n + 1 => res_comp M f k ρ n) ds) fk⟩))

end Gt

end Found

#print axioms Found.Gt.res_extLV
#print axioms Found.Gt.witS
#print axioms Found.Gt.exN_of
#print axioms Found.Gt.exN_local
#print axioms Found.Gt.exN_wit
#print axioms Found.Gt.len_lmapG
#print axioms Found.Gt.extLV_eqv
