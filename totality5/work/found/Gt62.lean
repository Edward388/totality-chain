/-
  T194 (classifying topos), part 62. found/Gt62 — isomorphisms of
  structures on a site (inverse natural maps of carriers that preserve
  and reflect relations), list tools, and the carrier isomorphism
  F_N(U1) ≅ N.P (one-element tuples).

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.Gt61

namespace Found

namespace Gt

open Sh

/-- an isomorphism of structures on the same site -/
structure SIso {D : ECat.{0, 0}} (M M' : @GStr D) where
  fwd : PNat M.P M'.P
  bwd : PNat M'.P M.P
  fb : ∀ c x, (M.P.obj c).eqv (bwd.app c (fwd.app c x)) x
  bf : ∀ c y, (M'.P.obj c).eqv (fwd.app c (bwd.app c y)) y
  rel_fwd : ∀ R c l, M.rel R c l → M'.rel R c (lmapG (fwd.app c) l)
  rel_bwd : ∀ R c l, M'.rel R c l → M.rel R c (lmapG (bwd.app c) l)

section L

variable {C : ECat.{0, 0}} {P Q : Psh.{0, 0, 0} C}

theorem leq_app (α : PNat P Q) {c : C.Ob} : (l l' : List (P.obj c).car) → LEq P c l l' →
    LEq Q c (lmapG (α.app c) l) (lmapG (α.app c) l')
  | [], [], _ => trivial
  | _ :: l, _ :: l', ⟨h1, h2⟩ => ⟨α.app_eqv c h1, leq_app α l l' h2⟩
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim

theorem leq_nat (α : PNat P Q) {c d : C.Ob} (f : C.Hom d c) : (l : List (P.obj c).car) →
    LEq Q d (lmapG (α.app d) (lmapG (P.map f) l)) (lmapG (Q.map f) (lmapG (α.app c) l))
  | [] => trivial
  | x :: l => ⟨α.nat f x, leq_nat α f l⟩

end L

theorem extLV_range {C : ECat.{0, 0}} (M : @GStr C) {c : C.Ob} :
    (β : Nat → (M.P.obj c).car) → (ds : List (M.P.obj c).car) → lmapG (extLV M β ds) (rangeG (lenG ds)) = ds
  | _, [] => rfl
  | β, a :: ds => by
    show extLV M (extV M β a) ds (lenG ds) :: lmapG (extLV M (extV M β a) ds) (rangeG (lenG ds)) = a :: ds
    have h0 := extLV_off M (extV M β a) ds 0
    rw [Nat.zero_add] at h0
    rw [h0, extLV_range M (extV M β a) ds]
    rfl

section A

variable {T : Seq → Prop} (N : SModel T) (Kc : CP.Classical') (hI : Inh N)

def u1Fwd : PNat (FP N U1) N.M.P where
  app _ t := t.1 0 Nat.zero_lt_one
  app_eqv _ {_ _} h := h 0 Nat.zero_lt_one
  nat _ _ := (N.M.P.obj _).refl _

def u1Bwd : PNat N.M.P (FP N U1) where
  app _ p := ⟨fun _ _ => p, fun _ _ _ => trivial⟩
  app_eqv _ {_ _} h _ _ := h
  nat _ _ _ _ := (N.M.P.obj _).refl _

theorem u1_fb (c : N.D.Ob) (t : ((FP N U1).obj c).car) :
    ((FP N U1).obj c).eqv ((u1Bwd N).app c ((u1Fwd N).app c t)) t := fun i h => match i, h with
  | 0, _ => (N.M.P.obj c).refl _
  | j + 1, h => absurd (Nat.lt_of_succ_lt_succ h) (Nat.not_lt_zero j)

end A

end Gt

end Found

#print axioms Found.Gt.leq_app
#print axioms Found.Gt.leq_nat
#print axioms Found.Gt.extLV_range
#print axioms Found.Gt.u1_fb
