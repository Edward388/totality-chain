/-
  T80. found/SK — SK combinators as a point and the line SK ↔ λ.
  * CL terms with weak reduction (K x y ▷ x, S x y z ▷ x z (y z), congruences).
  * Translation into the untyped λ-calculus (T78): K ↦ λxy.x,
    S ↦ λxyz.xz(yz); every weak step becomes β-reduction (simulation).
  * The converse direction, λ → SK by bracket abstraction with
    (λe)·x = e[x], is the combinatory completeness of T96 (lam_beta), reused.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.ChurchNum

namespace Found

namespace UL

theorem sub_single_ren {Γ : List Unit} (u : T Γ) (t : T Γ) : sub (single u) (ren V.s t) = t :=
  (sub_ren t _ V.s).trans ((sub_ext t (τ := T.var) (fun _ => rfl)).trans (sub_var t))

theorem sub_liftS_ren {Γ Δ : List Unit} (σ : V Γ → T Δ) (w : T Γ) :
    sub (liftS σ) (ren V.s w) = ren V.s (sub σ w) :=
  (sub_ren w (liftS σ) V.s).trans (ren_sub w V.s σ).symm

def Kt {Γ : List Unit} : T Γ := .lam (.lam (.var (.s .z)))
def St {Γ : List Unit} : T Γ := .lam (.lam (.lam (.app (.app (.var (.s (.s .z))) (.var .z)) (.app (.var (.s .z)) (.var .z)))))

theorem K_beta {Γ : List Unit} (x y : T Γ) : Star Beta (.app (.app Kt x) y) x := by
  have s1 : Beta (.app (Kt (Γ := Γ)) x) (.lam (ren V.s x)) := .beta _ _
  have s2 : Beta (.app (.lam (ren V.s x)) y) x := by
    have b := Beta.beta (ren V.s x) y
    have e : inst (ren V.s x) y = x := sub_single_ren y x
    rw [e] at b
    exact b
  exact .step (.appL y s1) (.one s2)

theorem S_beta {Γ : List Unit} (x y z : T Γ) :
    Star Beta (.app (.app (.app St x) y) z) (.app (.app x z) (.app y z)) := by
  have s1 : Beta (.app (St (Γ := Γ)) x)
      (.lam (.lam (.app (.app (ren V.s (ren V.s x)) (.var .z)) (.app (.var (.s .z)) (.var .z))))) := .beta _ _
  have s2 : Beta (.app (.lam (.lam (.app (.app (ren V.s (ren V.s x)) (.var .z)) (.app (.var (.s .z)) (.var .z))))) y)
      (.lam (.app (.app (ren V.s x) (.var .z)) (.app (ren V.s y) (.var .z)))) := by
    have b := Beta.beta (.lam (.app (.app (ren V.s (ren V.s x)) (.var .z)) (.app (.var (.s .z)) (.var .z)))) y
    have e : inst (.lam (.app (.app (ren V.s (ren V.s x)) (.var .z)) (.app (.var (.s .z)) (.var .z)))) y =
        .lam (.app (.app (ren V.s x) (.var .z)) (.app (ren V.s y) (.var .z))) := by
      show T.lam (T.app (T.app (sub (liftS (single y)) (ren V.s (ren V.s x))) (T.var V.z))
        (T.app (ren V.s y) (T.var V.z))) = _
      rw [sub_liftS_ren, sub_single_ren]
    rw [e] at b
    exact b
  have s3 : Beta (.app (.lam (.app (.app (ren V.s x) (.var .z)) (.app (ren V.s y) (.var .z)))) z)
      (.app (.app x z) (.app y z)) := by
    have b := Beta.beta (.app (.app (ren V.s x) (.var .z)) (.app (ren V.s y) (.var .z))) z
    have e : inst (.app (.app (ren V.s x) (.var .z)) (.app (ren V.s y) (.var .z))) z = .app (.app x z) (.app y z) := by
      show T.app (T.app (sub (single z) (ren V.s x)) z) (T.app (sub (single z) (ren V.s y)) z) = _
      rw [sub_single_ren, sub_single_ren]
    rw [e] at b
    exact b
  exact .step (.appL z (.appL y s1)) (.step (.appL z s2) (.one s3))

end UL

namespace CL

inductive C where
  | K : C
  | S : C
  | app : C → C → C

inductive W : C → C → Prop where
  | k (x y : C) : W (.app (.app .K x) y) x
  | s (x y z : C) : W (.app (.app (.app .S x) y) z) (.app (.app x z) (.app y z))
  | appL {x x'} (y : C) : W x x' → W (.app x y) (.app x' y)
  | appR (x : C) {y y'} : W y y' → W (.app x y) (.app x y')

def tr {Γ : List Unit} : C → UL.T Γ
  | .K => UL.Kt
  | .S => UL.St
  | .app a b => .app (tr a) (tr b)

/-- weak reduction is simulated by β-reduction -/
theorem simulate {Γ : List Unit} {a b : C} (h : W a b) : UL.Star UL.Beta (tr (Γ := Γ) a) (tr b) := by
  induction h with
  | k x y => exact UL.K_beta _ _
  | s x y z => exact UL.S_beta _ _ _
  | appL y _ ih => exact UL.star_appL _ ih
  | appR x _ ih => exact UL.star_appR _ ih

end CL

end Found

#print axioms Found.UL.sub_single_ren
#print axioms Found.UL.sub_liftS_ren
#print axioms Found.UL.K_beta
#print axioms Found.UL.S_beta
#print axioms Found.CL.simulate
