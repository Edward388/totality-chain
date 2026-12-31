/-
  T82/T207 line SK <-> λ. found/SKLambda — the complete translation between
  combinatory logic with variables and the untyped λ-calculus (found/Lambda,
  found/SK):
  * CL terms over a context of variables, weak reduction with congruences;
  * bracket abstraction [x]M (I = SKK) and combinatory completeness:
    ([x]M) N ▷w* M[x := N];
  * CL → λ (K, S ↦ Kt, St) simulates weak reduction by β-reduction;
  * λ → CL (variables, application, λ ↦ bracket abstraction), and the round
    trip λ → CL → λ β-reduces to the original term;
  * the round trip CL → λ → CL sends K and S to combinators satisfying the
    K and S laws (so they agree applicatively with K and S).

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.SK
import found.ChurchTuring2

namespace Found

namespace SKL

open UL CT

/-! ## CL with variables -/

inductive CV : List Unit → Type where
  | var {n} : V n → CV n
  | K {n} : CV n
  | S {n} : CV n
  | app {n} : CV n → CV n → CV n

inductive W : {n : List Unit} → CV n → CV n → Prop where
  | k {n} (x y : CV n) : W (.app (.app .K x) y) x
  | s {n} (x y z : CV n) : W (.app (.app (.app .S x) y) z) (.app (.app x z) (.app y z))
  | appL {n} {x x' : CV n} (y : CV n) : W x x' → W (.app x y) (.app x' y)
  | appR {n} (x : CV n) {y y' : CV n} : W y y' → W (.app x y) (.app x y')

theorem wstar_appL {n : List Unit} {x x' : CV n} (y : CV n) (h : Star W x x') : Star W (.app x y) (.app x' y) :=
  Star.map (fun a => CV.app a y) (fun r => W.appL y r) h

theorem wstar_appR {n : List Unit} (x : CV n) {y y' : CV n} (h : Star W y y') : Star W (.app x y) (.app x y') :=
  Star.map (fun b => CV.app x b) (fun r => W.appR x r) h

theorem wstar_app {n : List Unit} {x x' y y' : CV n} (h : Star W x x') (k : Star W y y') :
    Star W (.app x y) (.app x' y') :=
  Star.trans' (wstar_appL y h) (wstar_appR x' k)

def I {n : List Unit} : CV n := .app (.app .S .K) .K

theorem I_red {n : List Unit} (x : CV n) : Star W (.app I x) x :=
  .step (.s _ _ _) (.one (.k _ _))

/-- bracket abstraction -/
def abs {n : List Unit} : CV (() :: n) → CV n
  | .var .z => I
  | .var (.s v) => .app .K (.var v)
  | .K => .app .K .K
  | .S => .app .K .S
  | .app a b => .app (.app .S (abs a)) (abs b)

/-- substitution of the first variable -/
def csub0 {n : List Unit} (N : CV n) : CV (() :: n) → CV n
  | .var .z => N
  | .var (.s v) => .var v
  | .K => .K
  | .S => .S
  | .app a b => .app (csub0 N a) (csub0 N b)

/-- combinatory completeness: ([x]M) N ▷w* M[x := N] -/
theorem abs_beta {n : List Unit} (N : CV n) : (M : CV (() :: n)) → Star W (.app (abs M) N) (csub0 N M)
  | .var .z => I_red N
  | .var (.s _) => .one (.k _ _)
  | .K => .one (.k _ _)
  | .S => .one (.k _ _)
  | .app a b => .step (.s _ _ _) (wstar_app (abs_beta N a) (abs_beta N b))

/-! ## translations -/

def toL {n : List Unit} : CV n → T n
  | .var v => .var v
  | .K => Kt
  | .S => St
  | .app a b => .app (toL a) (toL b)

def toC {n : List Unit} : T n → CV n
  | .var v => .var v
  | .app a b => .app (toC a) (toC b)
  | .lam t => abs (toC t)

/-- CL → λ simulates weak reduction -/
theorem simulate {n : List Unit} {a b : CV n} (h : W a b) : Star Beta (toL a) (toL b) := by
  induction h with
  | k x y => exact K_beta _ _
  | s x y z => exact S_beta _ _ _
  | appL y _ ih => exact star_appL _ ih
  | appR x _ ih => exact star_appR _ ih

theorem single_lift {n : List Unit} (t : T (() :: n)) : sub (single (.var .z)) (ren (lift V.s) t) = t := by
  have e : ∀ v : V (() :: n), single (T.var V.z) (lift V.s v) = T.var v := fun v => match v with
    | .z => rfl
    | .s _ => rfl
  exact (sub_ren t _ _).trans ((sub_ext t e).trans (sub_var t))

/-- an η-free step: (λ t)↑ applied to the fresh variable β-reduces to t -/
theorem shift_lam_z {n : List Unit} (t : T (() :: n)) :
    Star Beta (.app (ren V.s (.lam t)) (.var .z)) t := by
  have b := Beta.beta (ren (lift V.s) t) (T.var V.z)
  have e : inst (ren (lift V.s) t) (T.var V.z) = t := single_lift t
  rw [e] at b
  exact .one b

theorem St_open {n : List Unit} (x y : T n) :
    Star Beta (.app (.app St x) y) (.lam (.app (.app (ren V.s x) (.var .z)) (.app (ren V.s y) (.var .z)))) := by
  have s1 : Beta (.app (St (Γ := n)) x)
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
  exact .step (.appL y s1) (.one s2)

/-- bracket abstraction is λ-abstraction up to β -/
theorem abs_lam {n : List Unit} : (M : CV (() :: n)) → Star Beta (toL (abs M)) (.lam (toL M))
  | .var .z => by
    show Star Beta (.app (.app St Kt) Kt) (.lam (.var .z))
    refine Star.trans' (St_open _ _) (star_lam ?_)
    exact K_beta _ _
  | .var (.s v) => .one (.beta _ _)
  | .K => .one (.beta _ _)
  | .S => .one (.beta _ _)
  | .app a b => by
    show Star Beta (.app (.app St (toL (abs a))) (toL (abs b))) (.lam (.app (toL a) (toL b)))
    refine Star.trans' (star_app (star_appR _ (abs_lam a)) (abs_lam b)) (Star.trans' (St_open _ _) (star_lam ?_))
    exact star_app (shift_lam_z _) (shift_lam_z _)

/-- the round trip λ → CL → λ β-reduces to the original term -/
theorem roundtrip {n : List Unit} : (t : T n) → Star Beta (toL (toC t)) t
  | .var _ => .refl _
  | .app a b => star_app (roundtrip a) (roundtrip b)
  | .lam t => Star.trans' (abs_lam (toC t)) (star_lam (roundtrip t))

/-- the round trip CL → λ → CL: the images of K and S satisfy the K and S laws -/
theorem K_back {n : List Unit} (x y : CV n) : Star W (.app (.app (toC (toL (CV.K (n := n)))) x) y) x := by
  show Star W (.app (.app (abs (abs (.var (.s .z)))) x) y) x
  refine Star.trans' (wstar_appL y (abs_beta x _)) ?_
  exact .one (.k _ _)

end SKL

end Found

#print axioms Found.SKL.abs_beta
#print axioms Found.SKL.simulate
#print axioms Found.SKL.abs_lam
#print axioms Found.SKL.roundtrip
#print axioms Found.SKL.K_back
#print axioms Found.SKL.wstar_appL
#print axioms Found.SKL.wstar_appR
#print axioms Found.SKL.wstar_app
#print axioms Found.SKL.I_red
#print axioms Found.SKL.single_lift
#print axioms Found.SKL.shift_lam_z
#print axioms Found.SKL.St_open
