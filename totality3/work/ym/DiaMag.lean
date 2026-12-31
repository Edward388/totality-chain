/-
  ym/DiaMag — T45, CL1-b3 (Band0, the change of the loss in β, step 47m-17l11): a diamagnetic inequality on the lattice.
  A step at the site x is a list of (weight w ≥ 0, unit quaternion q, site y).  The covariant step is (H f)(x) = Σ w q f(y) q* for f with values in the vectors, the free step
  is (H₀ s)(x) = Σ w s(y) for numbers.
    tri      |u| ≤ s and |v| ≤ t give |u + v| ≤ s + t, written with squares
    dia      if |f| ≤ s at every site, then |H f| ≤ H₀ s
    iter     **|H^n f| ≤ H₀^n s for every n, for every configuration of the rotations**
    tr       **the trace of H^n is at most 3 times the trace of H₀^n**
  So the heat trace of a covariant Laplacian 1 − h Δ_U is bounded by the free one, uniformly in the configuration and in the size of the box.  It is meant for the number of the low modes in
  the remainder of ym/NeuField; the operator there is the covariant curl, which differs from the Laplacian by a term with the curvature, and that term is not treated here.
  BandPlaq.PlaqB, Band0 and T45 stay open.
  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.CurlOp
import ym.LimLe

namespace DiaMag

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec GaussSum CellLoss TwistGap SheetSum CurlOp

/-- x² ≤ y², y ≥ 0 gives x ≤ y -/
theorem sqle (x y : Q) (y0 : ratO.le ratR.zero y) (h : ratO.le (ratR.mul x x) (ratR.mul y y)) : ratO.le x y := by
  cases ratO.le_total x y with
  | inl a => exact a
  | inr a =>
    have d := UVRec.to_sub ratR ratO _ _ a
    have p := ratO.mul_nonneg _ _ d (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ d y0) y0)
    have z : ratR.mul (ratR.add x (ratR.neg y)) (ratR.add x y) = ratR.zero := by
      refine ratO.le_antisymm _ _ ?_ ?_
      · refine of_cert ratR ratO _ _ _ (UVRec.to_sub ratR ratO _ _ h) ?_
        lib_ring
      · refine of_cert ratR ratO _ _ _ p ?_
        lib_ring
    cases LibRat.rat_noZD _ _ z with
    | inl e =>
      refine R2aAbs.leq ratR ratO _ _ ?_
      have k : x = ratR.add (ratR.add x (ratR.neg y)) y := by lib_ring
      rw [k, e]
      exact ratR.zero_add _
    | inr e =>
      refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ y0 y0) ?_
      have k : ratR.add y (ratR.neg x) = ratR.add (ratR.add y y) (ratR.neg (ratR.add x y)) := by lib_ring
      rw [k, e]
      lib_ring

/-- **the triangle inequality** -/
theorem tri (u v : V3 Q) (s t : Q) (s0 : ratO.le ratR.zero s) (t0 : ratO.le ratR.zero t) (hu : ratO.le (nr ratR u) (ratR.mul s s)) (hv : ratO.le (nr ratR v) (ratR.mul t t)) :
    ratO.le (nr ratR (ad ratR u v)) (ratR.mul (ratR.add s t) (ratR.add s t)) := by
  have nn : ∀ w : V3 Q, ratO.le ratR.zero (nr ratR w) := fun w => nn_add ratR ratO _ _ (nn_add ratR ratO _ _ (SphPos.sq0 w.x) (SphPos.sq0 w.y)) (SphPos.sq0 w.z)
  have l := TwistGap.lagr ratR u v
  have a : ratO.le (ratR.mul (dot ratR u v) (dot ratR u v)) (ratR.mul (ratR.mul s t) (ratR.mul s t)) := by
    have b1 := ratO.mul_nonneg _ _ (UVRec.to_sub ratR ratO _ _ hu) (nn v)
    have b2 := ratO.mul_nonneg _ _ (SphPos.sq0 s) (UVRec.to_sub ratR ratO _ _ hv)
    refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ b1 b2) (nn (cr ratR u v))) ?_
    have k : nr ratR (cr ratR u v) = ratR.add (ratR.mul (nr ratR u) (nr ratR v)) (ratR.neg (ratR.mul (dot ratR u v) (dot ratR u v))) := by
      rw [l]
      generalize ratR.mul (dot ratR u v) (dot ratR u v) = x
      generalize nr ratR (cr ratR u v) = y
      lib_ring
    rw [k]
    generalize nr ratR u = x
    generalize nr ratR v = y
    generalize dot ratR u v = z
    lib_ring
  have c := sqle _ _ (ratO.mul_nonneg _ _ s0 t0) a
  have e : nr ratR (ad ratR u v) = ratR.add (ratR.add (nr ratR u) (nr ratR v)) (ratR.add (dot ratR u v) (dot ratR u v)) := by
    cases u with | mk u1 u2 u3 =>
    cases v with | mk v1 v2 v3 =>
    dsimp only [nr, dot, ad]
    lib_ring
  rw [e]
  have c' := UVRec.to_sub ratR ratO _ _ c
  refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ (UVRec.to_sub ratR ratO _ _ hu) (UVRec.to_sub ratR ratO _ _ hv)) (nn_add ratR ratO _ _ c' c')) ?_
  generalize nr ratR u = x
  generalize nr ratR v = y
  generalize dot ratR u v = z
  lib_ring

section
variable {S : Type}

/-- one covariant term -/
def tm (f : S → V3 Q) (t : Q × H4 Q × S) : V3 Q := sc ratR t.1 (rv t.2.1 (f t.2.2))
/-- the sum over a list -/
def Hl (f : S → V3 Q) : List (Q × H4 Q × S) → V3 Q
  | [] => ⟨ratR.zero, ratR.zero, ratR.zero⟩
  | t :: l => ad ratR (tm f t) (Hl f l)
def H0l (s : S → Q) : List (Q × H4 Q × S) → Q
  | [] => ratR.zero
  | t :: l => ratR.add (ratR.mul t.1 (s t.2.2)) (H0l s l)

/-- s bounds the length of f -/
def Mj (f : S → V3 Q) (s : S → Q) : Prop := ∀ x, ratO.le ratR.zero (s x) ∧ ratO.le (nr ratR (f x)) (ratR.mul (s x) (s x))
/-- weights ≥ 0 and unit quaternions -/
def Ok (l : List (Q × H4 Q × S)) : Prop := ∀ t, t ∈ l → ratO.le ratR.zero t.1 ∧ qn ratR t.2.1 = ratR.one

theorem step (f : S → V3 Q) (s : S → Q) (h : Mj f s) : ∀ l, Ok l → ratO.le ratR.zero (H0l s l) ∧ ratO.le (nr ratR (Hl f l)) (ratR.mul (H0l s l) (H0l s l))
  | [], _ => ⟨ratO.le_refl _, R2aAbs.leq ratR ratO _ _ (by
    show ratR.add (ratR.add (ratR.mul ratR.zero ratR.zero) (ratR.mul ratR.zero ratR.zero)) (ratR.mul ratR.zero ratR.zero) = ratR.mul ratR.zero ratR.zero
    lib_ring)⟩
  | t :: l, o => by
    have k := step f s h l (fun r hr => o r (List.Mem.tail _ hr))
    have ot := o t (List.Mem.head _)
    have hx := h t.2.2
    have w0 := ratO.mul_nonneg _ _ ot.1 hx.1
    refine ⟨nn_add ratR ratO _ _ w0 k.1, tri _ _ _ _ w0 k.1 ?_ k.2⟩
    have e : nr ratR (tm f t) = ratR.mul (ratR.mul t.1 t.1) (nr ratR (rv t.2.1 (f t.2.2))) := by
      unfold tm
      generalize rv t.2.1 (f t.2.2) = v
      cases v with | mk a b c =>
      dsimp only [nr, dot, sc]
      lib_ring
    rw [e, rv_n, ot.2]
    refine of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ (SphPos.sq0 t.1) (UVRec.to_sub ratR ratO _ _ hx.2)) ?_
    generalize nr ratR (f t.2.2) = z
    lib_ring

variable (nb : S → List (Q × H4 Q × S)) (hn : ∀ x, Ok (nb x))

/-- the covariant step and the free step -/
def Hc (f : S → V3 Q) (x : S) : V3 Q := Hl f (nb x)
def H0 (s : S → Q) (x : S) : Q := H0l s (nb x)
def Hn (f : S → V3 Q) : Nat → S → V3 Q
  | 0 => f
  | n + 1 => Hc nb (Hn f n)
def H0n (s : S → Q) : Nat → S → Q
  | 0 => s
  | n + 1 => H0 nb (H0n s n)

include hn in
theorem dia (f : S → V3 Q) (s : S → Q) (h : Mj f s) : Mj (Hc nb f) (H0 nb s) := fun x => step f s h (nb x) (hn x)

include hn in
/-- **every number of steps** -/
theorem iter (f : S → V3 Q) (s : S → Q) (h : Mj f s) : ∀ n, Mj (Hn nb f n) (H0n nb s n)
  | 0 => h
  | n + 1 => dia nb hn _ _ (iter f s h n)

variable (dq : ∀ a b : S, Decidable (a = b))

/-- the vector e_b at the site y -/
def dv (y : S) (b : Nat) (x : S) : V3 Q := sc ratR (at1 dq y x ratR.one) (ev b)
/-- the number 1 at the site y -/
def ds (y : S) (x : S) : Q := at1 dq y x ratR.one

theorem mj_d (y : S) (b : Nat) : Mj (dv dq y b) (ds dq y) := fun x => by
  have k : ratO.le ratR.zero (at1 dq y x ratR.one) := by
    unfold at1
    cases dq y x with
    | isTrue _ => exact LimLe.one_pos.1
    | isFalse _ => exact ratO.le_refl _
  refine ⟨k, R2aAbs.leq ratR ratO _ _ ?_⟩
  have e := ev_n b
  unfold dv ds
  generalize at1 dq y x ratR.one = t
  have f : nr ratR (sc ratR t (ev b)) = ratR.mul (ratR.mul t t) (nr ratR (ev b)) := by
    generalize ev b = v
    cases v with | mk p q r =>
    dsimp only [nr, dot, sc]
    lib_ring
  rw [f, e]
  lib_ring

include hn in
/-- **the diagonal** -/
theorem dg (y : S) (b n : Nat) : ratO.le (cp (Hn nb (dv dq y b) n y) b) (H0n nb (ds dq y) n y) := by
  have k := iter nb hn _ _ (mj_d dq y b) n y
  exact sqle _ _ k.1 (ratO.le_trans _ _ _ (cp_sq _ b) k.2)

/-- the traces over a list of sites -/
def Tr (n : Nat) (L : List S) : Q := sm ratR (fun y => ratR.add (cp (Hn nb (dv dq y 0) n y) 0) (ratR.add (cp (Hn nb (dv dq y 1) n y) 1) (cp (Hn nb (dv dq y 2) n y) 2))) L
def Tr0 (n : Nat) (L : List S) : Q := sm ratR (fun y => H0n nb (ds dq y) n y) L

include hn in
/-- **the trace, uniformly in the rotations** -/
theorem tr (n : Nat) : ∀ L : List S, ratO.le (Tr nb dq n L) (ratR.mul LinkGrad.t3 (Tr0 nb dq n L))
  | [] => R2aAbs.leq ratR ratO _ _ (by
    show ratR.zero = ratR.mul LinkGrad.t3 ratR.zero
    generalize LinkGrad.t3 = t
    lib_ring)
  | y :: L => by
    have a := ratO.add_le_add _ _ _ _ (ratO.add_le_add _ _ _ _ (dg nb hn dq y 0 n) (ratO.add_le_add _ _ _ _ (dg nb hn dq y 1 n) (dg nb hn dq y 2 n))) (tr n L)
    refine ratO.le_trans _ _ _ a (R2aAbs.leq ratR ratO _ _ ?_)
    show _ = ratR.mul LinkGrad.t3 (ratR.add (H0n nb (ds dq y) n y) (Tr0 nb dq n L))
    unfold LinkGrad.t3
    generalize H0n nb (ds dq y) n y = p
    generalize Tr0 nb dq n L = q
    lib_ring
end

end DiaMag
#print axioms DiaMag.sqle
#print axioms DiaMag.tri
#print axioms DiaMag.step
#print axioms DiaMag.dia
#print axioms DiaMag.iter
#print axioms DiaMag.mj_d
#print axioms DiaMag.dg
#print axioms DiaMag.tr
