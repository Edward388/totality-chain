/-
  ym/SmoothCov — T45, CL1-b3 (Band0, the change of the loss in β, step 47m-17l14v2): the smoothing of a field of vectors on the links along a configuration, and gauge transformations.
  A plaquette p is a list of (sign, q, link) as in ym/CurlOp; B A (p) = Σ ± R(q) A(l), its adjoint is (B* w)(l) = Σ_p Σ ± R(q*) w(p), and one step is S A = A − h B* B A.
  A gauge transformation has a unit quaternion γ(p) at the base point of every plaquette and λ(l) at the start of every link, q becomes γ(p) q λ(l)*, and A(l) becomes R(λ(l)) A(l).
    curl_g   the curl becomes R(γ(p)) (B A)(p)
    adj_g    the adjoint becomes R(λ(l)) (B* w)(l)
    sm_g     **one step commutes with the gauge transformation**, and so do n steps (pw_g)
    inv      **the length of the curvature of the smoothed field is gauge invariant**: |B Sⁿ A (p)|² does not change
  So the smoothed curvatures are allowed observables for the family of DefClos.FamB.  Their means are not treated here.  FamB, Band0 and T45 stay open.
  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.CovShift
import ym.TwoBg

namespace SmoothCov

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open TwistGap SheetSum CurlOp CurlVar
open CovShift (rv_sc rv_j)
open RectStokes (qc_qm)

/-- the vector 0 -/
def v0 : V3 Q := ⟨ratR.zero, ratR.zero, ratR.zero⟩

theorem sc_0 (v : V3 Q) : sc ratR ratR.zero v = v0 := by
  cases v with | mk a b c =>
  apply v3_ext <;>
  · dsimp only [sc, v0]
    lib_ring

theorem rv_0 (q : H4 Q) : rv q v0 = v0 := by
  have a := rv_sc q ratR.zero v0
  rw [sc_0, sc_0] at a
  exact a

/-- a sign -/
def sv (s : Bool) (v : V3 Q) : V3 Q := match s with
  | true => v
  | false => ng ratR v

theorem rv_sv (q : H4 Q) (s : Bool) (v : V3 Q) : rv q (sv s v) = sv s (rv q v) := by
  cases s with
  | true => rfl
  | false => exact rv_ng q v

/-- sums of vectors -/
def vs {A : Type} (f : A → V3 Q) : List A → V3 Q
  | [] => v0
  | a :: l => ad ratR (f a) (vs f l)

theorem vs_g {A : Type} (q : H4 Q) (f g : A → V3 Q) (h : ∀ a, g a = rv q (f a)) : ∀ l : List A, vs g l = rv q (vs f l)
  | [] => (rv_0 q).symm
  | a :: l => by
    show ad ratR (g a) (vs g l) = rv q (ad ratR (f a) (vs f l))
    rw [rv_ad, h a, vs_g q f g h l]

/-- the rotation from the frame of the link to the frame of the plaquette -/
def tq (γ q lam : H4 Q) : H4 Q := qm ratR (qm ratR γ q) (qc ratR lam)

theorem tq_f (γ q lam : H4 Q) (hl : qn ratR lam = ratR.one) (v : V3 Q) : rv (tq γ q lam) (rv lam v) = rv γ (rv q v) := by
  unfold tq
  rw [rv_mul, rv_j lam hl, rv_mul]

theorem tq_b (γ q lam : H4 Q) (hg : qn ratR γ = ratR.one) (v : V3 Q) : rv (qc ratR (tq γ q lam)) (rv γ v) = rv lam (rv (qc ratR q) v) := by
  unfold tq
  rw [qc_qm, qc_qm, TwoBg.qcc, rv_mul, rv_mul, rv_j γ hg]

section
variable {Lk P : Type} (dq : ∀ a b : Lk, Decidable (a = b)) (ks : P → List (Bool × H4 Q × Lk)) (R : List P) (h : Q)

/-- a vector at one link -/
def av (l' l : Lk) (v : V3 Q) : V3 Q := match dq l' l with
  | isTrue _ => v
  | isFalse _ => v0

/-- **the covariant curl** -/
def Bv (A : Lk → V3 Q) (p : P) : V3 Q := vs (fun t : Bool × H4 Q × Lk => sv t.1 (rv t.2.1 (A t.2.2))) (ks p)
/-- **its adjoint** -/
def Av (w : P → V3 Q) (l : Lk) : V3 Q := vs (fun p => vs (fun t : Bool × H4 Q × Lk => av dq t.2.2 l (sv t.1 (rv (qc ratR t.2.1) (w p)))) (ks p)) R
/-- **one step of the smoothing** -/
def Sv (A : Lk → V3 Q) (l : Lk) : V3 Q := ad ratR (A l) (sc ratR (ratR.neg h) (Av dq ks R (Bv ks A) l))
/-- n steps -/
def pw (A : Lk → V3 Q) : Nat → Lk → V3 Q
  | 0 => A
  | n + 1 => Sv dq ks R h (pw A n)

variable (γ : P → H4 Q) (lam : Lk → H4 Q) (hg : ∀ p, qn ratR (γ p) = ratR.one) (hl : ∀ l, qn ratR (lam l) = ratR.one)

/-- the transformed list of a plaquette -/
def gk (g : H4 Q) : List (Bool × H4 Q × Lk) → List (Bool × H4 Q × Lk)
  | [] => []
  | t :: k => (t.1, tq g t.2.1 (lam t.2.2), t.2.2) :: gk g k

include hl in
theorem curl_l (A A' : Lk → V3 Q) (hA : ∀ l, A' l = rv (lam l) (A l)) (g : H4 Q) : ∀ k : List (Bool × H4 Q × Lk),
    vs (fun t : Bool × H4 Q × Lk => sv t.1 (rv t.2.1 (A' t.2.2))) (gk lam g k) = rv g (vs (fun t : Bool × H4 Q × Lk => sv t.1 (rv t.2.1 (A t.2.2))) k)
  | [] => (rv_0 g).symm
  | t :: k => by
    show ad ratR (sv t.1 (rv (tq g t.2.1 (lam t.2.2)) (A' t.2.2))) (vs (fun t : Bool × H4 Q × Lk => sv t.1 (rv t.2.1 (A' t.2.2))) (gk lam g k)) = rv g (ad ratR (sv t.1 (rv t.2.1 (A t.2.2))) (vs _ k))
    rw [rv_ad, curl_l A A' hA g k, hA, tq_f _ _ _ (hl _), rv_sv]

include hl in
/-- **the curl of the transformed field** -/
theorem curl_g (A A' : Lk → V3 Q) (hA : ∀ l, A' l = rv (lam l) (A l)) (p : P) : Bv (fun p => gk lam (γ p) (ks p)) A' p = rv (γ p) (Bv ks A p) :=
  curl_l lam hl A A' hA (γ p) (ks p)

theorem av_g (l' l : Lk) (v : V3 Q) : av dq l' l (rv (lam l') v) = rv (lam l) (av dq l' l v) := by
  unfold av
  cases dq l' l with
  | isTrue e =>
    show rv (lam l') v = rv (lam l) v
    rw [e]
  | isFalse _ => exact (rv_0 _).symm

theorem adj_l (g : H4 Q) (h1 : qn ratR g = ratR.one) (w : V3 Q) (l : Lk) : ∀ k : List (Bool × H4 Q × Lk),
    vs (fun t : Bool × H4 Q × Lk => av dq t.2.2 l (sv t.1 (rv (qc ratR t.2.1) (rv g w)))) (gk lam g k) =
      rv (lam l) (vs (fun t : Bool × H4 Q × Lk => av dq t.2.2 l (sv t.1 (rv (qc ratR t.2.1) w))) k)
  | [] => (rv_0 _).symm
  | t :: k => by
    show ad ratR (av dq t.2.2 l (sv t.1 (rv (qc ratR (tq g t.2.1 (lam t.2.2))) (rv g w)))) (vs (fun t : Bool × H4 Q × Lk => av dq t.2.2 l (sv t.1 (rv (qc ratR t.2.1) (rv g w)))) (gk lam g k)) =
      rv (lam l) (ad ratR (av dq t.2.2 l (sv t.1 (rv (qc ratR t.2.1) w))) (vs _ k))
    rw [rv_ad, adj_l g h1 w l k, tq_b _ _ _ h1, ← rv_sv, av_g]

include hg in
/-- **the adjoint of the transformed field** -/
theorem adj_g (w w' : P → V3 Q) (hw : ∀ p, w' p = rv (γ p) (w p)) (l : Lk) : Av dq (fun p => gk lam (γ p) (ks p)) R w' l = rv (lam l) (Av dq ks R w l) := by
  refine vs_g (lam l) _ _ (fun p => ?_) R
  show vs (fun t : Bool × H4 Q × Lk => av dq t.2.2 l (sv t.1 (rv (qc ratR t.2.1) (w' p)))) (gk lam (γ p) (ks p)) = _
  rw [hw p]
  exact adj_l dq lam (γ p) (hg p) (w p) l (ks p)

include hg hl in
/-- **one step and the gauge transformation** -/
theorem sm_g (A A' : Lk → V3 Q) (hA : ∀ l, A' l = rv (lam l) (A l)) (l : Lk) : Sv dq (fun p => gk lam (γ p) (ks p)) R h A' l = rv (lam l) (Sv dq ks R h A l) := by
  unfold Sv
  rw [adj_g dq ks R γ lam hg (Bv ks A) _ (curl_g ks γ lam hl A A' hA) l, hA, rv_ad, rv_sc]

include hg hl in
/-- **n steps** -/
theorem pw_g (A A' : Lk → V3 Q) (hA : ∀ l, A' l = rv (lam l) (A l)) : ∀ n l, pw dq (fun p => gk lam (γ p) (ks p)) R h A' n l = rv (lam l) (pw dq ks R h A n l)
  | 0, l => hA l
  | n + 1, l => sm_g dq ks R h γ lam hg hl _ _ (pw_g A A' hA n) l

include hg hl in
/-- **the smoothed curvature is gauge invariant in length** -/
theorem inv (A A' : Lk → V3 Q) (hA : ∀ l, A' l = rv (lam l) (A l)) (n : Nat) (p : P) :
    nr ratR (Bv (fun p => gk lam (γ p) (ks p)) (pw dq (fun p => gk lam (γ p) (ks p)) R h A' n) p) = nr ratR (Bv ks (pw dq ks R h A n) p) := by
  rw [curl_g ks γ lam hl _ _ (pw_g dq ks R h γ lam hg hl A A' hA n) p, rv_n, hg p]
  generalize nr ratR (Bv ks (pw dq ks R h A n) p) = x
  lib_ring
end

end SmoothCov
#print axioms SmoothCov.sc_0
#print axioms SmoothCov.rv_0
#print axioms SmoothCov.rv_sv
#print axioms SmoothCov.vs_g
#print axioms SmoothCov.tq_f
#print axioms SmoothCov.tq_b
#print axioms SmoothCov.curl_l
#print axioms SmoothCov.curl_g
#print axioms SmoothCov.av_g
#print axioms SmoothCov.adj_l
#print axioms SmoothCov.adj_g
#print axioms SmoothCov.sm_g
#print axioms SmoothCov.pw_g
#print axioms SmoothCov.inv
