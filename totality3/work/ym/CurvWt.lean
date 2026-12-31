/-
  ym/CurvWt — T45, CL1-b3 (Band0, the change of the loss in β, step 47m-17l13): the curvature term of ym/CovShift with a weight at every plaquette.
  e_ij(x) ≥ 0 is any function with 4 |Im p|² ≤ e_ij(x)² for the plaquette p at x in the directions i, j; it may be large at some plaquettes.
    len      the shifts and their inverses move the length of a vector from site to site
    pt       at one plaquette: the two curvature terms are at least − wt/2
    wt       wt_ij(x) = e_ij(x) (3 |A_j(σ_i x)|² + 2 |A_i(x)|² + 3 |A_i(σ_j x)|² + 2 |A_j(x)|²), the four links of the plaquette
    lapw     **2 Σ|d_i A_j|² ≤ Σ|curl|² + 2 |div|² + Σ_x Σ_ij wt_ij(x), for every configuration**
  So the largest plaquette of the box, which enters ym/CovShift, is replaced by a sum over the plaquettes.  No bound for the mean of this sum is shown here.  BandPlaq.PlaqB, Band0 and T45 stay open.
  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.CovShift

namespace CurvWt

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open TwistGap SheetSum CurlOp CurlVar OrthSys CurvHodge CovShift UVRec CellLoss
open OpHodge (df db dv nm t2)
open RectStokes (qn_qc)

section
variable {S : Type}

theorem vp (v : V3 Q) (f : S × C3 → Q) (x : S) (h : ∀ k, f (x, k) = pk v k) : vc f x = v := by
  unfold vc
  rw [h, h, h]
  rfl

theorem nu (q : H4 Q) (h : qn ratR q = ratR.one) (v : V3 Q) : nr ratR (rv q v) = nr ratR v := by
  rw [rv_n, h, ratR.one_mul, ratR.one_mul]

/-- **the length moves with the shift** -/
theorem len (u : S → H4 Q) (hu : ∀ x, qn ratR (u x) = ratR.one) (σ : S → S) (f : S × C3 → Q) (x : S) : nr ratR (vc (Ts u σ f) x) = nr ratR (vc f (σ x)) := by
  rw [vp (rv (u x) (vc f (σ x))) _ x (fun _ => rfl)]
  exact nu _ (hu _) _

theorem lenR (u : S → H4 Q) (hu : ∀ x, qn ratR (u x) = ratR.one) (τ : S → S) (f : S × C3 → Q) (x : S) : nr ratR (vc (Rs u τ f) x) = nr ratR (vc f (τ x)) := by
  rw [vp (rv (qc ratR (u (τ x))) (vc f (τ x))) _ x (fun _ => rfl)]
  exact nu _ ((qn_qc ratR _).trans (hu _)) _

/-- |a + b|² ≤ 2 |a|² + 2 |b|² -/
theorem par (a b : V3 Q) : ratO.le ratR.zero (ratR.add (ratR.mul t2 (ratR.add (nr ratR a) (nr ratR b))) (ratR.neg (nr ratR (ad ratR a b)))) := by
  refine of_cert ratR ratO _ _ _ (nr_nn (ad ratR a (ng ratR b))) ?_
  cases a with | mk a1 a2 a3 =>
  cases b with | mk b1 b2 b3 =>
  dsimp only [nr, dot, ad, ng, t2]
  lib_ring

/-- 3 -/
def h3 : Q := ratR.add t2 ratR.one

variable (t : (S → Q) → Q) (ht : Sm t) (u : Nat → S → H4 Q) (hu : ∀ i x, qn ratR (u i x) = ratR.one) (σ τ : Nat → S → S) (cs : ∀ i j x, σ i (σ j x) = σ j (σ i x))
  (hp : ∀ f : S → Q, (∀ x, ratO.le ratR.zero (f x)) → ratO.le ratR.zero (t f))
  (st : ∀ i x, σ i (τ i x) = x) (ts : ∀ i x, τ i (σ i x) = x) (inv : ∀ i (f : S → Q), t (fun x => f (σ i x)) = t f)
  (e : Nat → Nat → S → Q) (e0 : ∀ i j x, ratO.le ratR.zero (e i j x)) (sm : ∀ i j x, ratO.le (ratR.mul (ratR.mul t2 t2) (nr ratR (pq u σ i j x).v)) (ratR.mul (e i j x) (e i j x)))
  (A : Nat → S × C3 → Q)

/-- **the weight of a plaquette** -/
def wt (i j : Nat) (x : S) : Q := ratR.mul (e i j x) (ratR.add (ratR.mul h3 (ratR.add (nr ratR (vc (A j) (σ i x))) (nr ratR (vc (A i) (σ j x))))) (ratR.mul t2 (ratR.add (nr ratR (vc (A i) x)) (nr ratR (vc (A j) x)))))

/-- v − p v p* -/
def gp (p : H4 Q) (v : V3 Q) : V3 Q := ad ratR v (ng ratR (rv p v))

/-- the two curvature terms at one site -/
def kt (i j : Nat) (x : S) : Q := ratR.add (dot ratR (vc (aa (fun i => Ts (u i) (σ i)) A i j) x) (gp (pq u σ i j x) (vc (aa (fun i => Ts (u i) (σ i)) A j i) x)))
  (dot ratR (vc (Ts (u j) (σ j) (A i)) x) (gp (pq u σ i j x) (vc (Ts (u j) (σ j) (Ts (u i) (σ i) (Rs (u j) (τ j) (A j)))) x)))

include hu cs ts e0 sm in
/-- **one plaquette** -/
theorem pt (i j : Nat) (x : S) : ratO.le ratR.zero (ratR.add (ratR.mul t2 (kt u σ τ A i j x)) (wt σ e A i j x)) := by
  have g := fun v => near_b (pq u σ i j x) (pq_n u hu σ i j x) (e i j x) (sm i j x) v
  have h1 := amg (vc (aa (fun i => Ts (u i) (σ i)) A i j) x) _ _ (e i j x) (e0 i j x) (g (vc (aa (fun i => Ts (u i) (σ i)) A j i) x))
  have h2 := amg (vc (Ts (u j) (σ j) (A i)) x) _ _ (e i j x) (e0 i j x) (g (vc (Ts (u j) (σ j) (Ts (u i) (σ i) (Rs (u j) (τ j) (A j)))) x))
  have n1 : nr ratR (vc (Ts (u j) (σ j) (A i)) x) = nr ratR (vc (A i) (σ j x)) := len (u j) (hu j) (σ j) (A i) x
  have n2 : nr ratR (vc (Ts (u i) (σ i) (A j)) x) = nr ratR (vc (A j) (σ i x)) := len (u i) (hu i) (σ i) (A j) x
  have n3 : nr ratR (vc (Ts (u j) (σ j) (Ts (u i) (σ i) (Rs (u j) (τ j) (A j)))) x) = nr ratR (vc (A j) (σ i x)) := by
    rw [len (u j) (hu j), len (u i) (hu i), lenR (u j) (hu j), cs i j x, ts]
  have b1 := ratO.mul_nonneg _ _ (e0 i j x) (par (vc (Ts (u i) (σ i) (A j)) x) (vc (A i) x))
  have b2 := ratO.mul_nonneg _ _ (e0 i j x) (par (vc (Ts (u j) (σ j) (A i)) x) (vc (A j) x))
  rw [n1, n3] at h2
  rw [n2] at b1
  rw [n1] at b2
  have a1 : vc (aa (fun i => Ts (u i) (σ i)) A i j) x = ad ratR (vc (Ts (u i) (σ i) (A j)) x) (vc (A i) x) := rfl
  have a2 : vc (aa (fun i => Ts (u i) (σ i)) A j i) x = ad ratR (vc (Ts (u j) (σ j) (A i)) x) (vc (A j) x) := rfl
  rw [← a1] at b1
  rw [← a2] at b2
  refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ h1 h2) (nn_add ratR ratO _ _ b1 b2)) ?_
  unfold kt wt gp
  generalize dot ratR (vc (aa (fun i => Ts (u i) (σ i)) A i j) x) _ = d1
  generalize dot ratR (vc (Ts (u j) (σ j) (A i)) x) _ = d2
  generalize nr ratR (vc (aa (fun i => Ts (u i) (σ i)) A i j) x) = z1
  generalize nr ratR (vc (aa (fun i => Ts (u i) (σ i)) A j i) x) = z2
  generalize nr ratR (vc (A j) (σ i x)) = z3
  generalize nr ratR (vc (A i) (σ j x)) = z4
  generalize nr ratR (vc (A i) x) = z5
  generalize nr ratR (vc (A j) x) = z6
  generalize e i j x = z7
  unfold h3 t2
  lib_ring

include ht hu cs hp st ts inv e0 sm in
/-- **the covariant Laplacian, with weights at the plaquettes** -/
theorem lapw (n : Nat) : ratO.le (ratR.mul t2 (ss n (fun i j => nm (s := s3 t) (df (fun i => Ts (u i) (σ i)) i (A j)))))
    (ratR.add (ratR.add (ss n (fun i j => nm (s := s3 t) (cc (fun i => Ts (u i) (σ i)) (fun i j => Ts (pq u σ i j) (fun x => x)) A i j))) (ratR.mul t2 (nm (s := s3 t) (dv (fun i => Rs (u i) (τ i)) n A))))
      (ss n (fun i j => t (wt σ e A i j)))) := by
  have h := hodgec (sm3 t ht) (fun i => Ts (u i) (σ i)) (fun i => Rs (u i) (τ i)) (fun i => ob t ht (u i) (hu i) (σ i) (τ i) (st i) (ts i) (inv i)) (fun i j => Ts (pq u σ i j) (fun x => x))
    (fun i j => Rs (pq u σ i j) (fun x => x)) (fun i j => ob t ht (pq u σ i j) (pq_n u hu σ i j) (fun x => x) (fun x => x) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl))
    (rel u hu σ cs) A n
  have k : ∀ i j, ratO.le ratR.zero (ratR.add (ratR.mul t2 (ratR.add (kc (s := s3 t) (fun i => Ts (u i) (σ i)) (fun i j => Ts (pq u σ i j) (fun x => x)) A i j)
      (kp (s := s3 t) (fun i => Ts (u i) (σ i)) (fun i => Rs (u i) (τ i)) (fun i j => Ts (pq u σ i j) (fun x => x)) i j (A j) (A i)))) (t (wt σ e A i j))) := fun i j => by
    have q := hp _ (fun x => pt u hu σ τ cs ts e e0 sm A i j x)
    have k1 : kc (s := s3 t) (fun i => Ts (u i) (σ i)) (fun i j => Ts (pq u σ i j) (fun x => x)) A i j =
        t (fun x => dot ratR (vc (aa (fun i => Ts (u i) (σ i)) A i j) x) (gp (pq u σ i j x) (vc (aa (fun i => Ts (u i) (σ i)) A j i) x))) := s3_dot t ht _ _
    have k2 : kp (s := s3 t) (fun i => Ts (u i) (σ i)) (fun i => Rs (u i) (τ i)) (fun i j => Ts (pq u σ i j) (fun x => x)) i j (A j) (A i) =
        t (fun x => dot ratR (vc (Ts (u j) (σ j) (A i)) x) (gp (pq u σ i j x) (vc (Ts (u j) (σ j) (Ts (u i) (σ i) (Rs (u j) (τ j) (A j)))) x))) :=
      (CurvHodge.s_cm (sm3 t ht) _ _).trans (s3_dot t ht _ _)
    rw [k1, k2, ← ht.ad, ← ht.ml, ← ht.ad]
    exact q
  have q := su_nn n _ (fun i => su_nn n _ (fun j => k i j))
  have q' : ratO.le ratR.zero (ss n (fun i j => ratR.add (ratR.mul t2 (ratR.add (kc (s := s3 t) (fun i => Ts (u i) (σ i)) (fun i j => Ts (pq u σ i j) (fun x => x)) A i j)
      (kp (s := s3 t) (fun i => Ts (u i) (σ i)) (fun i => Rs (u i) (τ i)) (fun i j => Ts (pq u σ i j) (fun x => x)) i j (A j) (A i)))) (t (wt σ e A i j)))) := q
  rw [ss_ad, ss_ml] at q'
  rw [h]
  refine of_cert ratR ratO _ _ _ q' ?_
  generalize ss n (fun i j => nm (s := s3 t) (df (fun i => Ts (u i) (σ i)) i (A j))) = z1
  generalize ss n (fun i j => ratR.add (kc (s := s3 t) (fun i => Ts (u i) (σ i)) (fun i j => Ts (pq u σ i j) (fun x => x)) A i j) (kp (s := s3 t) (fun i => Ts (u i) (σ i)) (fun i => Rs (u i) (τ i)) (fun i j => Ts (pq u σ i j) (fun x => x)) i j (A j) (A i))) = z2
  generalize ss n (fun i j => t (wt σ e A i j)) = z3
  lib_ring
end

end CurvWt
#print axioms CurvWt.vp
#print axioms CurvWt.nu
#print axioms CurvWt.len
#print axioms CurvWt.lenR
#print axioms CurvWt.par
#print axioms CurvWt.pt
#print axioms CurvWt.lapw
