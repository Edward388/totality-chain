/-
  ym/CovShift — T45, CL1-b3 (Band0, the change of the loss in β, step 47m-17l12c): the covariant shifts of a configuration satisfy the hypotheses of ym/CurvHodge.
  A field has three components at every site.  For unit quaternions u_i(x) and commuting bijections σ_i of the sites, (U_i f)(x) = u_i(x) f(σ_i x) u_i(x)*.
    ob       U_i is invertible and keeps the length, for a sum over the sites which does not change under σ_i
    rel      **U_i U_j = P_ij U_j U_i, P_ij the rotation by the plaquette u_i(x) u_j(σ_i x) (u_j(x) u_i(σ_j x))***
    near     |v − p v p*|² = 4 |Im p × v|² for a unit quaternion p
    curv     **if 4 |Im p|² ≤ ε² for every plaquette p, then the hypothesis Cv ε of CurvHodge.low holds**
    lap      **so 2 Σ|d_i A_j|² ≤ Σ|curl|² + 2 |div|² + 5 ε Σ (|A_i|² + |A_j|²) for such a configuration**, uniformly in the size of the box
  It says nothing about configurations with large plaquettes.  BandPlaq.PlaqB, Band0 and T45 stay open.
  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.CurvHodge
import ym.CurlVar
import ym.DiaMag

namespace CovShift

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open TwistGap SheetSum CurlOp CurlVar OrthSys CurvHodge UVRec CellLoss
open OpHodge (df db dv nm t2)
open RectStokes (qm_assoc qc_qm qn_qc inv_r qm_one)

/-- the three components -/
inductive C3 where
  | a | b | c

section
variable {S : Type}

/-- the vector of a field at a site -/
def vc (f : S × C3 → Q) (x : S) : V3 Q := ⟨f (x, C3.a), f (x, C3.b), f (x, C3.c)⟩
/-- the components of a vector -/
def pk (v : V3 Q) : C3 → Q
  | C3.a => v.x
  | C3.b => v.y
  | C3.c => v.z

theorem pk_vc (f : S × C3 → Q) (x : S) : ∀ k, pk (vc f x) k = f (x, k)
  | C3.a => rfl
  | C3.b => rfl
  | C3.c => rfl
theorem pk_ad (u v : V3 Q) : ∀ k, pk (ad ratR u v) k = ratR.add (pk u k) (pk v k)
  | C3.a => rfl
  | C3.b => rfl
  | C3.c => rfl
theorem pk_sc (t : Q) (v : V3 Q) : ∀ k, pk (sc ratR t v) k = ratR.mul t (pk v k)
  | C3.a => rfl
  | C3.b => rfl
  | C3.c => rfl
theorem vc_ex (f g : S × C3 → Q) (h : ∀ z, f z = g z) (x : S) : vc f x = vc g x := by
  unfold vc
  rw [h, h, h]

theorem rv_sc (q : H4 Q) (t : Q) (v : V3 Q) : rv q (sc ratR t v) = sc ratR t (rv q v) := by
  cases q with | mk q0 qv =>
  cases qv with | mk q1 q2 q3 =>
  cases v with | mk a b c =>
  apply v3_ext <;>
  · dsimp only [rv, qm, qc, dot, cr, ad, sc, ng]
    lib_ring

/-- the adjoint of a rotation -/
theorem rv_dl (q : H4 Q) (v w : V3 Q) : dot ratR (rv q v) w = dot ratR v (rv (qc ratR q) w) := by
  cases q with | mk q0 qv =>
  cases qv with | mk q1 q2 q3 =>
  cases v with | mk a b c =>
  cases w with | mk a' b' c' =>
  dsimp only [rv, qm, qc, dot, cr, ad, sc, ng]
  lib_ring

theorem rv_i (q : H4 Q) (h : qn ratR q = ratR.one) (v : V3 Q) : rv q (rv (qc ratR q) v) = v := by
  rw [← rv_mul, inv_r ratR q h, rv_o]
theorem rv_j (q : H4 Q) (h : qn ratR q = ratR.one) (v : V3 Q) : rv (qc ratR q) (rv q v) = v := by
  rw [← rv_mul, lq q h, rv_o]

/-- the covariant shift -/
def Ts (u : S → H4 Q) (σ : S → S) (f : S × C3 → Q) (z : S × C3) : Q := pk (rv (u z.1) (vc f (σ z.1))) z.2
/-- its inverse -/
def Rs (u : S → H4 Q) (τ : S → S) (f : S × C3 → Q) (z : S × C3) : Q := pk (rv (qc ratR (u (τ z.1))) (vc f (τ z.1))) z.2

/-- a linear map of this kind -/
theorem ln_g (u : S → H4 Q) (σ : S → S) : Ln (Ts u σ) := ⟨fun f g h z => by
    unfold Ts
    rw [vc_ex f g h], fun c f g z => by
    show pk (rv (u z.1) (ad ratR (sc ratR c (vc f (σ z.1))) (vc g (σ z.1)))) z.2 = _
    rw [rv_ad, rv_sc, pk_ad, pk_sc]
    rfl⟩

variable (t : (S → Q) → Q) (ht : Sm t)

/-- the sum over the sites and the components -/
def s3 (f : S × C3 → Q) : Q := t (fun x => ratR.add (ratR.add (f (x, C3.a)) (f (x, C3.b))) (f (x, C3.c)))

include ht in
theorem sm3 : Sm (s3 t) := ⟨fun f g h => ht.ex _ _ (fun x => by rw [h, h, h]), fun f g => by
    unfold s3
    rw [← ht.ad]
    exact ht.ex _ _ (fun x => by
      dsimp only
      lib_ring), fun c f => by
    unfold s3
    rw [← ht.ml]
    exact ht.ex _ _ (fun x => by
      dsimp only
      lib_ring)⟩

include ht in
theorem s3_dot (f g : S × C3 → Q) : s3 t (fun z => ratR.mul (f z) (g z)) = t (fun x => dot ratR (vc f x) (vc g x)) := ht.ex _ _ (fun _ => rfl)

include ht in
/-- **the shift keeps the length** -/
theorem ob (u : S → H4 Q) (hu : ∀ x, qn ratR (u x) = ratR.one) (σ τ : S → S) (st : ∀ x, σ (τ x) = x) (ts : ∀ x, τ (σ x) = x) (inv : ∀ f : S → Q, t (fun x => f (σ x)) = t f) :
    Ob (s3 t) (s3 t) (Ts u σ) (Rs u τ) ratR.one := ⟨ln_g u σ, ln_g (fun x => qc ratR (u (τ x))) τ, fun c z => by
    show pk (rv (u z.1) (rv (qc ratR (u (τ (σ z.1)))) (vc c (τ (σ z.1))))) z.2 = c z
    rw [ts, rv_i _ (hu _), pk_vc], fun g z => by
    show pk (rv (qc ratR (u (τ z.1))) (rv (u (τ z.1)) (vc g (σ (τ z.1))))) z.2 = g z
    rw [st, rv_j _ (hu _), pk_vc], fun g c => by
    rw [s3_dot t ht, s3_dot t ht, ratR.one_mul, ← inv (fun y => dot ratR (vc g y) (vc (Rs u τ c) y))]
    refine ht.ex _ _ (fun x => ?_)
    show dot ratR (rv (u x) (vc g (σ x))) (vc c x) = dot ratR (vc g (σ x)) (rv (qc ratR (u (τ (σ x)))) (vc c (τ (σ x))))
    rw [ts, rv_dl]⟩

variable (u : Nat → S → H4 Q) (hu : ∀ i x, qn ratR (u i x) = ratR.one) (σ τ : Nat → S → S) (cs : ∀ i j x, σ i (σ j x) = σ j (σ i x))

/-- **the plaquette** -/
def pq (i j : Nat) (x : S) : H4 Q := qm ratR (qm ratR (u i x) (u j (σ i x))) (qc ratR (qm ratR (u j x) (u i (σ j x))))

include hu in
theorem pq_n (i j : Nat) (x : S) : qn ratR (pq u σ i j x) = ratR.one :=
  un2 _ _ (un2 _ _ (hu _ _) (hu _ _)) ((qn_qc ratR _).trans (un2 _ _ (hu _ _) (hu _ _)))

include hu cs in
/-- **two shifts and the plaquette** -/
theorem rel (i j : Nat) (f : S × C3 → Q) (z : S × C3) : Ts (u i) (σ i) (Ts (u j) (σ j) f) z = Ts (pq u σ i j) (fun x => x) (Ts (u j) (σ j) (Ts (u i) (σ i) f)) z := by
  show pk (rv (u i z.1) (rv (u j (σ i z.1)) (vc f (σ j (σ i z.1))))) z.2 = pk (rv (pq u σ i j z.1) (rv (u j z.1) (rv (u i (σ j z.1)) (vc f (σ i (σ j z.1)))))) z.2
  have h := lq (qm ratR (u j z.1) (u i (σ j z.1))) (un2 _ _ (hu _ _) (hu _ _))
  rw [cs i j, ← rv_mul (u i z.1), ← rv_mul (u j z.1), ← rv_mul (pq u σ i j z.1)]
  unfold pq
  rw [qm_assoc ratR (qm ratR (u i z.1) (u j (σ i z.1))), h, qm_one]

/-! ## small plaquettes -/

theorem near (p : H4 Q) (h : qn ratR p = ratR.one) (v : V3 Q) :
    nr ratR (ad ratR v (ng ratR (rv p v))) = ratR.mul (ratR.mul t2 t2) (nr ratR (cr ratR p.v v)) := by
  have k : nr ratR (ad ratR (sc ratR (qn ratR p) v) (ng ratR (rv p v))) = ratR.mul (qn ratR p) (ratR.mul (ratR.mul t2 t2) (nr ratR (cr ratR p.v v))) := by
    cases p with | mk p0 pw =>
    cases pw with | mk p1 p2 p3 =>
    cases v with | mk x y z =>
    dsimp only [rv, qm, qc, qn, nr, dot, cr, ad, sc, ng, t2]
    lib_ring
  have o : sc ratR ratR.one v = v := by
    cases v with | mk x y z =>
    apply v3_ext <;> exact ratR.one_mul _
  rw [h, o, ratR.one_mul] at k
  exact k

theorem nr_nn (w : V3 Q) : ratO.le ratR.zero (nr ratR w) := nn_add ratR ratO _ _ (nn_add ratR ratO _ _ (SphPos.sq0 w.x) (SphPos.sq0 w.y)) (SphPos.sq0 w.z)

theorem near_b (p : H4 Q) (h : qn ratR p = ratR.one) (ε : Q) (hε : ratO.le (ratR.mul (ratR.mul t2 t2) (nr ratR p.v)) (ratR.mul ε ε)) (v : V3 Q) :
    ratO.le (nr ratR (ad ratR v (ng ratR (rv p v)))) (ratR.mul (ratR.mul ε ε) (nr ratR v)) := by
  rw [near p h v]
  have l := TwistGap.lagr ratR p.v v
  have a := ratO.mul_nonneg _ _ (UVRec.to_sub ratR ratO _ _ hε) (nr_nn v)
  have b := ratO.mul_nonneg _ _ (SphPos.sq0 t2) (SphPos.sq0 (dot ratR p.v v))
  have k : nr ratR (cr ratR p.v v) = ratR.add (ratR.mul (nr ratR p.v) (nr ratR v)) (ratR.neg (ratR.mul (dot ratR p.v v) (dot ratR p.v v))) := by
    rw [l]
    generalize ratR.mul (dot ratR p.v v) (dot ratR p.v v) = x
    generalize nr ratR (cr ratR p.v v) = y
    lib_ring
  rw [k]
  refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ a b) ?_
  generalize nr ratR p.v = x
  generalize nr ratR v = y
  generalize dot ratR p.v v = z
  generalize t2 = w
  lib_ring

/-- 2 ⟨f, h⟩ ≥ − ε (|f|² + |g|²) when |h| ≤ ε |g| -/
theorem amg (f g h : V3 Q) (ε : Q) (e0 : ratO.le ratR.zero ε) (hh : ratO.le (nr ratR h) (ratR.mul (ratR.mul ε ε) (nr ratR g))) :
    ratO.le ratR.zero (ratR.add (ratR.mul ε (ratR.add (nr ratR f) (nr ratR g))) (ratR.mul t2 (dot ratR f h))) := by
  have l := TwistGap.lagr ratR f h
  have a := ratO.mul_nonneg _ _ (nr_nn f) (UVRec.to_sub ratR ratO _ _ hh)
  have b := ratO.mul_nonneg _ _ (SphPos.sq0 ε) (SphPos.sq0 (ratR.add (nr ratR f) (ratR.neg (nr ratR g))))
  have k : nr ratR (cr ratR f h) = ratR.add (ratR.mul (nr ratR f) (nr ratR h)) (ratR.neg (ratR.mul (dot ratR f h) (dot ratR f h))) := by
    rw [l]
    generalize ratR.mul (dot ratR f h) (dot ratR f h) = x
    generalize nr ratR (cr ratR f h) = y
    lib_ring
  have c := nr_nn (cr ratR f h)
  rw [k] at c
  have c4 := ratO.mul_nonneg _ _ (SphPos.sq0 t2) c
  have a4 := ratO.mul_nonneg _ _ (SphPos.sq0 t2) a
  have m := DiaMag.sqle (ratR.neg (ratR.mul t2 (dot ratR f h))) (ratR.mul ε (ratR.add (nr ratR f) (nr ratR g))) (ratO.mul_nonneg _ _ e0 (nn_add ratR ratO _ _ (nr_nn f) (nr_nn g))) (by
    refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ c4 a4) b) ?_
    generalize nr ratR f = x
    generalize nr ratR g = y
    generalize nr ratR h = z
    generalize dot ratR f h = d
    unfold t2
    lib_ring)
  refine of_cert ratR ratO _ _ _ (UVRec.to_sub ratR ratO _ _ m) ?_
  generalize dot ratR f h = d
  generalize nr ratR f = x
  generalize nr ratR g = y
  generalize t2 = w
  lib_ring

variable (hp : ∀ f : S → Q, (∀ x, ratO.le ratR.zero (f x)) → ratO.le ratR.zero (t f)) (ε : Q) (e0 : ratO.le ratR.zero ε)
  (sm : ∀ i j x, ratO.le (ratR.mul (ratR.mul t2 t2) (nr ratR (pq u σ i j x).v)) (ratR.mul ε ε))

include ht hu hp e0 sm in
/-- **small plaquettes give a small curvature** -/
theorem curv : Cv (s := s3 t) (fun i j => Ts (pq u σ i j) (fun x => x)) ε := fun i j f g => by
  have q := hp (fun x => ratR.add (ratR.mul ε (ratR.add (nr ratR (vc f x)) (nr ratR (vc g x)))) (ratR.mul t2 (dot ratR (vc f x) (ad ratR (vc g x) (ng ratR (rv (pq u σ i j x) (vc g x)))))))
    (fun x => amg _ _ _ ε e0 (near_b _ (pq_n u hu σ i j x) ε (sm i j x) _))
  rw [ht.ad, ht.ml, ht.ml, ht.ad] at q
  have k1 : nm (s := s3 t) f = t (fun x => nr ratR (vc f x)) := s3_dot t ht f f
  have k2 : nm (s := s3 t) g = t (fun x => nr ratR (vc g x)) := s3_dot t ht g g
  have k3 : s3 t (fun z => ratR.mul (f z) (Gc (fun i j => Ts (pq u σ i j) (fun x => x)) i j g z)) = t (fun x => dot ratR (vc f x) (ad ratR (vc g x) (ng ratR (rv (pq u σ i j x) (vc g x))))) := s3_dot t ht f _
  rw [k1, k2, k3]
  exact q

include hp in
theorem hp3 (f : S × C3 → Q) (h : ∀ z, ratO.le ratR.zero (f z)) : ratO.le ratR.zero (s3 t f) := hp _ (fun _ => nn_add ratR ratO _ _ (nn_add ratR ratO _ _ (h _) (h _)) (h _))

variable (st : ∀ i x, σ i (τ i x) = x) (ts : ∀ i x, τ i (σ i x) = x) (inv : ∀ i (f : S → Q), t (fun x => f (σ i x)) = t f)

include ht hu cs hp e0 sm st ts inv in
/-- **the covariant Laplacian from the curl and the divergence** -/
theorem lap (A : Nat → S × C3 → Q) (n : Nat) : ratO.le (ratR.mul t2 (ss n (fun i j => nm (s := s3 t) (df (fun i => Ts (u i) (σ i)) i (A j)))))
    (ratR.add (ratR.add (ss n (fun i j => nm (s := s3 t) (cc (fun i => Ts (u i) (σ i)) (fun i j => Ts (pq u σ i j) (fun x => x)) A i j))) (ratR.mul t2 (nm (s := s3 t) (dv (fun i => Rs (u i) (τ i)) n A))))
      (ratR.mul (ratR.mul t5 ε) (ss n (fun i j => ratR.add (nm (s := s3 t) (A i)) (nm (s := s3 t) (A j)))))) :=
  low (sm3 t ht) (fun i => Ts (u i) (σ i)) (fun i => Rs (u i) (τ i)) (fun i => ob t ht (u i) (hu i) (σ i) (τ i) (st i) (ts i) (inv i)) (fun i j => Ts (pq u σ i j) (fun x => x))
    (fun i j => Rs (pq u σ i j) (fun x => x)) (fun i j => ob t ht (pq u σ i j) (pq_n u hu σ i j) (fun x => x) (fun x => x) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl))
    (rel u hu σ cs) A n (hp3 t hp) ε e0 (curv t ht u hu σ hp ε e0 sm)
end

end CovShift
#print axioms CovShift.pk_vc
#print axioms CovShift.pk_ad
#print axioms CovShift.pk_sc
#print axioms CovShift.vc_ex
#print axioms CovShift.rv_sc
#print axioms CovShift.rv_dl
#print axioms CovShift.rv_i
#print axioms CovShift.rv_j
#print axioms CovShift.ln_g
#print axioms CovShift.sm3
#print axioms CovShift.s3_dot
#print axioms CovShift.ob
#print axioms CovShift.pq_n
#print axioms CovShift.rel
#print axioms CovShift.near
#print axioms CovShift.nr_nn
#print axioms CovShift.near_b
#print axioms CovShift.amg
#print axioms CovShift.curv
#print axioms CovShift.hp3
#print axioms CovShift.lap
