/-
  ym/PlaqBack — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47m-9b2, route d5, part 2): ym/PlaqQuad around a configuration
  whose plaquettes are not trivial.
  The three holonomies of a slice need not commute, so in the chart of ym/FlatChart the configuration with y = 1 has plaquettes P₀ ≠ 1.  Let
  |P₀ − 1| ≤ p, let the links be displaced by |g_l − 1| ≤ b, X the covariant curl, D = 2 (1 − re P) the defect after the displacement.
    idb       P − 1 = X + (P₀ − 1) + (W − 1 − X) + (W − 1)(P₀ − 1), where P = W P₀
    core      **|P − 1 − (X + (P₀ − 1))| ≤ 16 b² + 4 b p**
    up, lo    **s D ≤ (s + s²) |X + (P₀ − 1)|² + (1 + s)(16 b² + 4 b p)², and the same with the two squares exchanged**
    sup, slo  the same for the sum over a list of plaquettes with |P₀ − 1| ≤ p
    left      y_l B_l is the displacement of B_l to the right by the conjugate of y_l, of the same size: the form of the chart
  The quadratic form has a linear term from the background: its centre moves with the holonomies.  This is not removed here.
  Over every ordered commutative ring with Rt.  Lean 4 core only, no axioms.
-/
import ym.PlaqQuad

namespace PlaqBack

open YMChain QBinom UVRec TwistGap SheetSum RectStokes PathShift PlaqMove FlatStep CurlMove
open SU2Char (cN)
open GaussSum (sm)
open PlaqQuad (cross bk qn_sw dfp hh_sm sums)

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

/-- the distance from the first order -/
theorem idb (w p x : H4 R) : qa K (m1 K (qm K w p)) (qg K (qa K x (m1 K p))) = qa K (qa K (m1 K w) (qg K x)) (qm K (m1 K w) (m1 K p)) := by
  apply h4_ext <;>
  · cases w with | mk w0 v =>
    cases v
    cases p with | mk p0 u =>
    cases u
    cases x with | mk x0 t =>
    cases t
    simp only [m1, qa, qg, qo, qm, dot, cr, sc, ad, ng]
    lib_ring

/-- the size of the error -/
def e1 (b p : R) : R := K.add (K.mul (cN K 16) (K.mul b b)) (K.mul (K.mul (cN K 4) b) p)
def er (s b p : R) : R := K.mul (K.add K.one s) (K.mul (e1 K b p) (e1 K b p))

section
variable {A : Type} (rt : Rt K O) (h1 : O.le K.zero K.one) (s : R) (s0 : O.le K.zero s) (b p : R) (b0 : O.le K.zero b)
  (x g : A → H4 R) (ux : ∀ l, qn K (x l) = K.one) (hg : ∀ l, Sm K O b (g l))

/-- the first order with the background -/
def fo (q : A × A × A × A) : H4 R := qa K (cu K (hh K x g q)) (m1 K (plq K x q))
/-- its square -/
def cub (q : A × A × A × A) : R := qn K (fo K x g q)

theorem plq_un (z : A → H4 R) (uz : ∀ l, qn K (z l) = K.one) (q : A × A × A × A) : qn K (plq K z q) = K.one :=
  un_mul K _ _ (un_mul K _ _ (un_mul K _ _ (uz _) (uz _)) (by rw [qn_qc]; exact uz _)) (by rw [qn_qc]; exact uz _)

include rt h1 b0 ux hg in
/-- **the defect is a square, and its distance from the first order** -/
theorem core (q : A × A × A × A) (f : Nb K O (m1 K (plq K x q)) p) : dfp K x g q = qn K (m1 K (plq K (mv K x g) q)) ∧
    O.le (qn K (qa K (m1 K (plq K (mv K x g) q)) (qg K (fo K x g q)))) (K.mul (e1 K b p) (e1 K b p)) := by
  have H := hh_sm K O b x g ux hg q
  have um : ∀ l, qn K (mv K x g l) = K.one := fun l => un_mul K _ _ (ux l) (hg l).un
  obtain ⟨n1, n2⟩ := first K O rt h1 b b0 (hh K x g q) H
  refine ⟨(qn_m1 K _ (plq_un K _ um q)).symm, ?_⟩
  have t := nb_add K O rt _ _ _ _ n2 (nb_mul K O _ _ _ _ n1 f)
  rw [← idb, wa_hh K x g ux q] at t
  exact t.2

include rt h1 s0 b0 ux hg in
/-- **the defect from above** -/
theorem up (q : A × A × A × A) (f : Nb K O (m1 K (plq K x q)) p) :
    O.le (K.mul s (dfp K x g q)) (K.add (K.mul (K.add s (K.mul s s)) (cub K x g q)) (er K s b p)) := by
  obtain ⟨e, d⟩ := core K O rt h1 b p b0 x g ux hg q f
  have c := cross K O s (fo K x g q) (qa K (m1 K (plq K (mv K x g) q)) (qg K (fo K x g q)))
  rw [bk, ← e] at c
  have d' := O.mul_nonneg _ _ (nn_add K O _ _ h1 s0) (to_sub K O _ _ d)
  refine O.le_trans _ _ _ c (of_cert K O _ _ _ d' ?_)
  unfold er cub
  generalize qn K (qa K (m1 K (plq K (mv K x g) q)) (qg K (fo K x g q))) = z
  generalize qn K (fo K x g q) = y
  generalize e1 K b p = c
  lib_ring

include rt h1 s0 b0 ux hg in
/-- **the defect from below** -/
theorem lo (q : A × A × A × A) (f : Nb K O (m1 K (plq K x q)) p) :
    O.le (K.mul s (cub K x g q)) (K.add (K.mul (K.add s (K.mul s s)) (dfp K x g q)) (er K s b p)) := by
  obtain ⟨e, d⟩ := core K O rt h1 b p b0 x g ux hg q f
  have c := cross K O s (m1 K (plq K (mv K x g) q)) (qa K (fo K x g q) (qg K (m1 K (plq K (mv K x g) q))))
  rw [bk, ← e, qn_sw] at c
  have d' := O.mul_nonneg _ _ (nn_add K O _ _ h1 s0) (to_sub K O _ _ d)
  refine O.le_trans _ _ _ c (of_cert K O _ _ _ d' ?_)
  unfold er
  generalize qn K (qa K (m1 K (plq K (mv K x g) q)) (qg K (fo K x g q))) = z
  generalize dfp K x g q = y
  generalize e1 K b p = c
  lib_ring

include rt h1 s0 b0 ux hg in
/-- **the action from above** -/
theorem sup (P : List (A × A × A × A)) (f : ∀ q, q ∈ P → Nb K O (m1 K (plq K x q)) p) :
    O.le (K.mul s (sm K (dfp K x g) P)) (K.add (K.mul (K.add s (K.mul s s)) (sm K (cub K x g) P)) (K.mul (cN K P.length) (er K s b p))) :=
  sums K O _ _ _ _ _ P (fun q hq => up K O rt h1 s s0 b p b0 x g ux hg q (f q hq))

include rt h1 s0 b0 ux hg in
/-- **the action from below** -/
theorem slo (P : List (A × A × A × A)) (f : ∀ q, q ∈ P → Nb K O (m1 K (plq K x q)) p) :
    O.le (K.mul s (sm K (cub K x g) P)) (K.add (K.mul (K.add s (K.mul s s)) (sm K (dfp K x g) P)) (K.mul (cN K P.length) (er K s b p))) :=
  sums K O _ _ _ _ _ P (fun q hq => lo K O rt h1 s s0 b p b0 x g ux hg q (f q hq))
end

section
variable {A : Type}

/-- the displacement to the right -/
def rd (B y : A → H4 R) (l : A) : H4 R := cj K (qc K (B l)) (y l)

/-- **the form of the chart** -/
theorem left (B y : A → H4 R) (uB : ∀ l, qn K (B l) = K.one) (l : A) : mv K B (rd K B y) l = qm K (y l) (B l) := by
  show qm K (B l) (qm K (qm K (qc K (B l)) (y l)) (qc K (qc K (B l)))) = _
  rw [TorusComb.qcc, ← qm_assoc, ← qm_assoc, inv_r K _ (uB l), one_qm]

theorem left_sm (b : R) (B y : A → H4 R) (uB : ∀ l, qn K (B l) = K.one) (hy : ∀ l, Sm K O b (y l)) (l : A) : Sm K O b (rd K B y l) :=
  sm_cj K O b _ _ (by rw [qn_qc]; exact uB l) (hy l)
end

end PlaqBack
#print axioms PlaqBack.idb
#print axioms PlaqBack.plq_un
#print axioms PlaqBack.core
#print axioms PlaqBack.up
#print axioms PlaqBack.lo
#print axioms PlaqBack.sup
#print axioms PlaqBack.slo
#print axioms PlaqBack.left
#print axioms PlaqBack.left_sm
