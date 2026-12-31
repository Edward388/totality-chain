/-
  ym/PlaqQuad — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47m-9b2, route d5, part 1): the defect of a plaquette near a flat
  configuration is the square of the covariant curl, from both sides.
  x is a configuration with trivial plaquette p, the links are displaced to x_l g_l with |g_l − 1| ≤ b, and X = curl of the displacements
  (ym/CurlMove), a sum of four conjugates.  D = 2 (1 − re P) is the defect of the new plaquette.
    cross     s |a + e|² ≤ (s + s²) |a|² + (1 + s) |e|², exactly with the remainder |s a − e|²
    up, lo    **s D ≤ (s + s²) |X|² + (1 + s) (16 b²)² and s |X|² ≤ (s + s²) D + (1 + s) (16 b²)² for every s ≥ 0**
    sup, slo  the same for the sum over a list of plaquettes which are trivial for x
  So the action is, up to the factor 1 + s, a quadratic form in the displacements, and the error is of fourth order in b.  The coefficients of the
  form depend on the flat configuration x.  Over every ordered commutative ring with Rt.  Lean 4 core only, no axioms.
-/
import ym.CurlMove
import ym.CellLoss

namespace PlaqQuad

open YMChain QBinom UVRec TwistGap SheetSum RectStokes PathShift PlaqMove FlatStep CurlMove
open SU2Char (cN)
open GaussSum (sm)

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem qn0 (q : H4 R) : O.le K.zero (qn K q) := nn_add K O _ _ (TwistGap.sq0 K O _) (nr0 K O q.v)

/-- **the square of a sum** -/
theorem cross (s : R) (a e : H4 R) : O.le (K.mul s (qn K (qa K a e))) (K.add (K.mul (K.add s (K.mul s s)) (qn K a)) (K.mul (K.add K.one s) (qn K e))) := by
  refine of_cert K O _ _ _ (qn0 K O ⟨K.add (K.mul s a.w) (K.neg e.w), ⟨K.add (K.mul s a.v.x) (K.neg e.v.x), K.add (K.mul s a.v.y) (K.neg e.v.y), K.add (K.mul s a.v.z) (K.neg e.v.z)⟩⟩) ?_
  cases a with | mk a0 v =>
  cases v
  cases e with | mk e0 u =>
  cases u
  dsimp only [qn, qa, nr, dot, ad]
  lib_ring

/-- Y from X and the difference -/
theorem bk (x y : H4 R) : qa K x (qa K y (qg K x)) = y := by
  apply h4_ext <;>
  · cases x with | mk x0 v =>
    cases v
    cases y with | mk y0 u =>
    cases u
    dsimp only [qa, qg, ad, ng]
    lib_ring

/-- the difference with the other sign -/
theorem qn_sw (x y : H4 R) : qn K (qa K x (qg K y)) = qn K (qa K y (qg K x)) := by
  cases x with | mk x0 v =>
  cases v
  cases y with | mk y0 u =>
  cases u
  dsimp only [qn, qa, qg, nr, dot, ad, ng]
  lib_ring

/-- the error -/
def er (s b : R) : R := K.mul (K.add K.one s) (K.mul (K.mul (cN K 16) (K.mul b b)) (K.mul (cN K 16) (K.mul b b)))

section
variable {A : Type} (rt : Rt K O) (h1 : O.le K.zero K.one) (s : R) (s0 : O.le K.zero s) (b : R) (b0 : O.le K.zero b)
  (x g : A → H4 R) (ux : ∀ l, qn K (x l) = K.one) (hg : ∀ l, Sm K O b (g l))

/-- the defect of the displaced plaquette -/
def dfp (p : A × A × A × A) : R := K.add (K.add K.one (K.neg (pl K (mv K x g) p))) (K.add K.one (K.neg (pl K (mv K x g) p)))
/-- the square of the curl -/
def cur (p : A × A × A × A) : R := qn K (cu K (hh K x g p))

include ux hg in
theorem hh_sm (p : A × A × A × A) : ∀ h, h ∈ hh K x g p → Sm K O b h := fun h hh' => by
  have ab := un_mul K _ _ (ux p.1) (ux p.2.1)
  have u3 : qn K (qc K (x p.2.2.1)) = K.one := by rw [qn_qc]; exact ux _
  cases hh' with
  | head => exact sm_cj K O b _ _ (un_mul K _ _ ab u3) (sm_qc K O b _ (hg _))
  | tail _ hh' =>
    cases hh' with
    | head => exact sm_cj K O b _ _ ab (sm_qc K O b _ (hg _))
    | tail _ hh' =>
      cases hh' with
      | head => exact sm_cj K O b _ _ ab (hg _)
      | tail _ hh' =>
        cases hh' with
        | head => exact sm_cj K O b _ _ (ux _) (hg _)
        | tail _ hh' => exact nomatch hh'

include rt h1 b0 ux hg in
/-- the defect is a square, and its distance from the curl -/
theorem core (p : A × A × A × A) (f : plq K x p = qo K) : dfp K x g p = qn K (m1 K (wa K (hh K x g p))) ∧
    O.le (qn K (qa K (m1 K (wa K (hh K x g p))) (qg K (cu K (hh K x g p))))) (K.mul (K.mul (cN K 16) (K.mul b b)) (K.mul (cN K 16) (K.mul b b))) := by
  have H := hh_sm K O b x g ux hg p
  refine ⟨?_, (first K O rt h1 b b0 (hh K x g p) H).2.2⟩
  have e := wa_hh K x g ux p
  rw [f, qm_one] at e
  rw [qn_m1 K _ (wa_un K O b _ H), e]
  rfl

include rt h1 s0 b0 ux hg in
/-- **the defect from above** -/
theorem up (p : A × A × A × A) (f : plq K x p = qo K) : O.le (K.mul s (dfp K x g p)) (K.add (K.mul (K.add s (K.mul s s)) (cur K x g p)) (er K s b)) := by
  obtain ⟨e, d⟩ := core K O rt h1 b b0 x g ux hg p f
  have c := cross K O s (cu K (hh K x g p)) (qa K (m1 K (wa K (hh K x g p))) (qg K (cu K (hh K x g p))))
  rw [bk, ← e] at c
  have d' := O.mul_nonneg _ _ (nn_add K O _ _ h1 s0) (to_sub K O _ _ d)
  refine O.le_trans _ _ _ c (of_cert K O _ _ _ d' ?_)
  unfold er cur
  generalize qn K (qa K (m1 K (wa K (hh K x g p))) (qg K (cu K (hh K x g p)))) = z
  generalize qn K (cu K (hh K x g p)) = y
  generalize K.mul (cN K 16) (K.mul b b) = c
  lib_ring

include rt h1 s0 b0 ux hg in
/-- **the defect from below** -/
theorem lo (p : A × A × A × A) (f : plq K x p = qo K) : O.le (K.mul s (cur K x g p)) (K.add (K.mul (K.add s (K.mul s s)) (dfp K x g p)) (er K s b)) := by
  obtain ⟨e, d⟩ := core K O rt h1 b b0 x g ux hg p f
  have c := cross K O s (m1 K (wa K (hh K x g p))) (qa K (cu K (hh K x g p)) (qg K (m1 K (wa K (hh K x g p)))))
  rw [bk, ← e, qn_sw] at c
  have d' := O.mul_nonneg _ _ (nn_add K O _ _ h1 s0) (to_sub K O _ _ d)
  refine O.le_trans _ _ _ c (of_cert K O _ _ _ d' ?_)
  unfold er
  generalize qn K (qa K (m1 K (wa K (hh K x g p))) (qg K (cu K (hh K x g p)))) = z
  generalize dfp K x g p = y
  generalize K.mul (cN K 16) (K.mul b b) = c
  lib_ring

/-- a sum of inequalities of this form -/
theorem sums (F G : A × A × A × A → R) (c c' ε : R) : ∀ P : List (A × A × A × A), (∀ p, p ∈ P → O.le (K.mul c (F p)) (K.add (K.mul c' (G p)) ε)) →
    O.le (K.mul c (sm K F P)) (K.add (K.mul c' (sm K G P)) (K.mul (cN K P.length) ε))
  | [], _ => of_cert K O _ _ _ (O.le_refl K.zero) (by
    show K.add (K.add (K.mul c' K.zero) (K.mul K.zero ε)) (K.neg (K.mul c K.zero)) = K.zero
    lib_ring)
  | p :: P, h => of_cert K O _ _ _ (nn_add K O _ _ (to_sub K O _ _ (h p (List.Mem.head _))) (to_sub K O _ _ (sums F G c c' ε P (fun q hq => h q (List.Mem.tail _ hq))))) (by
    show K.add (K.add (K.mul c' (K.add (G p) (sm K G P))) (K.mul (K.add K.one (cN K P.length)) ε)) (K.neg (K.mul c (K.add (F p) (sm K F P)))) = _
    generalize sm K F P = f
    generalize sm K G P = g
    generalize cN K P.length = n
    lib_ring)

include rt h1 s0 b0 ux hg in
/-- **the action from above** -/
theorem sup (P : List (A × A × A × A)) (f : ∀ p, p ∈ P → plq K x p = qo K) :
    O.le (K.mul s (sm K (dfp K x g) P)) (K.add (K.mul (K.add s (K.mul s s)) (sm K (cur K x g) P)) (K.mul (cN K P.length) (er K s b))) :=
  sums K O _ _ _ _ _ P (fun p hp => up K O rt h1 s s0 b b0 x g ux hg p (f p hp))

include rt h1 s0 b0 ux hg in
/-- **the action from below** -/
theorem slo (P : List (A × A × A × A)) (f : ∀ p, p ∈ P → plq K x p = qo K) :
    O.le (K.mul s (sm K (cur K x g) P)) (K.add (K.mul (K.add s (K.mul s s)) (sm K (dfp K x g) P)) (K.mul (cN K P.length) (er K s b))) :=
  sums K O _ _ _ _ _ P (fun p hp => lo K O rt h1 s s0 b b0 x g ux hg p (f p hp))
end

end PlaqQuad
#print axioms PlaqQuad.qn0
#print axioms PlaqQuad.cross
#print axioms PlaqQuad.bk
#print axioms PlaqQuad.qn_sw
#print axioms PlaqQuad.hh_sm
#print axioms PlaqQuad.core
#print axioms PlaqQuad.up
#print axioms PlaqQuad.lo
#print axioms PlaqQuad.sums
#print axioms PlaqQuad.sup
#print axioms PlaqQuad.slo
