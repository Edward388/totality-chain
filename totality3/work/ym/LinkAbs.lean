/-
  ym/LinkAbs — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47m-9b2, route d4, part 5): a small gauge transformation is
  absorbed in the small coordinates of the links.
  The link y' B' becomes k y' B' k'* under a gauge transformation with the values k, k' at its two ends.
    ab        k (y' B') k'* = (k · y' · B' k'* B'*) B', exactly: the base link does not change
    ab_sm     **if k, y', k' are at distance at most b from 1, the new coordinate is at distance at most 3 b from 1, and its difference to the
              first order (k − 1) + (y' − 1) + B'(k'* − 1)B'* is at most 9 b²**
    gt        the first order of the time plaquette: v − [κ + v' + Ad κ'] − c
    up, lo    **s D ≤ (s + s²) |gt|² + (1 + s)(3 b δ + 9 b²)² and the same with the two squares exchanged**, D = 2 (1 − re) the defect of the time
              plaquette with the gauge transformation, |B' B* − 1| ≤ δ
  So with ym/RootAvg the whole action is a quadratic form in the small coordinates and in the transformation, up to errors of fourth order.  The
  sum over the transformation is not carried out here.  Over every ordered commutative ring with Rt.  Lean 4 core only, no axioms.
-/
import ym.TimeQuad
import ym.BaseNear

namespace LinkAbs

open YMChain QBinom UVRec TwistGap SheetSum RectStokes PlaqMove PathShift
open CurlMove (m1 wa cu)
open SU2Char (cN)
open PlaqQuad (cross bk qn_sw)
open TimeQuad (dt)

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

/-- a square and its distance from the first order give the two inequalities -/
theorem two (h1 : O.le K.zero K.one) (s : R) (s0 : O.le K.zero s) (e D : R) (Y G : H4 R) (hD : D = qn K Y) (h : Nb K O (qa K Y (qg K G)) e) :
    O.le (K.mul s D) (K.add (K.mul (K.add s (K.mul s s)) (qn K G)) (K.mul (K.add K.one s) (K.mul e e))) ∧
    O.le (K.mul s (qn K G)) (K.add (K.mul (K.add s (K.mul s s)) D) (K.mul (K.add K.one s) (K.mul e e))) := by
  have d' := O.mul_nonneg _ _ (nn_add K O _ _ h1 s0) (to_sub K O _ _ h.2)
  constructor
  · have c := cross K O s G (qa K Y (qg K G))
    rw [bk, ← hD] at c
    refine O.le_trans _ _ _ c (of_cert K O _ _ _ d' ?_)
    generalize qn K (qa K Y (qg K G)) = z
    generalize qn K G = x
    lib_ring
  · have c := cross K O s Y (qa K G (qg K Y))
    rw [bk, ← hD, qn_sw] at c
    refine O.le_trans _ _ _ c (of_cert K O _ _ _ d' ?_)
    generalize qn K (qa K Y (qg K G)) = z
    lib_ring

/-- the new coordinate -/
def yn (k y' k' B' : H4 R) : H4 R := qm K (qm K k y') (cj K B' (qc K k'))

/-- **the gauge transformation in the coordinates** -/
theorem ab (k y' k' B' : H4 R) (uB' : qn K B' = K.one) : qm K (qm K k (qm K y' B')) (qc K k') = qm K (yn K k y' k' B') B' := by
  unfold yn RectStokes.cj
  repeat rw [qm_assoc]
  rw [inv_l K B' uB', qm_one]

/-- the list of the three factors -/
def ls (k y' k' B' : H4 R) : List (H4 R) := [cj K B' (qc K k'), y', k]

theorem wa_ls (k y' k' B' : H4 R) : wa K (ls K k y' k' B') = yn K k y' k' B' := by
  show qm K (qm K (qm K (qo K) k) y') (cj K B' (qc K k')) = _
  rw [one_qm]
  rfl

section
variable (rt : Rt K O) (h1 : O.le K.zero K.one) (b : R) (b0 : O.le K.zero b) (k y' k' B' : H4 R) (uB' : qn K B' = K.one)
  (hk : CurlMove.Sm K O b k) (hy : CurlMove.Sm K O b y') (hk' : CurlMove.Sm K O b k')

include uB' hk hy hk' in
theorem ls_sm : ∀ h, h ∈ ls K k y' k' B' → CurlMove.Sm K O b h := fun h hh => by
  cases hh with
  | head => exact CurlMove.sm_cj K O b _ _ uB' (CurlMove.sm_qc K O b _ hk')
  | tail _ hh =>
    cases hh with
    | head => exact hy
    | tail _ hh =>
      cases hh with
      | head => exact hk
      | tail _ hh => exact nomatch hh

include rt h1 b0 uB' hk hy hk' in
/-- **the size of the new coordinate and its first order** -/
theorem ab_sm : CurlMove.Sm K O (K.mul (cN K 3) b) (yn K k y' k' B') ∧
    Nb K O (qa K (m1 K (yn K k y' k' B')) (qg K (cu K (ls K k y' k' B')))) (K.mul (cN K 9) (K.mul b b)) := by
  have H := ls_sm K O b k y' k' B' uB' hk hy hk'
  obtain ⟨a, c⟩ := CurlMove.first K O rt h1 b b0 (ls K k y' k' B') H
  have u := CurlMove.wa_un K O b _ H
  rw [wa_ls] at a c u
  exact ⟨⟨u, a⟩, c⟩

variable (y B : H4 R) (uy : qn K y = K.one) (uB : qn K B = K.one) (δ : R) (hc : Nb K O (m1 K (qm K B' (qc K B))) δ)

/-- the first order of the time plaquette -/
def gt : H4 R := qa K (qa K (m1 K y) (qg K (cu K (ls K k y' k' B')))) (qg K (m1 K (qm K B' (qc K B))))

theorem idg (v n c e : H4 R) : qa K (qa K (qa K v (qg K n)) (qg K c)) (qg K (qa K (qa K v (qg K e)) (qg K c))) = qg K (qa K n (qg K e)) := by
  apply h4_ext <;>
  · cases v with | mk v0 v =>
    cases v
    cases n with | mk n0 u =>
    cases u
    cases c with | mk c0 t =>
    cases t
    cases e with | mk e0 r =>
    cases r
    dsimp only [qa, qg, ad, ng]
    lib_ring

/-- the error -/
def eg (b δ : R) : R := K.add (K.mul (K.mul (cN K 3) b) δ) (K.mul (cN K 9) (K.mul b b))

include rt h1 b0 uB' hk hy hk' uy uB hc in
theorem core : dt K y (yn K k y' k' B') B B' = qn K (qa K y (qg K (qm K (yn K k y' k' B') (qm K B' (qc K B))))) ∧
    Nb K O (qa K (qa K y (qg K (qm K (yn K k y' k' B') (qm K B' (qc K B))))) (qg K (gt K k y' k' B' y B))) (eg K b δ) := by
  obtain ⟨s, f⟩ := ab_sm K O rt h1 b b0 k y' k' B' uB' hk hy hk'
  refine ⟨(TimeQuad.core K O _ δ y (yn K k y' k' B') B B' uy s.un uB uB' s.nb hc).1, ?_⟩
  have e1 : Nb K O (qa K (qa K y (qg K (qm K (yn K k y' k' B') (qm K B' (qc K B))))) (qg K (TimeQuad.ft K y (yn K k y' k' B') B B'))) (K.mul (K.mul (cN K 3) b) δ) := by
    unfold TimeQuad.ft
    rw [TimeQuad.idt]
    exact BaseNear.nb_qg K O _ _ (nb_mul K O _ _ _ _ s.nb hc)
  have e2 : Nb K O (qa K (TimeQuad.ft K y (yn K k y' k' B') B B') (qg K (gt K k y' k' B' y B))) (K.mul (cN K 9) (K.mul b b)) := by
    unfold TimeQuad.ft gt
    rw [idg]
    exact BaseNear.nb_qg K O _ _ f
  have t := nb_add K O rt _ _ _ _ e1 e2
  have i : ∀ p q r : H4 R, qa K (qa K p (qg K q)) (qa K q (qg K r)) = qa K p (qg K r) := fun p q r => by
    apply h4_ext <;>
    · cases p with | mk p0 v =>
      cases v
      cases q with | mk q0 u =>
      cases u
      cases r with | mk r0 t =>
      cases t
      dsimp only [qa, qg, ad, ng]
      lib_ring
  rw [i] at t
  exact t

variable (s : R) (s0 : O.le K.zero s)

include rt h1 b0 uB' hk hy hk' uy uB hc s0 in
/-- **the time plaquette from above** -/
theorem up : O.le (K.mul s (dt K y (yn K k y' k' B') B B')) (K.add (K.mul (K.add s (K.mul s s)) (qn K (gt K k y' k' B' y B))) (K.mul (K.add K.one s) (K.mul (eg K b δ) (eg K b δ)))) := by
  obtain ⟨e, d⟩ := core K O rt h1 b b0 k y' k' B' uB' hk hy hk' y B uy uB δ hc
  exact (two K O h1 s s0 _ _ _ _ e d).1

include rt h1 b0 uB' hk hy hk' uy uB hc s0 in
/-- **the time plaquette from below** -/
theorem lo : O.le (K.mul s (qn K (gt K k y' k' B' y B))) (K.add (K.mul (K.add s (K.mul s s)) (dt K y (yn K k y' k' B') B B')) (K.mul (K.add K.one s) (K.mul (eg K b δ) (eg K b δ)))) := by
  obtain ⟨e, d⟩ := core K O rt h1 b b0 k y' k' B' uB' hk hy hk' y B uy uB δ hc
  exact (two K O h1 s s0 _ _ _ _ e d).2
end

end LinkAbs
#print axioms LinkAbs.two
#print axioms LinkAbs.ab
#print axioms LinkAbs.wa_ls
#print axioms LinkAbs.ls_sm
#print axioms LinkAbs.ab_sm
#print axioms LinkAbs.idg
#print axioms LinkAbs.core
#print axioms LinkAbs.up
#print axioms LinkAbs.lo
