/-
  ym/TimeQuad — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47m-9b2, route d5, part 5): the time plaquettes in the chart.
  Two neighbouring time slices have the links y B and y' B' (small coordinates y, y', base links B, B').  Put v = y − 1, v' = y' − 1 and
  c = B' B* − 1.
    qn_sb     |a − b|² = 2 (1 − re (a b*)) for unit quaternions
    S_rt      re (y B (y' B')*) = re (y (y' B' B*)*)
    idt       y − y' C = (v − v' − c) − v' c, exactly
    up, lo    **s · 2 (1 − re) ≤ (s + s²) |v − v' − c|² + (1 + s)(b δ)² and the same with the two squares exchanged, for |v'| ≤ b, |c| ≤ δ**
    sup, slo  the same for the sum over the links
  So the time part is, up to the factor 1 + s, the square of the difference of the small coordinates shifted by the difference of the base
  links.  The gauge average over the time links is not treated here.
  Over every ordered commutative ring.  Lean 4 core only, no axioms.
-/
import ym.PlaqBack

namespace TimeQuad

open YMChain QBinom UVRec TwistGap SheetSum RectStokes PlaqMove
open StepCost (S)
open CurlMove (m1)
open GaussSum (sm)
open SU2Char (cN)
open PlaqQuad (cross bk qn_sw qn0)

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem qn_sb (a b : H4 R) (ha : qn K a = K.one) (hb : qn K b = K.one) : qn K (qa K a (qg K b)) = K.add (K.add K.one (K.neg (S K a b))) (K.add K.one (K.neg (S K a b))) := by
  have e : qn K (qa K a (qg K b)) = K.add (K.add (qn K a) (K.neg (S K a b))) (K.add (qn K b) (K.neg (S K a b))) := by
    cases a with | mk a0 v =>
    cases v
    cases b with | mk b0 u =>
    cases u
    dsimp only [StepCost.S, qm, qc, qn, qa, qg, nr, dot, ad, ng]
    lib_ring
  rw [e, ha, hb]

theorem S_rt (y y' B B' : H4 R) : S K (qm K y B) (qm K y' B') = S K y (qm K y' (qm K B' (qc K B))) := by
  unfold StepCost.S
  rw [qc_qm, qc_qm, qc_qm, TorusComb.qcc, qm_assoc, qm_assoc]

/-- the first order: the difference of the small coordinates and of the base links -/
def ft (y y' B B' : H4 R) : H4 R := qa K (qa K (m1 K y) (qg K (m1 K y'))) (qg K (m1 K (qm K B' (qc K B))))

theorem idt (y y' C : H4 R) : qa K (qa K y (qg K (qm K y' C))) (qg K (qa K (qa K (m1 K y) (qg K (m1 K y'))) (qg K (m1 K C)))) = qg K (qm K (m1 K y') (m1 K C)) := by
  apply h4_ext <;>
  · cases y with | mk y0 v =>
    cases v
    cases y' with | mk z0 u =>
    cases u
    cases C with | mk c0 t =>
    cases t
    simp only [m1, qa, qg, qo, qm, dot, cr, sc, ad, ng]
    lib_ring

theorem qn_ng (x : H4 R) : qn K (qg K x) = qn K x := by
  cases x with | mk x0 v =>
  cases v
  dsimp only [qn, qg, nr, dot, ng]
  lib_ring

/-- the error -/
def et (s b δ : R) : R := K.mul (K.add K.one s) (K.mul (K.mul b δ) (K.mul b δ))
/-- the defect of the time plaquette -/
def dt (y y' B B' : H4 R) : R := K.add (K.add K.one (K.neg (S K (qm K y B) (qm K y' B')))) (K.add K.one (K.neg (S K (qm K y B) (qm K y' B'))))

section
variable (h1 : O.le K.zero K.one) (s : R) (s0 : O.le K.zero s) (b δ : R) (y y' B B' : H4 R) (uy : qn K y = K.one) (uy' : qn K y' = K.one) (uB : qn K B = K.one) (uB' : qn K B' = K.one)
  (hy : Nb K O (m1 K y') b) (hc : Nb K O (m1 K (qm K B' (qc K B))) δ)

include uy uy' uB uB' hy hc in
theorem core : dt K y y' B B' = qn K (qa K y (qg K (qm K y' (qm K B' (qc K B))))) ∧
    O.le (qn K (qa K (qa K y (qg K (qm K y' (qm K B' (qc K B))))) (qg K (ft K y y' B B')))) (K.mul (K.mul b δ) (K.mul b δ)) := by
  have uC : qn K (qm K B' (qc K B)) = K.one := un_mul K _ _ uB' (by rw [qn_qc]; exact uB)
  constructor
  · rw [qn_sb K _ _ uy (un_mul K _ _ uy' uC), ← S_rt]
    rfl
  · unfold ft
    rw [idt, qn_ng]
    exact (nb_mul K O _ _ _ _ hy hc).2

include h1 s0 uy uy' uB uB' hy hc in
/-- **the time plaquette from above** -/
theorem up : O.le (K.mul s (dt K y y' B B')) (K.add (K.mul (K.add s (K.mul s s)) (qn K (ft K y y' B B'))) (et K s b δ)) := by
  obtain ⟨e, d⟩ := core K O b δ y y' B B' uy uy' uB uB' hy hc
  have c := cross K O s (ft K y y' B B') (qa K (qa K y (qg K (qm K y' (qm K B' (qc K B))))) (qg K (ft K y y' B B')))
  rw [bk, ← e] at c
  have d' := O.mul_nonneg _ _ (nn_add K O _ _ h1 s0) (to_sub K O _ _ d)
  refine O.le_trans _ _ _ c (of_cert K O _ _ _ d' ?_)
  unfold et
  generalize qn K (qa K (qa K y (qg K (qm K y' (qm K B' (qc K B))))) (qg K (ft K y y' B B'))) = z
  generalize qn K (ft K y y' B B') = x
  generalize K.mul b δ = c
  lib_ring

include h1 s0 uy uy' uB uB' hy hc in
/-- **the time plaquette from below** -/
theorem lo : O.le (K.mul s (qn K (ft K y y' B B'))) (K.add (K.mul (K.add s (K.mul s s)) (dt K y y' B B')) (et K s b δ)) := by
  obtain ⟨e, d⟩ := core K O b δ y y' B B' uy uy' uB uB' hy hc
  have c := cross K O s (qa K y (qg K (qm K y' (qm K B' (qc K B))))) (qa K (ft K y y' B B') (qg K (qa K y (qg K (qm K y' (qm K B' (qc K B)))))))
  rw [bk, ← e, qn_sw] at c
  have d' := O.mul_nonneg _ _ (nn_add K O _ _ h1 s0) (to_sub K O _ _ d)
  refine O.le_trans _ _ _ c (of_cert K O _ _ _ d' ?_)
  unfold et
  generalize qn K (qa K (qa K y (qg K (qm K y' (qm K B' (qc K B))))) (qg K (ft K y y' B B'))) = z
  generalize dt K y y' B B' = x
  generalize K.mul b δ = c
  lib_ring
end

/-- a sum of inequalities of this form -/
theorem sums {A : Type} (F G : A → R) (c c' ε : R) : ∀ P : List A, (∀ p, p ∈ P → O.le (K.mul c (F p)) (K.add (K.mul c' (G p)) ε)) →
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

section
variable {A : Type} (h1 : O.le K.zero K.one) (s : R) (s0 : O.le K.zero s) (b δ : R) (y y' B B' : A → H4 R) (uy : ∀ l, qn K (y l) = K.one) (uy' : ∀ l, qn K (y' l) = K.one)
  (uB : ∀ l, qn K (B l) = K.one) (uB' : ∀ l, qn K (B' l) = K.one) (L : List A) (hy : ∀ l, l ∈ L → Nb K O (m1 K (y' l)) b) (hc : ∀ l, l ∈ L → Nb K O (m1 K (qm K (B' l) (qc K (B l)))) δ)

include h1 s0 uy uy' uB uB' hy hc in
/-- **the time part from above** -/
theorem sup : O.le (K.mul s (sm K (fun l => dt K (y l) (y' l) (B l) (B' l)) L))
    (K.add (K.mul (K.add s (K.mul s s)) (sm K (fun l => qn K (ft K (y l) (y' l) (B l) (B' l))) L)) (K.mul (cN K L.length) (et K s b δ))) :=
  sums K O _ _ _ _ _ L (fun l hl => up K O h1 s s0 b δ _ _ _ _ (uy l) (uy' l) (uB l) (uB' l) (hy l hl) (hc l hl))

include h1 s0 uy uy' uB uB' hy hc in
/-- **the time part from below** -/
theorem slo : O.le (K.mul s (sm K (fun l => qn K (ft K (y l) (y' l) (B l) (B' l))) L))
    (K.add (K.mul (K.add s (K.mul s s)) (sm K (fun l => dt K (y l) (y' l) (B l) (B' l)) L)) (K.mul (cN K L.length) (et K s b δ))) :=
  sums K O _ _ _ _ _ L (fun l hl => lo K O h1 s s0 b δ _ _ _ _ (uy l) (uy' l) (uB l) (uB' l) (hy l hl) (hc l hl))
end

end TimeQuad
#print axioms TimeQuad.qn_sb
#print axioms TimeQuad.S_rt
#print axioms TimeQuad.idt
#print axioms TimeQuad.qn_ng
#print axioms TimeQuad.core
#print axioms TimeQuad.up
#print axioms TimeQuad.lo
#print axioms TimeQuad.sums
#print axioms TimeQuad.sup
#print axioms TimeQuad.slo
