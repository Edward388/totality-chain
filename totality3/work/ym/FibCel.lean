/-
  ym/FibCel — T45, CL1-b3 (Band0, region of BandP, step 47m-10e): cells for the low modes and a mean value for the high modes, together.
  The points y are divided into cells c (the holonomies and the low modes in a small set).  On every cell the kernel A of the first and of the last steps is compared
  with a product of its own, u_c(y) W_c(z) ≤ A(y,z) ≤ G_c(y,z) u_c(y) W_c(z) for y in c.
    cells    **if h(y,y') ≥ u_c(y) u_c(y') q_c on each cell, h(y,y) ≤ C u_c(y)² q_c + e_c(y), and the errors carry at most the part δ of the trace, then
             ((1 - δ) t)² ≤ C² N Σ Σ h²**, N the number of the cells
    cap      the cut-off c v with v (c + G) = 1 turns A ≤ G s into c v A ≤ c s
    main     **with the mean of G over all closed paths at most B: ((1 - k B) t)² ≤ c⁴ N Σ Σ h²**, k c = 1
  So the loss is at most the number of the cells times a power of the mean of the ratio of the high modes.  With a bounded number d of low coordinates and cells of
  the size of a power of the coupling, N is a power of the coupling whose exponent does not depend on the box.
  OPEN for the slice: Cmp, the comparison on the cells with such N and with B bounded for all boxes.
  Finite sums over every ordered commutative ring; the inverses are hypotheses.  Lean 4 core only, no axioms.
-/
import ym.FibPro

namespace FibCel

open YMChain UVRec GaussSum CellLoss
open SU2Char (cN)
open FibOne (mk3)
open TwGroup (mul2)
open BoxModes (li)

variable {R : Type} (K : DetChain.CRing R) (O : ORing K) {Y Z : Type}

/-- the product kernel of a cell -/
def pk (u : Y → R) (q : R) (y y' : Y) : R := K.mul (K.mul (u y) (u y')) q

/-- one cell -/
theorem dia (w : Y → R) (w0 : ∀ y, O.le K.zero (w y)) (h : Y → Y → R) (u : Y → R) (q : R) (q0 : O.le K.zero q)
    (u0 : ∀ y, O.le K.zero (u y)) (c : List Y) (lw : ∀ y, y ∈ c → ∀ y', y' ∈ c → O.le (pk K u q y y') (h y y')) :
    O.le (K.mul (tr K w (pk K u q) c) (tr K w (pk K u q) c)) (hs K w h c) := by
  have a := cell K O w (pk K u q) K.one c w0 (fun x _ y _ => R2aAbs.leq K O _ _ (by
    unfold pk
    generalize u x = r
    generalize u y = s
    lib_ring))
  have e : ∀ t : R, K.mul K.one t = t := fun t => by lib_ring
  rw [e] at a
  refine O.le_trans _ _ _ a (sm_mo K O _ _ c (fun x hx => sm_mo K O _ _ c (fun y hy => ?_)))
  have p := O.mul_nonneg _ _ (O.mul_nonneg _ _ (u0 x) (u0 y)) q0
  exact of_cert K O _ _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ (w0 x) (w0 y)) (to_sub K O _ _ (mul2 K O _ _ _ _ p p (lw x hx y hy) (lw x hx y hy)))) (by
    unfold pk
    generalize h x y = r
    generalize u x = s
    generalize u y = s'
    generalize w x = m
    generalize w y = m'
    lib_ring)

/-- **the loss from the cells** -/
theorem cells (h1 : O.le K.zero K.one) (w : Y → R) (w0 : ∀ y, O.le K.zero (w y)) (h : Y → Y → R) (L : List (List Y)) (u : List Y → Y → R) (q : List Y → R) (e : List Y → Y → R)
    (C δ : R) (C0 : O.le K.zero C) (q0 : ∀ c, O.le K.zero (q c)) (u0 : ∀ c y, O.le K.zero (u c y))
    (lw : ∀ c, c ∈ L → ∀ y, y ∈ c → ∀ y', y' ∈ c → O.le (pk K (u c) (q c) y y') (h y y'))
    (uw : ∀ c, c ∈ L → ∀ y, y ∈ c → O.le (h y y) (K.add (K.mul C (pk K (u c) (q c) y y)) (e c y)))
    (he : O.le (sm K (fun c => sm K (fun y => K.mul (w y) (e c y)) c) L) (K.mul δ (tr K w h (li (fun c => c) L))))
    (t0 : O.le K.zero (K.mul (K.add K.one (K.neg δ)) (tr K w h (li (fun c => c) L)))) :
    O.le (K.mul (K.mul (K.add K.one (K.neg δ)) (tr K w h (li (fun c => c) L))) (K.mul (K.add K.one (K.neg δ)) (tr K w h (li (fun c => c) L))))
      (K.mul (K.mul (K.mul C C) (cN K L.length)) (hs K w h (li (fun c => c) L))) := by
  have a : O.le (tr K w h (li (fun c => c) L)) (K.add (K.mul C (sm K (fun c => tr K w (pk K (u c) (q c)) c) L)) (sm K (fun c => sm K (fun y => K.mul (w y) (e c y)) c) L)) := by
    rw [tr_cells]
    refine O.le_trans _ _ _ (sm_mo K O (tr K w h) (fun c => K.add (K.mul C (tr K w (pk K (u c) (q c)) c)) (sm K (fun y => K.mul (w y) (e c y)) c)) L (fun c hc => ?_))
      (R2aAbs.leq K O _ _ ?_)
    · refine O.le_trans _ _ _ (sm_mo K O (fun y => K.mul (w y) (h y y)) (fun y => K.add (K.mul C (K.mul (w y) (pk K (u c) (q c) y y))) (K.mul (w y) (e c y))) c (fun y hy =>
        of_cert K O _ _ _ (O.mul_nonneg _ _ (w0 y) (to_sub K O _ _ (uw c hc y hy))) (by
          generalize h y y = r
          generalize pk K (u c) (q c) y y = s
          generalize w y = m
          generalize e c y = s'
          lib_ring))) (R2aAbs.leq K O _ _ ?_)
      show _ = K.add (K.mul C (sm K (fun y => K.mul (w y) (pk K (u c) (q c) y y)) c)) (sm K (fun y => K.mul (w y) (e c y)) c)
      rw [← sm_sc K C (fun y => K.mul (w y) (pk K (u c) (q c) y y)) c]
      exact sm_ad K (fun y => K.mul C (K.mul (w y) (pk K (u c) (q c) y y))) (fun y => K.mul (w y) (e c y)) c
    · rw [← sm_sc K C (fun c => tr K w (pk K (u c) (q c)) c) L]
      exact sm_ad K (fun c => K.mul C (tr K w (pk K (u c) (q c)) c)) (fun c => sm K (fun y => K.mul (w y) (e c y)) c) L
  have b := sq_cs K O (fun c => tr K w (pk K (u c) (q c)) c) L
  have d := O.le_trans _ _ _ (sm_mo K O (fun c => K.mul (tr K w (pk K (u c) (q c)) c) (tr K w (pk K (u c) (q c)) c)) (hs K w h) L (fun c hc =>
    dia K O w w0 h (u c) (q c) (q0 c) (u0 c) c (lw c hc))) (hs_cells K O w h w0 L)
  have x := FibOne.fin K O C K.one δ (K.mul (cN K L.length) (sm K (fun c => K.mul (tr K w (pk K (u c) (q c)) c) (tr K w (pk K (u c) (q c)) c)) L)) _ _
    (sm K (fun c => tr K w (pk K (u c) (q c)) c) L) C0
    (O.le_trans _ _ _ a (R2aAbs.leq K O _ _ (by
      generalize sm K (fun c => tr K w (pk K (u c) (q c)) c) L = r
      generalize sm K (fun c => sm K (fun y => K.mul (w y) (e c y)) c) L = s
      lib_ring)))
    (O.le_trans _ _ _ (R2aAbs.leq K O _ _ (by
      generalize sm K (fun c => tr K w (pk K (u c) (q c)) c) L = r
      lib_ring)) b) he t0
  refine O.le_trans _ _ _ x (of_cert K O _ _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ C0 C0) (SU2CharExp.cN_nn K O h1 L.length)) (to_sub K O _ _ d)) ?_)
  generalize sm K (fun c => K.mul (tr K w (pk K (u c) (q c)) c) (tr K w (pk K (u c) (q c)) c)) L = r
  generalize hs K w h (li (fun c => c) L) = s
  generalize cN K L.length = n
  lib_ring

/-- the cut-off and the ratio -/
theorem cap (c G v A s : R) (c0 : O.le K.zero c) (v0 : O.le K.zero v) (hv : K.mul v (K.add c G) = K.one) (s0 : O.le K.zero s) (h : O.le A (K.mul G s)) :
    O.le (K.mul (K.mul c v) A) (K.mul c s) := by
  refine of_cert K O _ _ _ (nn_add K O _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ c0 v0) (to_sub K O _ _ h)) (O.mul_nonneg _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ c0 c0) v0) s0)) ?_
  have f : K.add (K.mul (K.mul c v) (K.add (K.mul G s) (K.neg A))) (K.mul (K.mul (K.mul c c) v) s) = K.add (K.mul (K.mul v (K.add c G)) (K.mul c s)) (K.neg (K.mul (K.mul c v) A)) := by
    lib_ring
  rw [f, hv]
  lib_ring

variable (l : List Z) (M : Z → Z → R) (A : Y → Z → R) (w : Y → R) (L : List (List Y))

/-- **the comparison on the cells (open for the slice)** -/
def Cmp (u : List Y → Y → R) (W : List Y → Z → R) (G : List Y → Y → Z → R) (B : R) : Prop :=
  ((∀ c y, O.le K.zero (u c y)) ∧ (∀ c z, O.le K.zero (W c z)) ∧ ∀ c y z, O.le K.zero (G c y z)) ∧
  (∀ c, c ∈ L → ∀ y, y ∈ c → ∀ z, O.le (K.mul (u c y) (W c z)) (A y z) ∧ O.le (A y z) (K.mul (G c y z) (K.mul (u c y) (W c z)))) ∧
  O.le (sm K (fun c => sm K (fun y => K.mul (w y) (FibAve.gm K l M A (G c) y)) c) L) (K.mul B (tr K w (fun y y' => mk3 K l M (A y) (A y')) (li (fun c => c) L)))

/-- **cells and mean value** -/
theorem main (h1 : O.le K.zero K.one) (M0 : ∀ z z', O.le K.zero (M z z')) (A0 : ∀ y z, O.le K.zero (A y z)) (w0 : ∀ y, O.le K.zero (w y))
    (u : List Y → Y → R) (W : List Y → Z → R) (G v : List Y → Y → Z → R) (B : R) (H : Cmp K O l M A w L u W G B) (c k : R) (c0 : O.le K.zero c) (k0 : O.le K.zero k)
    (hk : K.mul k c = K.one) (v0 : ∀ i y z, O.le K.zero (v i y z)) (hv : ∀ i y z, K.mul (v i y z) (K.add c (G i y z)) = K.one) (d1 : O.le (K.mul k B) K.one) :
    O.le (K.mul (K.mul (K.add K.one (K.neg (K.mul k B))) (tr K w (fun y y' => mk3 K l M (A y) (A y')) (li (fun c => c) L)))
        (K.mul (K.add K.one (K.neg (K.mul k B))) (tr K w (fun y y' => mk3 K l M (A y) (A y')) (li (fun c => c) L))))
      (K.mul (K.mul (K.mul (K.mul c c) (K.mul c c)) (cN K L.length)) (hs K w (fun y y' => mk3 K l M (A y) (A y')) (li (fun c => c) L))) := by
  obtain ⟨⟨u0, W0, G0⟩, cm, mn⟩ := H
  have t0 : O.le K.zero (tr K w (fun y y' => mk3 K l M (A y) (A y')) (li (fun c => c) L)) :=
    sm_nn K O _ _ (fun y _ => O.mul_nonneg _ _ (w0 y) (FibPro.mk_nn K O l M M0 _ _ (A0 y) (A0 y)))
  refine cells K O h1 w w0 (fun y y' => mk3 K l M (A y) (A y')) L u (fun i => mk3 K l M (W i) (W i)) (fun i => FibTyp.rest K l M A (fun y z => K.mul c (v i y z))) (K.mul c c) (K.mul k B)
    (O.mul_nonneg _ _ c0 c0) (fun i => FibPro.mk_nn K O l M M0 _ _ (W0 i) (W0 i)) u0 (fun i hi y hy y' hy' => ?_) (fun i hi y hy => ?_) ?_ (O.mul_nonneg _ _ (to_sub K O _ _ d1) t0)
  · show O.le (K.mul (K.mul (u i y) (u i y')) (mk3 K l M (W i) (W i))) (mk3 K l M (A y) (A y'))
    rw [← FibOne.val K l M (W i) (u i y) (u i y')]
    exact FibOne.mono K O l M M0 _ _ _ _ (fun z => O.mul_nonneg _ _ (u0 i y) (W0 i z)) (fun z => O.mul_nonneg _ _ (u0 i y') (W0 i z)) (fun z => (cm i hi y hy z).1)
      (fun z => (cm i hi y' hy' z).1)
  · have r0 : ∀ z, O.le K.zero (FibTyp.At K A (fun y z => K.mul c (v i y z)) y z) := fun z => O.mul_nonneg _ _ (O.mul_nonneg _ _ c0 (v0 i y z)) (A0 y z)
    have r1 : ∀ z, O.le (FibTyp.At K A (fun y z => K.mul c (v i y z)) y z) (K.mul (K.mul c (u i y)) (W i z)) := fun z =>
      O.le_trans _ _ _ (cap K O c (G i y z) (v i y z) (A y z) (K.mul (u i y) (W i z)) c0 (v0 i y z) (hv i y z) (O.mul_nonneg _ _ (u0 i y) (W0 i z)) (cm i hi y hy z).2)
        (R2aAbs.leq K O _ _ (by
          generalize u i y = r
          generalize W i z = s
          lib_ring))
    have a := FibOne.mono K O l M M0 _ _ _ _ r0 r0 r1 r1
    rw [FibOne.val K l M (W i) (K.mul c (u i y)) (K.mul c (u i y))] at a
    refine of_cert K O _ _ _ (to_sub K O _ _ a) ?_
    unfold FibTyp.rest pk
    generalize mk3 K l M (FibTyp.At K A (fun y z => K.mul c (v i y z)) y) (FibTyp.At K A (fun y z => K.mul c (v i y z)) y) = x1
    generalize mk3 K l M (A y) (A y) = x2
    generalize mk3 K l M (W i) (W i) = x3
    generalize u i y = x4
    lib_ring
  · refine O.le_trans _ _ _ (sm_mo K O _ (fun i => K.mul k (sm K (fun y => K.mul (w y) (FibAve.gm K l M A (G i) y)) i)) L (fun i _ => ?_)) ?_
    · rw [← sm_sc K k (fun y => K.mul (w y) (FibAve.gm K l M A (G i) y)) i]
      refine sm_mo K O _ _ i (fun y _ => of_cert K O _ _ _ (O.mul_nonneg _ _ (w0 y) (to_sub K O _ _ (FibAve.rest K O l M A M0 A0 (G i) (v i) (G0 i) (v0 i) c k c0 k0 hk (hv i) y))) ?_)
      generalize FibTyp.rest K l M A (fun y z => K.mul c (v i y z)) y = x1
      generalize FibAve.gm K l M A (G i) y = x2
      generalize w y = x3
      lib_ring
    · rw [sm_sc K k (fun i => sm K (fun y => K.mul (w y) (FibAve.gm K l M A (G i) y)) i) L]
      refine of_cert K O _ _ _ (O.mul_nonneg _ _ k0 (to_sub K O _ _ mn)) ?_
      generalize sm K (fun i => sm K (fun y => K.mul (w y) (FibAve.gm K l M A (G i) y)) i) L = x1
      generalize tr K w (fun y y' => mk3 K l M (A y) (A y')) (li (fun c => c) L) = x2
      lib_ring

end FibCel
#print axioms FibCel.dia
#print axioms FibCel.cells
#print axioms FibCel.cap
#print axioms FibCel.main
