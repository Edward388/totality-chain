/-
  ym/TreeFit — T45, CL1-b3 (Band0, region of BandP, step 47m-15w): the trees of ym/RingForm exist for every error, over the rational numbers.
    root     for a point w = (c, s) of the unit circle and δ > 0 there is a rational point z of the unit circle with |z² − w| ≤ δ in each coordinate:
             for c ≥ 0, z = v² / |v|² with v = r + 1 + w and r² near 2 + 2c; then v² − w v̄² = (1 − w)(r² − 2 − 2c) without error; for c ≤ 0 it is i times the root of − w
    tree     so for every δ > 0, every depth and every twist there is a tree of points of the circle which fits up to δ
    modes    **for every twist of a ring of length 2^j there is an orthogonal system of rational modes in which the form of the ring is diagonal
             up to 32 (j + 1) δ |f|², δ > 0 as small as one likes**
  The masses against 2 − 2 cos and the box are not treated here.  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.RingForm
import ym.SphPos

namespace TreeFit

open YMChain hiding Site sites up planes tsh
open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing RadMom
open UVRec (to_sub of_cert nn_add)
open OrthSys HalfOb RingForm

theorem ng (x b : Q) (h : ab ratR ratO x b) : ab ratR ratO (ratR.neg x) b := ⟨h.2, by
  rw [show ratR.neg (ratR.neg x) = x from by lib_ring]
  exact h.1⟩

theorem sq0 (x : Q) : ratO.le ratR.zero (ratR.mul x x) := TwistGap.sq0 ratR ratO x

/-- v² − w v̄², first coordinate -/
theorem f1 (c s r : Q) (h : (ratR.add (ratR.mul c c) (ratR.mul s s)) = ratR.one) :
    (ratR.add (ratR.add (ratR.mul (ratR.add r (ratR.add ratR.one c)) (ratR.add r (ratR.add ratR.one c))) (ratR.neg (ratR.mul s s))) (ratR.neg (ratR.add (ratR.mul c (ratR.add (ratR.mul (ratR.add r (ratR.add ratR.one c)) (ratR.add r (ratR.add ratR.one c))) (ratR.neg (ratR.mul s s)))) (ratR.mul s (ratR.mul (ratR.add ratR.one ratR.one) (ratR.mul (ratR.add r (ratR.add ratR.one c)) s)))))) = (ratR.neg (ratR.mul (ratR.add ratR.one (ratR.neg c)) (ratR.add (ratR.add (ratR.add ratR.one ratR.one) (ratR.add c c)) (ratR.neg (ratR.mul r r))))) := by
  have q : ratR.add (ratR.add (ratR.add (ratR.mul (ratR.add r (ratR.add ratR.one c)) (ratR.add r (ratR.add ratR.one c))) (ratR.neg (ratR.mul s s))) (ratR.neg (ratR.add (ratR.mul c (ratR.add (ratR.mul (ratR.add r (ratR.add ratR.one c)) (ratR.add r (ratR.add ratR.one c))) (ratR.neg (ratR.mul s s)))) (ratR.mul s (ratR.mul (ratR.add ratR.one ratR.one) (ratR.mul (ratR.add r (ratR.add ratR.one c)) s)))))) (ratR.neg (ratR.neg (ratR.mul (ratR.add ratR.one (ratR.neg c)) (ratR.add (ratR.add (ratR.add ratR.one ratR.one) (ratR.add c c)) (ratR.neg (ratR.mul r r)))))) =
      ratR.mul (ratR.add ratR.one (ratR.neg (ratR.add (ratR.mul c c) (ratR.mul s s)))) (ratR.add (ratR.add r r) (ratR.add (ratR.add (ratR.add ratR.one ratR.one) ratR.one) c)) := by lib_ring
  rw [h] at q
  exact TwCirc.eq_of_sub _ _ (q.trans (by lib_ring))

/-- second coordinate -/
theorem f2 (c s r : Q) (h : (ratR.add (ratR.mul c c) (ratR.mul s s)) = ratR.one) :
    (ratR.add (ratR.mul (ratR.add ratR.one ratR.one) (ratR.mul (ratR.add r (ratR.add ratR.one c)) s)) (ratR.neg (ratR.add (ratR.mul s (ratR.add (ratR.mul (ratR.add r (ratR.add ratR.one c)) (ratR.add r (ratR.add ratR.one c))) (ratR.neg (ratR.mul s s)))) (ratR.neg (ratR.mul c (ratR.mul (ratR.add ratR.one ratR.one) (ratR.mul (ratR.add r (ratR.add ratR.one c)) s))))))) = (ratR.mul s (ratR.add (ratR.add (ratR.add ratR.one ratR.one) (ratR.add c c)) (ratR.neg (ratR.mul r r)))) := by
  have q : ratR.add (ratR.add (ratR.mul (ratR.add ratR.one ratR.one) (ratR.mul (ratR.add r (ratR.add ratR.one c)) s)) (ratR.neg (ratR.add (ratR.mul s (ratR.add (ratR.mul (ratR.add r (ratR.add ratR.one c)) (ratR.add r (ratR.add ratR.one c))) (ratR.neg (ratR.mul s s)))) (ratR.neg (ratR.mul c (ratR.mul (ratR.add ratR.one ratR.one) (ratR.mul (ratR.add r (ratR.add ratR.one c)) s))))))) (ratR.neg (ratR.mul s (ratR.add (ratR.add (ratR.add ratR.one ratR.one) (ratR.add c c)) (ratR.neg (ratR.mul r r))))) =
      ratR.mul s (ratR.add (ratR.add (ratR.mul c c) (ratR.mul s s)) (ratR.neg ratR.one)) := by lib_ring
  rw [h] at q
  exact TwCirc.eq_of_sub _ _ (q.trans (by lib_ring))

/-- the estimate, with q = 1 / D -/
theorem est (e q r D δ W : Q) (e0 : ratO.le ratR.zero e) (q0 : ratO.le ratR.zero q) (d0 : ratO.le ratR.zero δ) (hD : ratR.mul D q = ratR.one)
    (he : ratO.le e (ratR.mul δ r)) (hr : ratO.le (ratR.add r r) D) (hW : ab ratR ratO W (ratR.add D D)) : ab ratR ratO (ratR.mul (ratR.mul e (ratR.mul q q)) W) δ := by
  refine ab_le ratR ratO _ _ _ (ab_mul ratR ratO _ _ _ (ratO.mul_nonneg _ _ e0 (sq0 q)) hW) ?_
  refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ d0 q0) (to_sub ratR ratO _ _ hr))
    (ratO.mul_nonneg _ _ (nn_add ratR ratO _ _ q0 q0) (to_sub ratR ratO _ _ he))) ?_
  refine Eq.trans (b := ratR.add δ (ratR.neg (ratR.mul (ratR.mul e (ratR.add q q)) (ratR.mul D q)))) (by lib_ring) ?_
  refine Eq.trans (b := ratR.add (ratR.mul δ (ratR.mul D q)) (ratR.neg (ratR.mul e (ratR.add q q)))) ?_ (by lib_ring)
  rw [hD]
  lib_ring

/-- **a rational square root on the circle, c ≥ 0** -/
theorem root0 (c s δ : Q) (h : (ratR.add (ratR.mul c c) (ratR.mul s s)) = ratR.one) (c0 : ratO.le ratR.zero c) (hδ : YMChain.Pos ratR ratO δ) :
    ∃ x y, ratR.add (ratR.mul x x) (ratR.mul y y) = ratR.one ∧ ab ratR ratO (ratR.add (ratR.add (ratR.mul x x) (ratR.neg (ratR.mul y y))) (ratR.neg c)) δ ∧
      ab ratR ratO (ratR.add (ratR.mul (ratR.add ratR.one ratR.one) (ratR.mul x y)) (ratR.neg s)) δ := by
  have o1 := GaussPos.one_nn ratR ratO
  have hN : YMChain.Pos ratR ratO (ratR.add (ratR.add ratR.one ratR.one) (ratR.add c c)) := HomPos.pos_ge _ (of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ o1 (nn_add ratR ratO _ _ c0 c0)) (by lib_ring))
  obtain ⟨r, hr, r1, r2⟩ := SphPos.sqrt_near _ δ hN hδ
  have a1 := f1 c s r h
  have a2 := f2 c s r h
  have e0 := to_sub ratR ratO _ _ r1
  have sA : ab ratR ratO (ratR.add (ratR.mul (ratR.add r (ratR.add ratR.one c)) (ratR.add r (ratR.add ratR.one c))) (ratR.neg (ratR.mul s s))) (ratR.add (ratR.mul (ratR.add r (ratR.add ratR.one c)) (ratR.add r (ratR.add ratR.one c))) (ratR.mul s s)) := ⟨of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (sq0 s) (sq0 s)) (by lib_ring), of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (sq0 (ratR.add r (ratR.add ratR.one c))) (sq0 (ratR.add r (ratR.add ratR.one c)))) (by lib_ring)⟩
  have sB : ab ratR ratO (ratR.mul (ratR.add ratR.one ratR.one) (ratR.mul (ratR.add r (ratR.add ratR.one c)) s)) (ratR.add (ratR.mul (ratR.add r (ratR.add ratR.one c)) (ratR.add r (ratR.add ratR.one c))) (ratR.mul s s)) := ⟨of_cert ratR ratO _ _ _ (sq0 (ratR.add (ratR.add r (ratR.add ratR.one c)) (ratR.neg s))) (by lib_ring), of_cert ratR ratO _ _ _ (sq0 (ratR.add (ratR.add r (ratR.add ratR.one c)) s)) (by lib_ring)⟩
  have hAB : ratR.add (ratR.mul (ratR.add (ratR.mul (ratR.add r (ratR.add ratR.one c)) (ratR.add r (ratR.add ratR.one c))) (ratR.neg (ratR.mul s s))) (ratR.add (ratR.mul (ratR.add r (ratR.add ratR.one c)) (ratR.add r (ratR.add ratR.one c))) (ratR.neg (ratR.mul s s)))) (ratR.mul (ratR.mul (ratR.add ratR.one ratR.one) (ratR.mul (ratR.add r (ratR.add ratR.one c)) s)) (ratR.mul (ratR.add ratR.one ratR.one) (ratR.mul (ratR.add r (ratR.add ratR.one c)) s))) = (ratR.mul (ratR.add (ratR.mul (ratR.add r (ratR.add ratR.one c)) (ratR.add r (ratR.add ratR.one c))) (ratR.mul s s)) (ratR.add (ratR.mul (ratR.add r (ratR.add ratR.one c)) (ratR.add r (ratR.add ratR.one c))) (ratR.mul s s))) := by lib_ring
  have b1 : ratO.le (ratR.add r r) (ratR.add (ratR.mul (ratR.add r (ratR.add ratR.one c)) (ratR.add r (ratR.add ratR.one c))) (ratR.mul s s)) := of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ (sq0 r) (ratO.mul_nonneg _ _ (nn_add ratR ratO _ _ hr.1 hr.1) c0))
    (nn_add ratR ratO _ _ (sq0 (ratR.add ratR.one c)) (sq0 s))) (by lib_ring)
  have pD : YMChain.Pos ratR ratO (ratR.add (ratR.mul (ratR.add r (ratR.add ratR.one c)) (ratR.add r (ratR.add ratR.one c))) (ratR.mul s s)) := HomPos.pos_ge _ (of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ (sq0 r) (ratO.mul_nonneg _ _ (nn_add ratR ratO _ _ hr.1 hr.1) (nn_add ratR ratO _ _ o1 c0)))
    (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ c0 c0) (nn_add ratR ratO _ _ (sq0 c) (sq0 s)))) (by lib_ring))
  have q0 := (SphPos.inv_pos _ pD).1
  have hD : ratR.mul (ratR.add (ratR.mul (ratR.add r (ratR.add ratR.one c)) (ratR.add r (ratR.add ratR.one c))) (ratR.mul s s)) (invQ (ratR.add (ratR.mul (ratR.add r (ratR.add ratR.one c)) (ratR.add r (ratR.add ratR.one c))) (ratR.mul s s))) = ratR.one := mul_invQ _ pD.2
  have s1 : ab ratR ratO s ratR.one := SphPos.sq_ab _ _ o1 (of_cert ratR ratO _ _ _ (sq0 c) (by
    rw [show ratR.add (ratR.mul ratR.one ratR.one) (ratR.neg (ratR.mul s s)) = ratR.add ratR.one (ratR.neg (ratR.mul s s)) from by lib_ring, ← h]
    lib_ring))
  have c1 : ab ratR ratO c ratR.one := SphPos.sq_ab _ _ o1 (of_cert ratR ratO _ _ _ (sq0 s) (by
    rw [show ratR.add (ratR.mul ratR.one ratR.one) (ratR.neg (ratR.mul c c)) = ratR.add ratR.one (ratR.neg (ratR.mul c c)) from by lib_ring, ← h]
    lib_ring))
  have t0 := to_sub ratR ratO _ _ c1.1
  have t1 : ratO.le (ratR.add ratR.one (ratR.neg c)) ratR.one := of_cert ratR ratO _ _ _ c0 (by lib_ring)
  generalize (ratR.add (ratR.add (ratR.add ratR.one ratR.one) (ratR.add c c)) (ratR.neg (ratR.mul r r))) = e at a1 a2 e0 r2
  generalize (ratR.add (ratR.mul (ratR.add r (ratR.add ratR.one c)) (ratR.add r (ratR.add ratR.one c))) (ratR.mul s s)) = D at sA sB hAB b1 pD q0 hD
  generalize (ratR.add (ratR.mul (ratR.add r (ratR.add ratR.one c)) (ratR.add r (ratR.add ratR.one c))) (ratR.neg (ratR.mul s s))) = A at a1 a2 sA hAB
  generalize (ratR.mul (ratR.add ratR.one ratR.one) (ratR.mul (ratR.add r (ratR.add ratR.one c)) s)) = B at a1 a2 sB hAB
  generalize invQ D = q at q0 hD
  have w : ∀ X : Q, ab ratR ratO X D → ab ratR ratO (ratR.mul (ratR.add ratR.one (ratR.neg c)) X) D := fun X hX => ab_le ratR ratO _ _ _ (ab_mul ratR ratO _ _ _ t0 hX)
    (of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ (to_sub ratR ratO _ _ t1) pD.1) (by lib_ring))
  have w' : ∀ X : Q, ab ratR ratO X D → ab ratR ratO (ratR.mul s X) D := fun X hX => by
    have z := HomPos.ab_mul2 s X ratR.one D s1 hX
    rw [ratR.one_mul] at z
    exact z
  have W1 := est e q r D δ _ e0 q0 hδ.1 hD r2 b1 (ab_add ratR ratO _ _ _ _ (w A sA) (w' B sB))
  have W2 := est e q r D δ _ e0 q0 hδ.1 hD r2 b1 (ab_add ratR ratO _ _ _ _ (w' A sA) (ng _ _ (w B sB)))
  have hq : ratR.mul (ratR.mul q q) (ratR.add (ratR.mul A A) (ratR.mul B B)) = ratR.one := by
    rw [hAB]
    refine Eq.trans (b := ratR.mul (ratR.mul D q) (ratR.mul D q)) (by lib_ring) ?_
    rw [hD, ratR.one_mul]
  refine ⟨ratR.mul A q, ratR.mul B q, Eq.trans (by lib_ring) hq, ?_, ?_⟩
  · have g : ratR.add (ratR.add (ratR.mul (ratR.mul A q) (ratR.mul A q)) (ratR.neg (ratR.mul (ratR.mul B q) (ratR.mul B q)))) (ratR.neg c) =
        ratR.neg (ratR.mul (ratR.mul e (ratR.mul q q)) (ratR.add (ratR.mul (ratR.add ratR.one (ratR.neg c)) A) (ratR.mul s B))) := by
      refine Eq.trans (b := ratR.add (ratR.add (ratR.mul (ratR.mul A q) (ratR.mul A q)) (ratR.neg (ratR.mul (ratR.mul B q) (ratR.mul B q)))) (ratR.neg (ratR.mul c (ratR.mul (ratR.mul q q) (ratR.add (ratR.mul A A) (ratR.mul B B)))))) ?_ ?_
      · rw [hq]
        lib_ring
      · refine Eq.trans (b := ratR.mul (ratR.mul q q) (ratR.add (ratR.mul A (ratR.add A (ratR.neg (ratR.add (ratR.mul c A) (ratR.mul s B))))) (ratR.neg (ratR.mul B (ratR.add B (ratR.neg (ratR.add (ratR.mul s A) (ratR.neg (ratR.mul c B))))))))) (by lib_ring) ?_
        rw [a1, a2]
        lib_ring
    rw [g]
    exact ng _ _ W1
  · have g : ratR.add (ratR.mul (ratR.add ratR.one ratR.one) (ratR.mul (ratR.mul A q) (ratR.mul B q))) (ratR.neg s) =
        ratR.mul (ratR.mul e (ratR.mul q q)) (ratR.add (ratR.mul s A) (ratR.neg (ratR.mul (ratR.add ratR.one (ratR.neg c)) B))) := by
      refine Eq.trans (b := ratR.add (ratR.mul (ratR.add ratR.one ratR.one) (ratR.mul (ratR.mul A q) (ratR.mul B q))) (ratR.neg (ratR.mul s (ratR.mul (ratR.mul q q) (ratR.add (ratR.mul A A) (ratR.mul B B)))))) ?_ ?_
      · rw [hq]
        lib_ring
      · refine Eq.trans (b := ratR.mul (ratR.mul q q) (ratR.add (ratR.mul B (ratR.add A (ratR.neg (ratR.add (ratR.mul c A) (ratR.mul s B))))) (ratR.mul A (ratR.add B (ratR.neg (ratR.add (ratR.mul s A) (ratR.neg (ratR.mul c B)))))))) (by lib_ring) ?_
        rw [a1, a2]
        lib_ring
    rw [g]
    exact W2

/-- **a rational square root on the circle** -/
theorem root (c s δ : Q) (h : (ratR.add (ratR.mul c c) (ratR.mul s s)) = ratR.one) (hδ : YMChain.Pos ratR ratO δ) :
    ∃ x y, ratR.add (ratR.mul x x) (ratR.mul y y) = ratR.one ∧ ab ratR ratO (ratR.add (ratR.add (ratR.mul x x) (ratR.neg (ratR.mul y y))) (ratR.neg c)) δ ∧
      ab ratR ratO (ratR.add (ratR.mul (ratR.add ratR.one ratR.one) (ratR.mul x y)) (ratR.neg s)) δ := by
  cases ratO.le_total ratR.zero c with
  | inl c0 => exact root0 c s δ h c0 hδ
  | inr c0 =>
    obtain ⟨x, y, e, a, b⟩ := root0 (ratR.neg c) (ratR.neg s) δ (Eq.trans (by lib_ring) h) (of_cert ratR ratO _ _ _ (to_sub ratR ratO _ _ c0) (by lib_ring)) hδ
    refine ⟨ratR.neg y, x, Eq.trans (by lib_ring) e, ?_, ?_⟩
    · have a := ng _ _ a
      rw [show ratR.neg (ratR.add (ratR.add (ratR.mul x x) (ratR.neg (ratR.mul y y))) (ratR.neg (ratR.neg c))) = ratR.add (ratR.add (ratR.mul (ratR.neg y) (ratR.neg y)) (ratR.neg (ratR.mul x x))) (ratR.neg c) from by lib_ring] at a
      exact a
    · have b := ng _ _ b
      rw [show ratR.neg (ratR.add (ratR.mul (ratR.add ratR.one ratR.one) (ratR.mul x y)) (ratR.neg (ratR.neg s))) = ratR.add (ratR.mul (ratR.add ratR.one ratR.one) (ratR.mul (ratR.neg y) x)) (ratR.neg s) from by lib_ring] at b
      exact b

theorem nr_ab (δ c s c' s' : Q) (a : ab ratR ratO (ratR.add c' (ratR.neg c)) δ) (b : ab ratR ratO (ratR.add s' (ratR.neg s)) δ) : Nr δ c s c' s' := by
  have k : ∀ x : Q, ab ratR ratO x δ → ratO.le (ratR.neg δ) x := fun x h => of_cert ratR ratO _ _ _ (to_sub ratR ratO _ _ h.2) (by lib_ring)
  exact ⟨⟨a.1, k _ a⟩, ⟨b.1, k _ b⟩⟩

/-- **the trees** -/
theorem tree (δ : Q) (hδ : YMChain.Pos ratR ratO δ) : ∀ (j : Nat) (c s : Q), (ratR.add (ratR.mul c c) (ratR.mul s s)) = ratR.one → ∃ t : Tr j, On t ∧ Fit δ t ∧ Nr δ c s (rt t).1 (rt t).2
  | 0, c, s, h => by
    have z : ∀ x : Q, ab ratR ratO (ratR.add x (ratR.neg x)) δ := fun x => by
      rw [show ratR.add x (ratR.neg x) = ratR.zero from by lib_ring]
      exact ab_zero ratR ratO _ hδ.1
    exact ⟨Tr.en c s, h, trivial, nr_ab δ c s c s (z c) (z s)⟩
  | j + 1, c, s, h => by
    obtain ⟨x, y, e, a, b⟩ := root c s δ h hδ
    obtain ⟨l, l1, l2, l3⟩ := tree δ hδ j x y e
    obtain ⟨r, r1, r2, r3⟩ := tree δ hδ j (ratR.neg x) (ratR.neg y) (Eq.trans (by lib_ring) e)
    exact ⟨Tr.br x y l r, ⟨e, l1, r1⟩, ⟨⟨nr_s _ _ _ _ _ l3, nr_s _ _ _ _ _ r3⟩, l2, r2⟩, nr_ab δ c s _ _ a b⟩

/-- **rational modes of a ring with any twist** -/
theorem modes (δ : Q) (hδ : YMChain.Pos ratR ratO δ) (δ1 : ratO.le δ ratR.one) (j : Nat) (c s : Q) (h : (ratR.add (ratR.mul c c) (ratR.mul s s)) = ratR.one) :
    ∃ t : Tr j, Ob (sd (ps j) (ps j)) (ks j) (pT t) (pR t) (l2 j) ∧ ∀ f : Sum (Pt j) (Pt j) → Q,
      ratO.le (ratR.mul (l2 j) (En j c s f)) (ratR.add (Dg t f) (ratR.mul (l2 j) (ratR.mul (er δ (j + 1)) (Nm j f)))) ∧
      ratO.le (Dg t f) (ratR.add (ratR.mul (l2 j) (En j c s f)) (ratR.mul (l2 j) (ratR.mul (er δ (j + 1)) (Nm j f)))) := by
  obtain ⟨t, t1, t2, t3⟩ := tree δ hδ j c s h
  refine ⟨t, full t t1, fun f => ?_⟩
  obtain ⟨a, b⟩ := diag δ hδ.1 δ1 t t1 t2 f
  have u := nudgE j δ _ _ c s hδ.1 δ1 (rt_on t t1) (nr_s _ _ _ _ _ t3) f
  have v := nudgE j δ c s _ _ hδ.1 δ1 h t3 f
  have L0 := l2_nn j
  show ratO.le (ratR.mul (l2 j) (En j c s f)) (ratR.add (Dg t f) (ratR.mul (l2 j) (ratR.mul (ratR.add (er δ j) (kp δ)) (Nm j f)))) ∧
    ratO.le (Dg t f) (ratR.add (ratR.mul (l2 j) (En j c s f)) (ratR.mul (l2 j) (ratR.mul (ratR.add (er δ j) (kp δ)) (Nm j f))))
  generalize En j c s f = X at u v ⊢
  generalize En j (rt t).1 (rt t).2 f = Y at a b u v
  generalize Dg t f = S at a b ⊢
  generalize Nm j f = N at a b u v ⊢
  generalize l2 j = L at a b L0 ⊢
  generalize er δ j = e at a b ⊢
  generalize kp δ = κ at u v ⊢
  exact ⟨of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ a) (ratO.mul_nonneg _ _ L0 (to_sub ratR ratO _ _ u))) (by lib_ring),
    of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ b) (ratO.mul_nonneg _ _ L0 (to_sub ratR ratO _ _ v))) (by lib_ring)⟩

end TreeFit
#print axioms TreeFit.ng
#print axioms TreeFit.sq0
#print axioms TreeFit.f1
#print axioms TreeFit.f2
#print axioms TreeFit.est
#print axioms TreeFit.root0
#print axioms TreeFit.root
#print axioms TreeFit.nr_ab
#print axioms TreeFit.tree
#print axioms TreeFit.modes
