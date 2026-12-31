/-
  ym/GridIv — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47m-9b2, part 20): ym/BumpErr.Be for one group variable.
  The first sum is a finite sum over SU(2) which is exact for polynomials of degree 8 M, the second one the sum over the grid of ym/GridPt.
    S_sy      re a b* = re b a*
    iv_e      the sum of the bump over the first variable does not depend on its centre: the bump is a polynomial of degree 8 M
    Os t τ ε  the change of f: f(y) ≤ τ f(x) + ε when re x y* ≥ t
    osc       near points by Os, far points because the bump is at most ζ there
    be        **all the conditions Be from Os, for a good degree M and small steps**
  The condition Os is an assumption; for the powers of the kernel of a box it is not proved here.
  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.GridCon
import ym.SmallVol

namespace GridIv

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec (to_sub of_cert nn_add)
open SU2Char (cN)
open GridCmp GridBump CayLink BumpIn GridCount GridBe GridCnt GridPt GridCon
open TwistGap (V3 H4 nr qn qm qc)
open YMChain (Pos)
open CubeMono (I I_cg)
open StepCost (S)
open SliceGp (Un unG)
open PolyInv (Ri Li)
open LinkInv (Pd)
open GqPoly (dk)
open SmallVol (f0 fM fM_pd)

theorem S_sy (a b : H4 Q) : S ratR a b = S ratR b a := by
  rw [S_e, S_e]
  lib_ring

/-- the grid point as an element of the group -/
def gu (η h : Q) (t : Nat × Nat × Nat) : Un ratR := ⟨gp η h t.1 t.2.1 t.2.2, gp_un η h t.1 t.2.1 t.2.2⟩

theorem ha_f (l : Q) (hl : ratR.add l l = ratR.one) (g u : H4 Q) : ha l g u = f0 l (S ratR u g) := by
  unfold ha SmallVol.f0
  rw [S_sy g u]
  generalize S ratR u g = s
  refine Eq.trans ?_ (congrArg (fun o => ratR.add o (ratR.neg (ratR.mul l (ratR.add ratR.one (ratR.neg s))))) hl)
  show ratR.mul l (ratR.add ratR.one s) = ratR.add (ratR.add l l) (ratR.neg (ratR.mul l (ratR.add ratR.one (ratR.neg s))))
  lib_ring

/-- **the sum of the bump over the group** -/
theorem iv_e (l : Q) (hl : ratR.add l l = ratR.one) (M E : Nat) (hE : dk 4 M ≤ E) (w1 : Un ratR → Q) (l1 : List (Un ratR))
    (hq : ∀ f, Pd E f → Ri ratR (unG ratR) w1 l1 f ∧ Li ratR (unG ratR) w1 l1 f) (g : Un ratR) :
    I ratR w1 l1 (fun u => PolyCut.pw ratR (ha l g.1 u.1) M) = LinkVol.Z1 ratR w1 l1 (fM l M) := by
  have r := (hq _ (PolyMap.pd_le (dk 4 M) E hE _ (fM_pd l M))).1 ((unG ratR).iv g)
  refine Eq.trans (I_cg ratR w1 l1 _ _ (fun u => ?_)) r
  show PolyCut.pw ratR (ha l g.1 u.1) M = PolyCut.pw ratR (f0 l (S ratR u.1 g.1)) M
  rw [ha_f l hl]

/-! ## the change of the function -/

/-- **the change of f at points with re x y* ≥ t** -/
def Os (t τ ε : Q) (f : Un ratR → Q) : Prop := ∀ x y : Un ratR, ratO.le t (S ratR x.1 y.1) → ratO.le (f y) (ratR.add (ratR.mul τ (f x)) ε)

theorem osc (l : Q) (hl : ratR.add l l = ratR.one) (l0 : ratO.le ratR.zero l) (M : Nat) (t τ ε ζ F e : Q) (f : Un ratR → Q)
    (t0 : ratO.le ratR.zero τ) (e0 : ratO.le ratR.zero ε) (f0 : ∀ x, ratO.le ratR.zero (f x)) (fF : ∀ x, ratO.le (f x) F) (o : Os t τ ε f)
    (hζ : ∀ s, ratO.le ratR.zero s → ratO.le s (ratR.mul l (ratR.add ratR.one t)) → ratO.le (PolyCut.pw ratR s M) ζ)
    (h1 : ratO.le ratR.zero e) (h2 : ratO.le (ratR.mul ζ F) e) (g x y z : Un ratR) (hg : (g = y ∧ z = x) ∨ (g = x ∧ z = y)) :
    ratO.le (ratR.mul (PolyCut.pw ratR (ha l g.1 z.1) M) (f y)) (ratR.add (ratR.add (ratR.mul τ (ratR.mul (PolyCut.pw ratR (ha l g.1 z.1) M) (f x))) (ratR.mul ε (PolyCut.pw ratR (ha l g.1 z.1) M))) (ratR.mul e ratR.one)) := by
  have es : S ratR x.1 y.1 = S ratR g.1 z.1 := by
    cases hg with
    | inl k =>
      rw [k.1, k.2]
      exact S_sy _ _
    | inr k => rw [k.1, k.2]
  have b := ha_01 l hl l0 g.1 z.1 g.2 z.2
  have k := pw_1 _ b M
  cases ratO.le_total t (S ratR x.1 y.1) with
  | inl c =>
    have a := ratO.mul_nonneg _ _ k.1 (to_sub ratR ratO _ _ (o x y c))
    generalize PolyCut.pw ratR (ha l g.1 z.1) M = v at a ⊢
    exact of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ a h1) (by lib_ring)
  | inr c =>
    rw [es] at c
    have c' : ratO.le (ha l g.1 z.1) (ratR.mul l (ratR.add ratR.one t)) := by
      unfold ha
      exact of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ l0 (to_sub ratR ratO _ _ c)) (by lib_ring)
    have m := hζ _ b.1 c'
    have p1 := ratO.mul_nonneg _ _ (to_sub ratR ratO _ _ m) (ratO.le_trans _ _ _ (f0 y) (fF y))
    have p2 := ratO.mul_nonneg _ _ k.1 (to_sub ratR ratO _ _ (fF y))
    have p3 := ratO.mul_nonneg _ _ t0 (ratO.mul_nonneg _ _ k.1 (f0 x))
    have p4 := ratO.mul_nonneg _ _ e0 k.1
    generalize PolyCut.pw ratR (ha l g.1 z.1) M = v at p1 p2 p3 p4 ⊢
    exact of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ p1 p2) (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ p3 p4) (to_sub ratR ratO _ _ h2))) (by lib_ring)

/-- **the conditions Be for one group variable** -/
theorem be (M : Nat) (η δ μ l : Q) (p q : Nat) (e0 : Pos ratR ratO η) (d0 : Pos ratR ratO δ) (d1 : ratO.le δ ratR.one) (m0 : ratO.le ratR.zero μ)
    (m1 : ratO.le (ratR.mul μ (ratR.add ratR.one (rr η))) ratR.one) (em : ratR.mul μ (cN ratR q) = cN ratR p) (hp : 1 ≤ p) (hpq : p ≤ q)
    (hl : ratR.add l l = ratR.one) (l0 : ratO.le ratR.zero l)
    (h3 : ratO.le (ratR.add (ratR.add (ratR.mul (D8 η) (D8 η)) (ratR.mul (D8 η) (D8 η))) (ratR.mul (D8 η) (D8 η))) ratR.one) (hM : Gd η δ M) :
    ∃ s, Pos ratR ratO s ∧ ∀ (h : Q) (a N : Nat), ratO.le ratR.zero h → Ah η h a → ratO.le h η → a * 8 = q * N → ratO.le (ratR.mul (cN ratR p) h) s →
      ∀ (m : Q), (∀ x : H4 Q, qn ratR x = ratR.one → ratO.le (GridCmp.s3 ratR (fun b c d => PolyCut.pw ratR (ha l (gp η h b c d) x) (M + M)) (a * 8)) m) →
      ∀ (n1 ε e' : Q), cu p n1 = cu q (ratR.mul (ratR.add ratR.one (ratR.add δ (ratR.add δ δ))) (Rf η h a (M + M))) → ratO.le ratR.zero e' →
        ratO.le (ratR.mul m ε) e' → ratO.le (ratR.mul (ratR.mul (ratR.add ratR.one (ratR.neg δ)) (Rf η h a (M + M))) ε) e' →
      ∀ (E : Nat) (w1 : Un ratR → Q) (l1 : List (Un ratR)), dk 4 (M + M) ≤ E → (∀ f, Pd E f → Ri ratR (unG ratR) w1 l1 f ∧ Li ratR (unG ratR) w1 l1 f) →
      ∀ (f : Un ratR → Q) (t τ ε2 ζ F e : Q), (∀ x, ratO.le ratR.zero (f x)) → (∀ x, ratO.le (f x) F) → (∀ x, Sm η x.1 ∨ ratO.le (f x) ε) →
        ratO.le ratR.zero τ → ratO.le ratR.zero ε2 → Os t τ ε2 f →
        (∀ s, ratO.le ratR.zero s → ratO.le s (ratR.mul l (ratR.add ratR.one t)) → ratO.le (PolyCut.pw ratR s (M + M)) ζ) →
        ratO.le ratR.zero e → ratO.le (ratR.mul ζ F) e →
        BumpErr.Be ratR ratO w1 l1 (fun _ => ratR.one) (t3 (a * 8)) (gu η h) (fun x t => PolyCut.pw ratR (ha l (gp η h t.1 t.2.1 t.2.2) x.1) (M + M)) f
          (LinkVol.Z1 ratR w1 l1 (fM l (M + M))) τ (ratR.mul (ratR.add ratR.one (ratR.neg δ)) (Rf η h a (M + M))) n1 e e' ε2 m := by
  obtain ⟨s, s0, H⟩ := con M η δ μ l p q e0 d0 d1 m0 m1 em hp hpq hl l0 h3 hM
  refine ⟨s, s0, fun h a N h0 g hη eN hh m hJ n1 ε e' hn ep c1 c2 E w1 l1 hE hq f t τ ε2 ζ F e f0 fF hs t0 e20 o hζ k1 k2 => ?_⟩
  have C := H h a N h0 g hη eN hh m hJ n1 ε e' hn ep c1 c2 (fun x : Un ratR => x.1) f (fun x => x.2) f0 hs
  exact {
    iv := fun y => iv_e l hl (M + M) E hE w1 l1 hq (gu η h y)
    up := fun x y => osc l hl l0 (M + M) t τ ε2 ζ F e f t0 e20 f0 fF o hζ k1 k2 (gu η h y) x (gu η h y) x (Or.inl ⟨rfl, rfl⟩)
    lo := fun x y => osc l hl l0 (M + M) t τ ε2 ζ F e f t0 e20 f0 fF o hζ k1 k2 (gu η h y) (gu η h y) x x (Or.inr ⟨rfl, rfl⟩)
    cu := fun x => (C x).1
    cl := fun x => (C x).2
    mm := fun x => by
      rw [I_t3 (fun b c d => PolyCut.pw ratR (ha l (gp η h b c d) x.1) (M + M)) (a * 8)]
      exact hJ x.1 x.2 }

end GridIv
#print axioms GridIv.S_sy
#print axioms GridIv.ha_f
#print axioms GridIv.iv_e
#print axioms GridIv.osc
#print axioms GridIv.be
