/-
  ym/R2a7FoldB — T45, G56e-4b5 [T1] (R2a-7h, step h3): the real α, P = u·α + 2x·β of R2a7Tot against the folded
  homogeneous lower bounds (σ for 10⁴·L²x in the t-bin tl ≤ σ ≤ th, u = 1 − w, q = 1 − x, ρ = w·q^{2m}, z = w^m q^{m²}):
      wq_f     σ − th·u − th·x ≤ σ·(w·q)
      al_bin   0 ≤ QsH  ⇒  ALFal ≤ 10⁶σ⁸·(T·PH)·α          (T = (tl·u)·(σu)², PH = L6uH·L6xH)
      al0_bin  QsH ≤ 0  ⇒  ALFal0 ≤ 10⁶σ⁸·T·α
      p_bin    0 ≤ QPH  ⇒  ALFp ≤ 10⁶σ⁸·(F·PH)·P             (F = (tl·u)²(σu)²(th·u))
      p0_bin   QPH ≤ 0  ⇒  ALFp0 ≤ 10⁶σ⁸·F·P
  under 0 ≤ w ≤ 1, 0 < u, 6u ≤ 1, 0 ≤ x ≤ 1, 3 ≤ m·u ≤ 3 + 2u, m = M + 6, m² = N + 6, the fold side conditions
  5·th·u ≤ 3σ, 2·th²u² ≤ 9σ², 5u² ≤ 9 (and 64256x ≤ 64000u for P), and the moment bounds 10⁶·M_k ≤ L^{k+1}·G_k.
  Lean 4 core only, no axioms.
-/
import ym.R2a7FoldA
import ym.R2a7FoldR
import ym.R2a7Zb

namespace R2a7FoldB

open YMChain LinkIntegral SU2Char QBinom

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

def WQ (σ th u x : R) : R := K.add (K.add σ (K.neg (K.mul th u))) (K.neg (K.mul th x))
def T (σ tl u : R) : R := K.mul (K.mul tl u) (K.mul (K.mul σ u) (K.mul σ u))
def F (σ th tl u : R) : R := K.mul (K.mul (K.mul tl u) (K.mul tl u)) (K.mul (K.mul (K.mul σ u) (K.mul σ u)) (K.mul th u))
def Gq (th tl u : R) : R := K.mul (K.mul tl u) (K.mul th u)
def PH (σ th u x : R) : R := K.mul (R2a7Fold.L6uH K σ th u) (R2a7Fold.L6xH K σ th u x)
def Zf (σ th u : R) : R := K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul σ σ) σ) σ) σ) σ) (K.mul (K.mul (K.mul th σ) (K.mul th σ)) (K.mul th σ))) (K.mul (cN K 518400) (pwR K u 12))
def QPH (σ th tl u x : R) : R :=
  K.add (K.mul u (K.mul (Gq K th tl u) (R2a7FoldQ.QsH K σ th tl u x))) (K.mul (K.mul (cN K 2) x) (R2a7FoldQ.Q0H K σ th tl u x))
def ALFal (σ th tl u x : R) (Ln : Nat) (G : Nat → Nat) : R :=
  K.add (K.mul (K.mul (T K σ tl u) (PH K σ th u x)) (R2a7FoldA.A0 K σ (WQ K σ th u x) (R2a7FoldR.RH1 K σ th u x Ln G) 7))
    (K.neg (K.mul (K.mul (cN K 1000000) (pwR K σ (7 + 1))) (K.mul (Zf K σ th u) (R2a7FoldQ.QsH K σ th tl u x))))
def ALFal0 (σ th tl u x : R) (Ln : Nat) (G : Nat → Nat) : R :=
  K.mul (T K σ tl u) (R2a7FoldA.A0 K σ (WQ K σ th u x) (R2a7FoldR.RH1 K σ th u x Ln G) 7)
def ALFp (σ th tl u x : R) (Ln : Nat) (G : Nat → Nat) : R :=
  K.add (K.mul (K.mul (F K σ th tl u) (PH K σ th u x))
      (R2a7FoldA.P0 K σ u x (WQ K σ th u x) (R2a7FoldR.RH1 K σ th u x Ln G) (R2a7FoldR.RH2 K σ th u x Ln (fun k => G (k + 11))) 7))
    (K.neg (K.mul (K.mul (cN K 1000000) (pwR K σ (7 + 1))) (K.mul (Zf K σ th u) (QPH K σ th tl u x))))
def ALFp0 (σ th tl u x : R) (Ln : Nat) (G : Nat → Nat) : R :=
  K.mul (F K σ th tl u) (R2a7FoldA.P0 K σ u x (WQ K σ th u x) (R2a7FoldR.RH1 K σ th u x Ln G) (R2a7FoldR.RH2 K σ th u x Ln (fun k => G (k + 11))) 7)

theorem wq_f (h1 : O.le K.zero K.one) (σ th w x : R) (hσ0 : O.le K.zero σ) (hσt : O.le σ th)
    (hu0 : O.le K.zero (K.add K.one (K.neg w))) (hx0 : O.le K.zero x) :
    O.le (WQ K σ th (K.add K.one (K.neg w)) x) (K.mul σ (K.mul w (K.add K.one (K.neg x)))) := by
  have a := O.mul_le_mul_right _ _ _ hσt hu0
  have b := O.mul_le_mul_right _ _ _ hσt hx0
  have c := O.mul_nonneg _ _ hσ0 (O.mul_nonneg _ _ hu0 hx0)
  have s := O.add_le_add _ _ _ _ (O.add_le_add _ _ _ _ (O.le_refl σ) (R2aAbs.negle K O _ _ a)) (R2aAbs.negle K O _ _ b)
  have s2 := O.add_le_add _ _ _ _ s c
  refine O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ s2 (N0Close.le_eq K O _ _ ?_))
  · unfold WQ
    lib_ring
  · lib_ring

/-- the common real facts of one point -/
theorem ew (w : R) : K.add K.one (K.neg (K.add K.one (K.neg w))) = w := by lib_ring

/-- the hypotheses shared by the four kinds, as the derived facts used by the folds -/
theorem facts (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (w x σ th : R) (m M N : Nat)
    (hw0 : O.le K.zero w) (hw1 : O.le w K.one) (hu : YMChain.Pos K O (K.add K.one (K.neg w)))
    (hu6 : O.le (K.mul (cN K 6) (K.add K.one (K.neg w))) (cN K 1)) (hx0 : O.le K.zero x) (hx1 : O.le x K.one)
    (hσ0 : O.le K.zero σ) (hσt : O.le σ th) (hM6 : m = M + 6) (hN6 : m * m = N + 6)
    (hmu0 : O.le (cN K 3) (K.mul (cN K m) (K.add K.one (K.neg w))))
    (hmu : O.le (K.mul (cN K m) (K.add K.one (K.neg w))) (K.add (cN K 3) (K.mul (cN K 2) (K.add K.one (K.neg w)))))
    (h5 : O.le (K.mul (cN K 5) (K.mul th (K.add K.one (K.neg w)))) (K.mul (cN K 3) σ))
    (h9 : O.le (K.mul (cN K 2) (K.mul (K.mul th th) (K.mul (K.add K.one (K.neg w)) (K.add K.one (K.neg w))))) (K.mul (cN K 9) (K.mul σ σ)))
    (hu9 : O.le (K.mul (cN K 5) (K.mul (K.add K.one (K.neg w)) (K.add K.one (K.neg w)))) (cN K 9)) :
    O.le K.zero (K.mul (pwR K w m) (pwR K (K.add K.one (K.neg x)) (m * m))) ∧
    O.le K.zero (PH K σ th (K.add K.one (K.neg w)) x) ∧
    O.le (K.mul (K.mul (pwR K w m) (pwR K (K.add K.one (K.neg x)) (m * m))) (PH K σ th (K.add K.one (K.neg w)) x))
      (Zf K σ th (K.add K.one (K.neg w))) ∧
    O.le K.zero (K.add K.one (K.neg (K.mul w (pwR K (K.add K.one (K.neg x)) (2 * m))))) ∧
    O.le (K.mul (K.mul σ (K.add K.one (K.neg w))) (K.add K.one (K.neg (K.mul w (pwR K (K.add K.one (K.neg x)) (2 * m))))))
      (R2a7FoldQ.VH K σ th (K.add K.one (K.neg w)) x) := by
  have hu0 := hu.1
  have hu1 : O.le (K.add K.one (K.neg w)) K.one :=
    O.le_trans _ _ _ (O.add_le_add _ _ _ _ (O.le_refl K.one) (R2aAbs.negle K O _ _ hw0)) (N0Close.le_eq K O _ _ (by lib_ring))
  have hq0 : O.le K.zero (K.add K.one (K.neg x)) := BDom.subNN K O _ _ hx1
  have hq1 : O.le (K.add K.one (K.neg x)) K.one :=
    O.le_trans _ _ _ (O.add_le_add _ _ _ _ (O.le_refl K.one) (R2aAbs.negle K O _ _ hx0)) (N0Close.le_eq K O _ _ (by lib_ring))
  have hz0 : O.le K.zero (K.mul (pwR K w m) (pwR K (K.add K.one (K.neg x)) (m * m))) :=
    O.mul_nonneg _ _ (AreaLower.pw_nn K O w hw0 h1 m) (AreaLower.pw_nn K O _ hq0 h1 (m * m))
  have zb := R2a7Zb.zfull K O h1 h10 _ x hu hu6 hx0 hx1 m M N hM6 hN6 hmu0
  rw [ew K w] at zb
  have l6u := R2a7Fold.l6u_f K O h1 σ th _ hu0 hσ0 hσt h5
  have l6x := R2a7Fold.l6x_f K O h1 σ th _ x hu0 hx0 hσ0 hσt h9 hu9
  have zf := R2a7Fold.z_f K O h1 σ th _ x _ hu0 hx0 hσ0 hσt h5 h9 hu9 hz0 zb
  have vl := R2a7Qb.vle K O h1 _ x hu0 hu1 hx0 hx1 m
  rw [ew K w] at vl
  have hρ1 : O.le (K.mul w (pwR K (K.add K.one (K.neg x)) (2 * m))) K.one :=
    O.le_trans _ _ _ (R2aT6.pm K O _ _ _ _ hw0 hw1 (AreaLower.pw_nn K O _ hq0 h1 _)
      (O.le_trans _ _ _ (GaussMom.pw_le K O h1 _ K.one hq0 hq1 _) (N0Close.le_eq K O _ _ (LinkIntegral.pw_one' K _)))).1
      (N0Close.le_eq K O _ _ (by lib_ring))
  have hv0 := BDom.subNN K O _ _ hρ1
  exact ⟨hz0, O.mul_nonneg _ _ l6u.1 l6x.1, zf, hv0, R2a7FoldQ.cv_le K O h1 σ th _ x _ m hu0 hx0 hσ0 hσt hmu vl⟩

set_option maxHeartbeats 0 in
theorem al_bin (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (w x σ th tl : R) (m M N Ln : Nat) (G : Nat → Nat)
    (hw0 : O.le K.zero w) (hw1 : O.le w K.one) (hu : YMChain.Pos K O (K.add K.one (K.neg w)))
    (hu6 : O.le (K.mul (cN K 6) (K.add K.one (K.neg w))) (cN K 1)) (hx0 : O.le K.zero x) (hx1 : O.le x K.one)
    (hσ0 : O.le K.zero σ) (htl0 : O.le K.zero tl) (htlσ : O.le tl σ) (hσt : O.le σ th) (hM6 : m = M + 6) (hN6 : m * m = N + 6)
    (hmu0 : O.le (cN K 3) (K.mul (cN K m) (K.add K.one (K.neg w))))
    (hmu : O.le (K.mul (cN K m) (K.add K.one (K.neg w))) (K.add (cN K 3) (K.mul (cN K 2) (K.add K.one (K.neg w)))))
    (h5 : O.le (K.mul (cN K 5) (K.mul th (K.add K.one (K.neg w)))) (K.mul (cN K 3) σ))
    (h9 : O.le (K.mul (cN K 2) (K.mul (K.mul th th) (K.mul (K.add K.one (K.neg w)) (K.add K.one (K.neg w))))) (K.mul (cN K 9) (K.mul σ σ)))
    (hu9 : O.le (K.mul (cN K 5) (K.mul (K.add K.one (K.neg w)) (K.add K.one (K.neg w)))) (cN K 9))
    (hMa : ∀ k, k < 10 → O.le (K.mul (cN K 1000000) (sumN K (fun i => K.mul (pwR K (cN K i) k) (pwR K (K.add K.one (K.neg x)) (i * i))) m)) (K.mul (pwR K (cN K Ln) (k + 1)) (cN K (G k))))
    (hQ : O.le K.zero (R2a7FoldQ.QsH K σ th tl (K.add K.one (K.neg w)) x)) :
    O.le (ALFal K σ th tl (K.add K.one (K.neg w)) x Ln G) (K.mul (K.mul (K.mul (cN K 1000000) (pwR K σ (7 + 1))) (K.mul (T K σ tl (K.add K.one (K.neg w))) (PH K σ th (K.add K.one (K.neg w)) x))) (R2a7FoldA.alR K (K.mul w (K.add K.one (K.neg x))) (R2a7Tot.R1 K w x m) (K.mul (pwR K w m) (pwR K (K.add K.one (K.neg x)) (m * m))) (R2a7Qb.Qs K (cN K m) (R2a7EndB.X0 K (K.mul w (pwR K (K.add K.one (K.neg x)) (2 * m))) (K.add K.one (K.neg x))) (K.mul w (pwR K (K.add K.one (K.neg x)) (2 * m)))))) := by
  have hu0 := hu.1
  have fc := facts K O h1 h10 w x σ th m M N hw0 hw1 hu hu6 hx0 hx1 hσ0 hσt hM6 hN6 hmu0 hmu h5 h9 hu9
  have hwq := wq_f K O h1 σ th w x hσ0 hσt hu0 hx0
  have hR1 := R2a7FoldR.rfold1 K O h1 σ th w x m Ln G hσ0 hσt hu0 hx0 hMa
  have qs := R2a7FoldQ.qs_f K O h1 σ th tl _ x _ m hu0 hx0 hσ0 htl0 htlσ hσt hmu fc.2.2.2.1 fc.2.2.2.2
  have hT : O.le K.zero (T K σ tl (K.add K.one (K.neg w))) :=
    O.mul_nonneg _ _ (O.mul_nonneg _ _ htl0 hu0) (O.mul_nonneg _ _ (O.mul_nonneg _ _ hσ0 hu0) (O.mul_nonneg _ _ hσ0 hu0))
  exact R2a7FoldA.alpha_f K O h1 σ _ _ _ _ _ _ _ _ _ _ 7 hσ0 hT fc.2.1 hwq hR1 (O.mul_nonneg _ _ fc.1 fc.2.1) fc.2.2.1 qs hQ

set_option maxHeartbeats 0 in
theorem al0_bin (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (w x σ th tl : R) (m M N Ln : Nat) (G : Nat → Nat)
    (hw0 : O.le K.zero w) (hw1 : O.le w K.one) (hu : YMChain.Pos K O (K.add K.one (K.neg w)))
    (hu6 : O.le (K.mul (cN K 6) (K.add K.one (K.neg w))) (cN K 1)) (hx0 : O.le K.zero x) (hx1 : O.le x K.one)
    (hσ0 : O.le K.zero σ) (htl0 : O.le K.zero tl) (htlσ : O.le tl σ) (hσt : O.le σ th) (hM6 : m = M + 6) (hN6 : m * m = N + 6)
    (hmu0 : O.le (cN K 3) (K.mul (cN K m) (K.add K.one (K.neg w))))
    (hmu : O.le (K.mul (cN K m) (K.add K.one (K.neg w))) (K.add (cN K 3) (K.mul (cN K 2) (K.add K.one (K.neg w)))))
    (h5 : O.le (K.mul (cN K 5) (K.mul th (K.add K.one (K.neg w)))) (K.mul (cN K 3) σ))
    (h9 : O.le (K.mul (cN K 2) (K.mul (K.mul th th) (K.mul (K.add K.one (K.neg w)) (K.add K.one (K.neg w))))) (K.mul (cN K 9) (K.mul σ σ)))
    (hu9 : O.le (K.mul (cN K 5) (K.mul (K.add K.one (K.neg w)) (K.add K.one (K.neg w)))) (cN K 9))
    (hMa : ∀ k, k < 10 → O.le (K.mul (cN K 1000000) (sumN K (fun i => K.mul (pwR K (cN K i) k) (pwR K (K.add K.one (K.neg x)) (i * i))) m)) (K.mul (pwR K (cN K Ln) (k + 1)) (cN K (G k))))
    (hQ : O.le (R2a7FoldQ.QsH K σ th tl (K.add K.one (K.neg w)) x) K.zero) :
    O.le (ALFal0 K σ th tl (K.add K.one (K.neg w)) x Ln G) (K.mul (K.mul (K.mul (cN K 1000000) (pwR K σ (7 + 1))) (T K σ tl (K.add K.one (K.neg w)))) (R2a7FoldA.alR K (K.mul w (K.add K.one (K.neg x))) (R2a7Tot.R1 K w x m) (K.mul (pwR K w m) (pwR K (K.add K.one (K.neg x)) (m * m))) (R2a7Qb.Qs K (cN K m) (R2a7EndB.X0 K (K.mul w (pwR K (K.add K.one (K.neg x)) (2 * m))) (K.add K.one (K.neg x))) (K.mul w (pwR K (K.add K.one (K.neg x)) (2 * m)))))) := by
  have hu0 := hu.1
  have fc := facts K O h1 h10 w x σ th m M N hw0 hw1 hu hu6 hx0 hx1 hσ0 hσt hM6 hN6 hmu0 hmu h5 h9 hu9
  have hwq := wq_f K O h1 σ th w x hσ0 hσt hu0 hx0
  have hR1 := R2a7FoldR.rfold1 K O h1 σ th w x m Ln G hσ0 hσt hu0 hx0 hMa
  have qs := R2a7FoldQ.qs_f K O h1 σ th tl _ x _ m hu0 hx0 hσ0 htl0 htlσ hσt hmu fc.2.2.2.1 fc.2.2.2.2
  have hT : O.le K.zero (T K σ tl (K.add K.one (K.neg w))) :=
    O.mul_nonneg _ _ (O.mul_nonneg _ _ htl0 hu0) (O.mul_nonneg _ _ (O.mul_nonneg _ _ hσ0 hu0) (O.mul_nonneg _ _ hσ0 hu0))
  exact R2a7FoldA.alpha0_f K O h1 σ _ _ _ _ _ _ _ _ 7 hσ0 hT hwq hR1 fc.1 qs hQ

set_option maxHeartbeats 0 in
theorem p_bin (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (w x σ th tl : R) (m M N Ln : Nat) (G : Nat → Nat)
    (hw0 : O.le K.zero w) (hw1 : O.le w K.one) (hu : YMChain.Pos K O (K.add K.one (K.neg w)))
    (hu6 : O.le (K.mul (cN K 6) (K.add K.one (K.neg w))) (cN K 1)) (hx0 : O.le K.zero x) (hx1 : O.le x K.one)
    (hσ0 : O.le K.zero σ) (htl0 : O.le K.zero tl) (htlσ : O.le tl σ) (hσt : O.le σ th) (hM6 : m = M + 6) (hN6 : m * m = N + 6)
    (hmu0 : O.le (cN K 3) (K.mul (cN K m) (K.add K.one (K.neg w))))
    (hmu : O.le (K.mul (cN K m) (K.add K.one (K.neg w))) (K.add (cN K 3) (K.mul (cN K 2) (K.add K.one (K.neg w)))))
    (h5 : O.le (K.mul (cN K 5) (K.mul th (K.add K.one (K.neg w)))) (K.mul (cN K 3) σ))
    (h9 : O.le (K.mul (cN K 2) (K.mul (K.mul th th) (K.mul (K.add K.one (K.neg w)) (K.add K.one (K.neg w))))) (K.mul (cN K 9) (K.mul σ σ)))
    (hu9 : O.le (K.mul (cN K 5) (K.mul (K.add K.one (K.neg w)) (K.add K.one (K.neg w)))) (cN K 9))
    (hMa : ∀ k, k < 10 → O.le (K.mul (cN K 1000000) (sumN K (fun i => K.mul (pwR K (cN K i) k) (pwR K (K.add K.one (K.neg x)) (i * i))) m)) (K.mul (pwR K (cN K Ln) (k + 1)) (cN K (G k))))
    (hMb : ∀ k, k < 11 → O.le (K.mul (cN K 1000000) (sumN K (fun i => K.mul (pwR K (cN K i) k) (pwR K (K.add K.one (K.neg x)) (i * i))) m)) (K.mul (pwR K (cN K Ln) (k + 1)) (cN K (G (k + 11)))))
    (hcoef : O.le (K.mul (cN K 64256) x) (K.mul (cN K 64000) (K.add K.one (K.neg w))))
    (hQ : O.le K.zero (QPH K σ th tl (K.add K.one (K.neg w)) x)) :
    O.le (ALFp K σ th tl (K.add K.one (K.neg w)) x Ln G) (K.mul (K.mul (K.mul (cN K 1000000) (pwR K σ (7 + 1))) (K.mul (F K σ th tl (K.add K.one (K.neg w))) (PH K σ th (K.add K.one (K.neg w)) x))) (K.add (K.mul (K.add K.one (K.neg w)) (R2a7FoldA.alR K (K.mul w (K.add K.one (K.neg x))) (R2a7Tot.R1 K w x m) (K.mul (pwR K w m) (pwR K (K.add K.one (K.neg x)) (m * m))) (R2a7Qb.Qs K (cN K m) (R2a7EndB.X0 K (K.mul w (pwR K (K.add K.one (K.neg x)) (2 * m))) (K.add K.one (K.neg x))) (K.mul w (pwR K (K.add K.one (K.neg x)) (2 * m)))))) (K.mul (K.mul (cN K 2) x) (R2a7FoldA.beR K (K.mul w (K.add K.one (K.neg x))) (R2a7Tot.R2 K w x m) (K.mul (pwR K w m) (pwR K (K.add K.one (K.neg x)) (m * m))) (R2a7Qb.Q0 K (cN K m) (R2a7EndB.X0 K (K.mul w (pwR K (K.add K.one (K.neg x)) (2 * m))) (K.add K.one (K.neg x))) (K.mul w (pwR K (K.add K.one (K.neg x)) (2 * m)))))))) := by
  have hu0 := hu.1
  have fc := facts K O h1 h10 w x σ th m M N hw0 hw1 hu hu6 hx0 hx1 hσ0 hσt hM6 hN6 hmu0 hmu h5 h9 hu9
  have hwq := wq_f K O h1 σ th w x hσ0 hσt hu0 hx0
  have hR1 := R2a7FoldR.rfold1 K O h1 σ th w x m Ln G hσ0 hσt hu0 hx0 hMa
  have qs := R2a7FoldQ.qs_f K O h1 σ th tl _ x _ m hu0 hx0 hσ0 htl0 htlσ hσt hmu fc.2.2.2.1 fc.2.2.2.2
  have hT : O.le K.zero (T K σ tl (K.add K.one (K.neg w))) :=
    O.mul_nonneg _ _ (O.mul_nonneg _ _ htl0 hu0) (O.mul_nonneg _ _ (O.mul_nonneg _ _ hσ0 hu0) (O.mul_nonneg _ _ hσ0 hu0))
  have hR2 := R2a7FoldR.rfold2 K O h1 σ th w x m Ln (fun k => G (k + 11)) hσ0 hσt hu0 hx0 hMb
  have q0 := R2a7FoldQ.q0_f K O h1 σ th tl _ x _ m hu0 hx0 hσ0 htl0 htlσ hσt hmu0 hmu fc.2.2.2.1 fc.2.2.2.2
  have ht0 : O.le K.zero th := O.le_trans _ _ _ hσ0 hσt
  have hF : O.le K.zero (F K σ th tl (K.add K.one (K.neg w))) :=
    O.mul_nonneg _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ htl0 hu0) (O.mul_nonneg _ _ htl0 hu0))
      (O.mul_nonneg _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ hσ0 hu0) (O.mul_nonneg _ _ hσ0 hu0)) (O.mul_nonneg _ _ ht0 hu0))
  have hG : O.le K.zero (Gq K th tl (K.add K.one (K.neg w))) := O.mul_nonneg _ _ (O.mul_nonneg _ _ htl0 hu0) (O.mul_nonneg _ _ ht0 hu0)
  have hFG : K.mul (Gq K th tl (K.add K.one (K.neg w))) (T K σ tl (K.add K.one (K.neg w))) = F K σ th tl (K.add K.one (K.neg w)) := by
    unfold Gq T F
    generalize K.add K.one (K.neg w) = u
    lib_ring
  exact R2a7FoldA.p_f K O h1 σ _ x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ 7 hσ0 hu0 hx0 hF fc.2.1 hG hFG hcoef hwq hR1 hR2
    (O.mul_nonneg _ _ fc.1 fc.2.1) fc.2.2.1 qs q0 hQ

set_option maxHeartbeats 0 in
theorem p0_bin (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (w x σ th tl : R) (m M N Ln : Nat) (G : Nat → Nat)
    (hw0 : O.le K.zero w) (hw1 : O.le w K.one) (hu : YMChain.Pos K O (K.add K.one (K.neg w)))
    (hu6 : O.le (K.mul (cN K 6) (K.add K.one (K.neg w))) (cN K 1)) (hx0 : O.le K.zero x) (hx1 : O.le x K.one)
    (hσ0 : O.le K.zero σ) (htl0 : O.le K.zero tl) (htlσ : O.le tl σ) (hσt : O.le σ th) (hM6 : m = M + 6) (hN6 : m * m = N + 6)
    (hmu0 : O.le (cN K 3) (K.mul (cN K m) (K.add K.one (K.neg w))))
    (hmu : O.le (K.mul (cN K m) (K.add K.one (K.neg w))) (K.add (cN K 3) (K.mul (cN K 2) (K.add K.one (K.neg w)))))
    (h5 : O.le (K.mul (cN K 5) (K.mul th (K.add K.one (K.neg w)))) (K.mul (cN K 3) σ))
    (h9 : O.le (K.mul (cN K 2) (K.mul (K.mul th th) (K.mul (K.add K.one (K.neg w)) (K.add K.one (K.neg w))))) (K.mul (cN K 9) (K.mul σ σ)))
    (hu9 : O.le (K.mul (cN K 5) (K.mul (K.add K.one (K.neg w)) (K.add K.one (K.neg w)))) (cN K 9))
    (hMa : ∀ k, k < 10 → O.le (K.mul (cN K 1000000) (sumN K (fun i => K.mul (pwR K (cN K i) k) (pwR K (K.add K.one (K.neg x)) (i * i))) m)) (K.mul (pwR K (cN K Ln) (k + 1)) (cN K (G k))))
    (hMb : ∀ k, k < 11 → O.le (K.mul (cN K 1000000) (sumN K (fun i => K.mul (pwR K (cN K i) k) (pwR K (K.add K.one (K.neg x)) (i * i))) m)) (K.mul (pwR K (cN K Ln) (k + 1)) (cN K (G (k + 11)))))
    (hcoef : O.le (K.mul (cN K 64256) x) (K.mul (cN K 64000) (K.add K.one (K.neg w))))
    (hQ : O.le (QPH K σ th tl (K.add K.one (K.neg w)) x) K.zero) :
    O.le (ALFp0 K σ th tl (K.add K.one (K.neg w)) x Ln G) (K.mul (K.mul (K.mul (cN K 1000000) (pwR K σ (7 + 1))) (F K σ th tl (K.add K.one (K.neg w)))) (K.add (K.mul (K.add K.one (K.neg w)) (R2a7FoldA.alR K (K.mul w (K.add K.one (K.neg x))) (R2a7Tot.R1 K w x m) (K.mul (pwR K w m) (pwR K (K.add K.one (K.neg x)) (m * m))) (R2a7Qb.Qs K (cN K m) (R2a7EndB.X0 K (K.mul w (pwR K (K.add K.one (K.neg x)) (2 * m))) (K.add K.one (K.neg x))) (K.mul w (pwR K (K.add K.one (K.neg x)) (2 * m)))))) (K.mul (K.mul (cN K 2) x) (R2a7FoldA.beR K (K.mul w (K.add K.one (K.neg x))) (R2a7Tot.R2 K w x m) (K.mul (pwR K w m) (pwR K (K.add K.one (K.neg x)) (m * m))) (R2a7Qb.Q0 K (cN K m) (R2a7EndB.X0 K (K.mul w (pwR K (K.add K.one (K.neg x)) (2 * m))) (K.add K.one (K.neg x))) (K.mul w (pwR K (K.add K.one (K.neg x)) (2 * m)))))))) := by
  have hu0 := hu.1
  have fc := facts K O h1 h10 w x σ th m M N hw0 hw1 hu hu6 hx0 hx1 hσ0 hσt hM6 hN6 hmu0 hmu h5 h9 hu9
  have hwq := wq_f K O h1 σ th w x hσ0 hσt hu0 hx0
  have hR1 := R2a7FoldR.rfold1 K O h1 σ th w x m Ln G hσ0 hσt hu0 hx0 hMa
  have qs := R2a7FoldQ.qs_f K O h1 σ th tl _ x _ m hu0 hx0 hσ0 htl0 htlσ hσt hmu fc.2.2.2.1 fc.2.2.2.2
  have hT : O.le K.zero (T K σ tl (K.add K.one (K.neg w))) :=
    O.mul_nonneg _ _ (O.mul_nonneg _ _ htl0 hu0) (O.mul_nonneg _ _ (O.mul_nonneg _ _ hσ0 hu0) (O.mul_nonneg _ _ hσ0 hu0))
  have hR2 := R2a7FoldR.rfold2 K O h1 σ th w x m Ln (fun k => G (k + 11)) hσ0 hσt hu0 hx0 hMb
  have q0 := R2a7FoldQ.q0_f K O h1 σ th tl _ x _ m hu0 hx0 hσ0 htl0 htlσ hσt hmu0 hmu fc.2.2.2.1 fc.2.2.2.2
  have ht0 : O.le K.zero th := O.le_trans _ _ _ hσ0 hσt
  have hF : O.le K.zero (F K σ th tl (K.add K.one (K.neg w))) :=
    O.mul_nonneg _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ htl0 hu0) (O.mul_nonneg _ _ htl0 hu0))
      (O.mul_nonneg _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ hσ0 hu0) (O.mul_nonneg _ _ hσ0 hu0)) (O.mul_nonneg _ _ ht0 hu0))
  have hG : O.le K.zero (Gq K th tl (K.add K.one (K.neg w))) := O.mul_nonneg _ _ (O.mul_nonneg _ _ htl0 hu0) (O.mul_nonneg _ _ ht0 hu0)
  have hFG : K.mul (Gq K th tl (K.add K.one (K.neg w))) (T K σ tl (K.add K.one (K.neg w))) = F K σ th tl (K.add K.one (K.neg w)) := by
    unfold Gq T F
    generalize K.add K.one (K.neg w) = u
    lib_ring
  exact R2a7FoldA.p0_f K O h1 σ _ x _ _ _ _ _ _ _ _ _ _ _ _ _ _ 7 hσ0 hu0 hx0 hF hG hFG hcoef hwq hR1 hR2
    fc.1 qs q0 hQ

end R2a7FoldB

#print axioms R2a7FoldB.wq_f
#print axioms R2a7FoldB.ew
#print axioms R2a7FoldB.facts
#print axioms R2a7FoldB.al_bin
#print axioms R2a7FoldB.al0_bin
#print axioms R2a7FoldB.p_bin
#print axioms R2a7FoldB.p0_bin
