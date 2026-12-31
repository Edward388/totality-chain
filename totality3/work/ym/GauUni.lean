/-
  ym/GauUni — T45, CL1-b3 (Band0, region of BandP, step 47m-15dj): **one grid for all cells**.
  In ym/CellFit, ym/CellThree and ym/BoxAny the step h of the grid and the length X are chosen after the pivots.  They depend only on the range [q₀, q₁] of the pivots and
  on the numbers of the variables, and here they are chosen first, so that the same grid serves the Gaussian weights of all bases and of their turned forms.
    cell2    ym/CellFit.cell with h and X before the pivots
    cell3    ym/CellThree.cell with h and X before the pivots
    ran_t    the pivots of a turned base are between μ and Kc + μ
    gau      **ym/BoxAny.gau with h and X before the base, for every form with the same product of pivots and pivots in this range**
  The action of the lattice is not treated here; BandP, Band0 and T45 stay open.  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.GridFit
import ym.BoxAny
import ym.CellUp

namespace GauUni

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec (to_sub of_cert nn_add)
open YMChain (Pos)
open SU2Char (cN)
open PivAdd (PD pd ok)
open CellDbl (pvs pvs_pos pvs_pr)
open PivGau (Vn JJ pr pc pr_nn)
open PivGrid (J1 Wi)

section
open RiemGrid (c0)
open PivOne (Sq gq gq_nn)
open PivGrid (s2 wi_nn)
open PivFit (o1)
open CellFit

variable (R : Q) (Rp : Pos ratR ratO R) (i : Q) (i0 : ratO.le ratR.zero i) (hi : ratR.mul i (ratR.mul R R) = ratR.one) (M : Nat)

include Rp i0 hi in
/-- **the two boxes, one grid** -/
theorem cell2 (b b2 : Nat) (e : b2 + 2 = b + b) (q0 q1 : Q) (p0 : Pos ratR ratO q0) (p1 : ratO.le q0 q1) (h1 : Q) (ph : Pos ratR ratO h1) (X : Q) (x0 : ratO.le ratR.zero X) (hX : ratO.le (ratR.mul R R) (ratR.mul q0 (ratR.mul X X))) :
    ∃ h, Pos ratR ratO h ∧ ratO.le h h1 ∧ ∀ (D : PD b) (D2 : PD b2), ok b D → ok b2 D2 → (∀ k, k < b → ratO.le q0 (pvs b D k) ∧ ratO.le (pvs b D k) q1) → (∀ k, k < b2 → ratO.le q0 (pvs b2 D2 k) ∧ ratO.le (pvs b2 D2 k) q1) →
      ∀ (m L : Q), ratO.le ratR.zero L → ratO.le (ratR.mul (ratR.mul m m) (pd b2 D2)) (ratR.mul (ratR.mul L L) (ratR.mul (pd b D) (pd b D))) →
      ∀ (c : Q) (N : Nat), ratO.le c (ratR.neg X) → ratO.le X (ratR.add c (ratR.mul (cN ratR N) h)) → ∀ (c' : Q) (N' : Nat),
      ∀ (a a2 : (n : Nat) → Vn Nat n → Q),
        (∀ k, k < b2 → ∀ r : Vn Nat k, Wi i M h c (pvs b2 D2) a2 k r = ratR.zero ∨ (ratO.le (ratR.add (a2 k r) c) (ratR.neg X) ∧ ratO.le X (ratR.add (ratR.add (a2 k r) c) (ratR.mul (cN ratR N) h)))) →
        ratO.le (ratR.mul m (ratR.mul (JJ (J1 N') b (Wi i M h c' (pvs b D) a b)) (JJ (J1 N') b (Wi i M h c' (pvs b D) a b))))
          (ratR.mul (ratR.mul (ratR.mul (ratR.add ratR.one ratR.one) (ratR.mul (ratR.mul (cN ratR N) (cN ratR N)) q1)) L) (JJ (J1 N) b2 (Wi i M h c (pvs b2 D2) a2 b2))) := by
  have cp : Pos ratR ratO (ratR.add ratR.one (ScalRat.cc (b2 + 2))) := HomPos.pos_ge _ (of_cert ratR ratO _ _ _ (ScalRat.cc_nn (b2 + 2)) (by
    generalize ScalRat.cc (b2 + 2) = u
    lib_ring))
  obtain ⟨ε, εp, ε1, ε2⟩ := SphPos.qmin ratR.one (invQ (ratR.add ratR.one (ScalRat.cc (b2 + 2)))) (HomPos.pos_ge _ (ratO.le_refl _)) (SphPos.inv_pos _ cp)
  have ε3 : ratO.le (ratR.mul (ScalRat.cc (b2 + 2)) ε) ratR.one := by
    have q : ratR.mul (ratR.add ratR.one (ScalRat.cc (b2 + 2))) (invQ (ratR.add ratR.one (ScalRat.cc (b2 + 2)))) = ratR.one := mul_invQ _ cp.2
    have t := ExpProdTail.mul_le_l ratR ratO _ cp.1 ε2
    rw [q] at t
    refine ratO.le_trans _ _ _ (of_cert ratR ratO _ _ _ εp.1 ?_) t
    generalize ScalRat.cc (b2 + 2) = u
    lib_ring
  obtain ⟨h, l, a1, a2', a4, a5, a6⟩ := GridFit.fit3 R Rp i i0 hi M q0 q1 ε h1 p0 (ratO.le_trans _ _ _ p0.1 p1) εp ph X x0 hX
  refine ⟨h, a1, a2', ?_⟩
  intro D D2 hD hD2 B1 B2 m L L0 h4 c N c1 c2 c' N' a a2 C
  obtain ⟨u, u0, u1⟩ := ch (fun k g => (∀ x n, ratO.le (Sq i M h (pvs b D k) x n) g) ∧ ratO.le (ratR.mul (ratR.mul g g) (pvs b D k)) (ratR.mul (ratR.add ratR.one ε) l)) b (fun k hk => a5 _ (B1 k hk).1 (B1 k hk).2)
  obtain ⟨v, v0, v1⟩ := ch (fun k g => (∀ x n, ratO.le x (ratR.neg X) → ratO.le X (ratR.add x (ratR.mul (cN ratR n) h)) → ratO.le g (Sq i M h (pvs b2 D2 k) x n)) ∧ ratO.le l (ratR.mul (ratR.mul g g) (pvs b2 D2 k))) b2
    (fun k hk => a6 _ (B2 k hk).1 (B2 k hk).2)
  have U := PivGrid.up i M h c' N' (pvs b D) a u u0 b (fun k hk => (u1 k hk).1)
  have V := PivGrid.dn i M h c N (pvs b2 D2) a2 v v0 X b2 (fun k hk => (v1 k hk).1) C
  have P0 : ratO.le ratR.zero (JJ (J1 N') b (Wi i M h c' (pvs b D) a b)) := by
    have z := PivGau.jj_mo (J1 N') (PivGrid.mo N') b (fun r => ratR.mul ratR.zero (Wi i M h c' (pvs b D) a b r)) (Wi i M h c' (pvs b D) a b) (fun r => by
      show ratO.le (ratR.mul ratR.zero (Wi i M h c' (pvs b D) a b r)) (Wi i M h c' (pvs b D) a b r)
      refine ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ ?_) (wi_nn i M h c' (pvs b D) a b r)
      generalize Wi i M h c' (pvs b D) a b r = w
      lib_ring)
    rw [PivGau.jj_sc (J1 N') (PivGrid.mo N') (PivGrid.sc N')] at z
    refine ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ ?_) z
    generalize JJ (J1 N') b (Wi i M h c' (pvs b D) a b) = w
    lib_ring
  have R0 := ratO.le_trans _ _ _ (pr_nn v v0 b2) V
  have pD := fun k => (pvs_pos b D hD k).1
  have pD2 := fun k => (pvs_pos b2 D2 hD2 k).1
  have e1 : ratO.le ratR.zero (ratR.mul (ratR.add ratR.one ε) l) := ratO.mul_nonneg _ _ (nn_add ratR ratO _ _ o1 εp.1) a4.1
  have s1 := PivGrid.sup u (pvs b D) pD _ e1 b (fun k hk => (u1 k hk).2)
  have s2' := PivGrid.sdn v (pvs b2 D2) pD2 l a4.1 b2 (fun k hk => (v1 k hk).2)
  unfold s2 at s1 s2'
  rw [pvs_pr] at s1 s2'
  have dp := GaugeLow.pd_pos b D hD
  have dp2 := GaugeLow.pd_pos b2 D2 hD2
  have t1 := ratO.le_trans _ _ _ (ExpProdTail.mul_le_l ratR ratO _ dp.1 (GaugeTwo.sq_le _ _ P0 (pr_nn u u0 b) U)) (R2aAbs.leq ratR ratO _ _ (ratR.mul_comm _ _))
  have t2 := ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ (ratR.mul_comm _ _)) (ExpProdTail.mul_le_l ratR ratO _ dp2.1 (GaugeTwo.sq_le _ _ (pr_nn v v0 b2) R0 V))
  rw [ratR.mul_comm (pd b D)] at t1
  rw [ratR.mul_comm (pd b2 D2)] at t2
  have F := CellDbl.nums _ _ _ _ _ _ (ratR.add l l) m L dp R0 (nn_add ratR ratO _ _ a4.1 a4.1) L0 (ratO.le_trans _ _ _ t1 s1) (ratO.le_trans _ _ _ s2' t2) (pw3 l ε a4.1 εp.1 ε1 b b2 e ε3) h4
  have lN : ratO.le l (ratR.mul (ratR.mul (cN ratR N) (cN ratR N)) q1) := by
    obtain ⟨w, w0, w1, w2⟩ := a6 q0 (ratO.le_refl _) p1
    have w3 := ratO.le_trans _ _ _ (w1 c N c1 c2) (sq_N i i0 M h q0 c p0.1 N)
    have w4 := GaugeTwo.sq_le _ _ w0 (c0 N) w3
    refine ratO.le_trans _ _ _ w2 (PlaqMove.mul_sq ratR ratO _ _ _ _ (TwistGap.sq0 ratR ratO w) (ratO.le_trans _ _ _ p0.1 p1) w4 p1)
  refine ratO.le_trans _ _ _ F ?_
  generalize JJ (J1 N) b2 (Wi i M h c (pvs b2 D2) a2 b2) = r at R0 ⊢
  generalize ratR.mul (ratR.mul (cN ratR N) (cN ratR N)) q1 = y at lN ⊢
  refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ (to_sub ratR ratO _ _ lN) L0) R0) (ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ (to_sub ratR ratO _ _ lN) L0) R0)) ?_
  lib_ring
end

section
open CellThree

variable (R : Q) (Rp : Pos ratR ratO R) (i : Q) (i0 : ratO.le ratR.zero i) (hi : ratR.mul i (ratR.mul R R) = ratR.one) (M : Nat)

include Rp i0 hi in
/-- **the two boxes, three variables less, one grid** -/
theorem cell3 (b b2 : Nat) (e : b2 + 3 = b + b) (q0 q1 : Q) (p0 : Pos ratR ratO q0) (p1 : ratO.le q0 q1) (r1 : ratO.le ratR.one q1) (h1 : Q) (ph : Pos ratR ratO h1) (X : Q) (x0 : ratO.le ratR.zero X) (hX : ratO.le (ratR.mul R R) (ratR.mul q0 (ratR.mul X X))) :
    ∃ h, Pos ratR ratO h ∧ ratO.le h h1 ∧ ∀ (D : PD b) (D2 : PD b2), ok b D → ok b2 D2 → (∀ k, k < b → ratO.le q0 (pvs b D k) ∧ ratO.le (pvs b D k) q1) → (∀ k, k < b2 → ratO.le q0 (pvs b2 D2 k) ∧ ratO.le (pvs b2 D2 k) q1) →
      ∀ (m L : Q), ratO.le ratR.zero L → ratO.le (ratR.mul (ratR.mul m m) (pd b2 D2)) (ratR.mul (ratR.mul L L) (ratR.mul (pd b D) (pd b D))) →
      ∀ (c : Q) (N : Nat), ratO.le c (ratR.neg X) → ratO.le X (ratR.add c (ratR.mul (cN ratR N) h)) → ∀ (c' : Q) (N' : Nat),
      ∀ (a a2 : (n : Nat) → Vn Nat n → Q),
        (∀ k, k < b2 → ∀ r : Vn Nat k, Wi i M h c (pvs b2 D2) a2 k r = ratR.zero ∨ (ratO.le (ratR.add (a2 k r) c) (ratR.neg X) ∧ ratO.le X (ratR.add (ratR.add (a2 k r) c) (ratR.mul (cN ratR N) h)))) →
        ratO.le (ratR.mul m (ratR.mul (JJ (J1 N') b (Wi i M h c' (pvs b D) a b)) (JJ (J1 N') b (Wi i M h c' (pvs b D) a b))))
          (ratR.mul (ratR.mul (ratR.mul (ratR.add ratR.one ratR.one) (ratR.mul (ratR.mul (cN ratR N) (cN ratR N)) q1)) (ratR.mul L q1)) (ratR.mul (cN ratR N) (JJ (J1 N) b2 (Wi i M h c (pvs b2 D2) a2 b2)))) := by
  have q10 : ratO.le ratR.zero q1 := ratO.le_trans _ _ _ PivFit.o1 r1
  have pq : Pos ratR ratO q1 := HomPos.pos_ge _ r1
  obtain ⟨h, a1, a2', K⟩ := cell2 R Rp i i0 hi M b (b2 + 1) e q0 q1 p0 p1 h1 ph X x0 hX
  refine ⟨h, a1, a2', fun D D2 hD hD2 B1 B2 m L L0 h4 c N c1 c2 c' N' a a2 C => ?_⟩
  have p2 := (GaugeLow.pd_pos b2 D2 hD2).1
  have h4' : ratO.le (ratR.mul (ratR.mul m m) (pd (b2 + 1) (dp b2 D2 q1))) (ratR.mul (ratR.mul (ratR.mul L q1) (ratR.mul L q1)) (ratR.mul (pd b D) (pd b D))) := by
    show ratO.le (ratR.mul (ratR.mul m m) (ratR.mul q1 (pd b2 D2))) _
    generalize pd b2 D2 = u at h4 p2 ⊢
    generalize pd b D = w at h4 ⊢
    refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (ratO.mul_nonneg _ _ q10 (to_sub ratR ratO _ _ h4)) (ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ q10 (to_sub ratR ratO _ _ r1)) (TwistGap.sq0 ratR ratO (ratR.mul L w)))) ?_
    lib_ring
  have t := K D (dp b2 D2 q1) hD ⟨pq, hD2⟩ B1 (fun k hk => by
    cases Nat.lt_or_ge k b2 with
    | inl l =>
      rw [dp_f b2 D2 q1 k l]
      exact B2 k l
    | inr l =>
      have ek : k = b2 := Nat.le_antisymm (Nat.le_of_lt_succ hk) l
      rw [ek, dp_t]
      exact ⟨p1, ratO.le_refl _⟩) m (ratR.mul L q1) (ratO.mul_nonneg _ _ L0 q10) h4' c N c1 c2 c' N' a (ap b2 a2) (fun k hk r => by
    cases Nat.lt_or_ge k b2 with
    | inl l =>
      rw [wi_dp i M h c b2 D2 q1 a2 k (Nat.le_of_lt l) r, ap_f b2 a2 k l r]
      exact C k l r
    | inr l =>
      have ek : k = b2 := Nat.le_antisymm (Nat.le_of_lt_succ hk) l
      subst ek
      rw [ap_t, ratR.zero_add]
      exact Or.inr ⟨c1, c2⟩)
  refine ratO.le_trans _ _ _ t (ExpProdTail.mul_le_l ratR ratO _ ?_ (pad i i0 M h c b2 N D2 q1 q10 a2))
  exact ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ (nn_add ratR ratO _ _ PivFit.o1 PivFit.o1) (ratO.mul_nonneg _ _ (TwistGap.sq0 ratR ratO _) q10)) (ratO.mul_nonneg _ _ L0 q10)
end

open TreeAll AxOne GridBox PivRan
open PivFun (Is su fe)
open BoxRot (Ro)
open TorCurl (pm)

section
variable {i j : Nat} {T : Trs i j} (S : Sg T) (a b c k : Q)
  (hk : ratR.mul k (TwistGap.qn ratR (⟨ratR.zero, ⟨ratR.mul a c, ratR.mul b c, c⟩⟩ : TwistGap.H4 Q)) = ratR.one)

include hk in
/-- **the range of the pivots of a turned base** -/
theorem ran_t (w0 w1 w2 w3 : Q × Q) (h0 : PowTree.C1 w0) (h1 : PowTree.C1 w1) (h2 : PowTree.C1 w2) (h3 : PowTree.C1 w3) (μ : Q) (μ0 : ratO.le ratR.zero μ) (E : PD (T.b + S.b))
    (hE : Is (T.b + S.b) E (fun f => FF S w0 w1 w2 w3 μ (Ro S a b (ratR.mul k (ratR.mul c c)) f))) :
    ∀ l, l < T.b + S.b → ratO.le μ (pvs (T.b + S.b) E l) ∧ ratO.le (pvs (T.b + S.b) E l) (ratR.add Kc μ) := fun l hl => by
  refine ⟨lo μ μ0 _ E (fun x => ?_) l hl, hi _ _ E hE.1 (fun x => ?_) l hl⟩
  · rw [← PivFun.sur _ x, hE.2, PivFun.nr_tv]
    dsimp only
    rw [GridBox.mass, BoxSee.ro_l S a b c k hk]
    refine of_cert ratR ratO _ _ _ (f0_nn S w0 w1 w2 w3 (Ro S a b (ratR.mul k (ratR.mul c c)) (PivFun.fe _ x))) ?_
    generalize F0 S w0 w1 w2 w3 (Ro S a b (ratR.mul k (ratR.mul c c)) (PivFun.fe _ x)) = y1
    generalize su (T.b + S.b) (fun i => ratR.mul (PivFun.fe _ x i) (PivFun.fe _ x i)) = y2
    lib_ring
  · have t := f0_t S w0 w1 w2 w3 h0 h1 h2 h3 (Ro S a b (ratR.mul k (ratR.mul c c)) (PivFun.fe _ x))
    rw [BoxSee.ro_l S a b c k hk] at t
    rw [← PivFun.sur _ x, hE.2, PivFun.nr_tv]
    dsimp only
    rw [GridBox.mass, BoxSee.ro_l S a b c k hk]
    refine of_cert ratR ratO _ _ _ (to_sub ratR ratO _ _ t) ?_
    generalize F0 S w0 w1 w2 w3 (Ro S a b (ratR.mul k (ratR.mul c c)) (PivFun.fe _ x)) = y1
    generalize su (T.b + S.b) (fun i => ratR.mul (PivFun.fe _ x i) (PivFun.fe _ x i)) = y2
    generalize Kc = k'
    lib_ring
end

open BoxAt (u1)
open NumSys (nj)
open TreeMass (Cm)
open BoxTwo (Ka)
open BoxAny (Kd)

/-- **the two boxes, one grid for all bases** -/
theorem gau (i j p g n : Nat) (hH : nj j 1 = (p + 1) * g) (hT : 4 * g + 4 * g ≤ n) (hn : nj i 1 = n + n)
    (μ μ' c : Q) (hμ : Pos ratR ratO μ) (hμ' : Pos ratR ratO μ') (hle : ratO.le μ' μ) (c0 : ratO.le ratR.zero c)
    (hc : ratO.le (GaussLoss.fo ratR) (ratR.mul c (ratR.mul (ratR.mul (cN ratR (n + n)) (cN ratR (n + n))) μ)))
    (T : Trs i (j + 1)) (T2 : Trs (i + 1) (j + 1)) (S : Sg T) (S2 : Sg T2) (hm : ratO.le (ratR.mul μ' (Cm 4 (T2.v + T2.v))) μ)
    (k0 : ratO.le ratR.zero (Ka p μ)) (C0 : ratO.le ratR.zero (Kd p T2.v μ c))
    (R : Q) (Rp : Pos ratR ratO R) (io : Q) (i0 : ratO.le ratR.zero io) (hio : ratR.mul io (ratR.mul R R) = ratR.one) (M : Nat) (hh : Q) (ph : Pos ratR ratO hh) (X : Q) (x0 : ratO.le ratR.zero X) (hX : ratO.le (ratR.mul R R) (ratR.mul μ' (ratR.mul X X))) :
    ∃ h, Pos ratR ratO h ∧ ratO.le h hh ∧ ∀ (w0 w1 w2 w3 : Q × Q), PowTree.C1 w0 → PowTree.C1 w1 → PowTree.C1 w2 → PowTree.C1 w3 →
      ∃ (E' : PD (T.b + S.b)) (E2 : PD (T2.b + S2.b)), Is (T.b + S.b) E' (FF S w0 w1 w2 w3 μ) ∧ Is (T2.b + S2.b) E2 (FF S2 u1 w1 w2 w3 μ') ∧
      ∀ E : PD (T.b + S.b), ok (T.b + S.b) E → pd (T.b + S.b) E = pd (T.b + S.b) E' → (∀ k, k < T.b + S.b → ratO.le μ (pvs (T.b + S.b) E k) ∧ ratO.le (pvs (T.b + S.b) E k) (ratR.add Kc μ)) →
      ∀ (e : Q) (N : Nat), ratO.le e (ratR.neg X) → ratO.le X (ratR.add e (ratR.mul (cN ratR N) h)) → ∀ (ea : Q) (Na : Nat),
        ∀ (a a2 : (n : Nat) → Vn Nat n → Q),
          (∀ k, k < T2.b + S2.b → ∀ r : Vn Nat k, Wi io M h e (pvs (T2.b + S2.b) E2) a2 k r = ratR.zero ∨ (ratO.le (ratR.add (a2 k r) e) (ratR.neg X) ∧ ratO.le X (ratR.add (ratR.add (a2 k r) e) (ratR.mul (cN ratR N) h)))) →
          ratO.le (ratR.mul (ratR.mul (Ka p μ) (Ka p μ)) (ratR.mul (JJ (J1 Na) (T.b + S.b) (Wi io M h ea (pvs (T.b + S.b) E) a (T.b + S.b))) (JJ (J1 Na) (T.b + S.b) (Wi io M h ea (pvs (T.b + S.b) E) a (T.b + S.b)))))
            (ratR.mul (ratR.mul (ratR.mul (ratR.add ratR.one ratR.one) (ratR.mul (ratR.mul (cN ratR N) (cN ratR N)) (ratR.add Kc μ))) (ratR.mul (ratR.mul (Kd p T2.v μ c) (ratR.add (Kd p T2.v μ c) (Ka p μ))) (ratR.add Kc μ)))
              (ratR.mul (cN ratR N) (JJ (J1 N) (T2.b + S2.b) (Wi io M h e (pvs (T2.b + S2.b) E2) a2 (T2.b + S2.b))))) := by
  have q1 : ratO.le (ratR.add Kc μ') (ratR.add Kc μ) := of_cert ratR ratO _ _ _ (to_sub ratR ratO _ _ hle) (by
    generalize Kc = k
    lib_ring)
  have o1' : ratO.le ratR.one (ratR.add Kc μ) := of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ BoxGau.kc_1) hμ.1) (by
    generalize Kc = k
    lib_ring)
  have q01 : ratO.le μ' (ratR.add Kc μ) := of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ hle) PivRan.kc_nn) (by
    generalize Kc = k
    lib_ring)
  obtain ⟨h, a1, a2', K⟩ := cell3 R Rp io i0 hio M (T.b + S.b) (T2.b + S2.b) (BoxTwo.count S S2) μ' (ratR.add Kc μ) hμ' q01 o1' hh ph X x0 hX
  refine ⟨h, a1, a2', fun w0 w1 w2 w3 h0 h1 h2 h3 => ?_⟩
  obtain ⟨E', E2, x1, y1, z⟩ := BoxAny.twice i j p g n hH hT hn w0 w1 w2 w3 h0 h1 h2 h3 μ μ' c hμ hμ' c0 hc T T2 S S2 hm k0 C0
  have r2 := ran S2 u1 w1 w2 w3 ScalDbl.c_1 h1 h2 h3 μ' hμ'.1 E2 y1
  refine ⟨E', E2, x1, y1, fun E oE pE r1 e N e1 e2 => ?_⟩
  rw [← pE] at z
  exact K E E2 oE y1.1 (fun k hk => ⟨ratO.le_trans _ _ _ hle (r1 k hk).1, (r1 k hk).2⟩) (fun k hk => ⟨(r2 k hk).1, ratO.le_trans _ _ _ (r2 k hk).2 q1⟩)
    (ratR.mul (Ka p μ) (Ka p μ)) (ratR.mul (Kd p T2.v μ c) (ratR.add (Kd p T2.v μ c) (Ka p μ))) (ratO.mul_nonneg _ _ C0 (nn_add ratR ratO _ _ C0 k0)) z e N e1 e2

end GauUni
#print axioms GauUni.cell2
#print axioms GauUni.cell3
#print axioms GauUni.ran_t
#print axioms GauUni.gau
