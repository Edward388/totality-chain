/-
  ym/LinkNa — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47m-9b2, part 26): ym/LinkNr with an absolute error.
    alg      the two inequalities of ym/BumpErr, divided by the main terms
    na       **for a good degree M there is s > 0 such that for all grids with p h ≤ s there is one constant weight b with b (8a)³ ≤ 8, and
             for every f between 0 and F with f ≤ ε outside the small set and Os t τ ε₂
                 ym/NaProd.Na with the factor τ² κ₀ and the error 8 κ₀ (ε + ε₂) + ζ₁,**
             κ₀ ≥ 1, C1 ≤ κ₀ (1 − δ), (8a)³ ζ F ≤ ζ₁ (1 − δ) Rf
  The weight and the error do not depend on f, so ym/NaProd.na_n applies to a function of many links.
  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.LinkNr
import ym.NaProd

namespace LinkNa

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec (to_sub of_cert nn_add)
open SU2Char (cN)
open GridCmp GridBump BumpIn GridCount BumpPick GridBe GridCnt GridPt GridCon GridIv LinkNr
open TwistGap (H4 qn)
open YMChain (Pos)
open CubeMono (I I_c I_mo I_nn)
open SliceGp (Un unG)
open PolyInv (Ri Li)
open LinkInv (Pd)
open GqPoly (dk)
open SmallVol (fM)

theorem alg (c J If b τ n0 n1 u κ ε ε2 z ζ1 : Q) (hb : ratR.mul b (ratR.mul τ n1) = c) (tn : Pos ratR ratO (ratR.mul τ n1)) (n0p : Pos ratR ratO n0)
    (h1 : ratO.le (ratR.mul c J) (ratR.add (ratR.mul (ratR.mul τ n1) If) (ratR.mul (ratR.add (ratR.add (ratR.mul τ (ratR.mul (ratR.mul u n1) ε)) z) (ratR.mul ε2 (ratR.mul u n1))) ratR.one)))
    (h0 : ratO.le (ratR.mul n0 If) (ratR.add (ratR.mul (ratR.mul τ c) J) (ratR.mul (ratR.add (ratR.add (ratR.mul (ratR.mul u n1) ε) z) (ratR.mul ε2 (ratR.mul u n1))) ratR.one)))
    (hz : ratO.le z (ratR.mul ζ1 n0)) (n01 : ratO.le n0 n1) (n1k : ratO.le n1 (ratR.mul κ n0)) (t1 : ratO.le ratR.one τ) (k1 : ratO.le ratR.one κ)
    (u0 : ratO.le ratR.zero u) (ε0 : ratO.le ratR.zero ε) (ε20 : ratO.le ratR.zero ε2) (ζ0 : ratO.le ratR.zero ζ1) (b0 : ratO.le ratR.zero b) (J0 : ratO.le ratR.zero J) :
    ratO.le (ratR.mul b J) (ratR.add If (ratR.add (ratR.mul (ratR.mul u κ) (ratR.add ε ε2)) ζ1)) ∧
    ratO.le If (ratR.add (ratR.mul (ratR.mul (ratR.mul τ τ) κ) (ratR.mul b J)) (ratR.add (ratR.mul (ratR.mul u κ) (ratR.add ε ε2)) ζ1)) := by
  have t0 := ratO.le_trans _ _ _ LimLe.one_pos.1 t1
  have n10 := ratO.le_trans _ _ _ n0p.1 n01
  have T := to_sub ratR ratO _ _ t1
  have K := to_sub ratR ratO _ _ k1
  have un := ratO.mul_nonneg _ _ u0 n10
  constructor
  · refine B3Box.cancelN ratR ratO (ratR.mul τ n1) _ _ tn ?_
    rw [← hb] at h1
    have c1 := ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ t0 un) ε0) K
    have c2 := ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ un ε20) (nn_add ratR ratO _ _ (ratO.mul_nonneg _ _ t0 K) T)
    have c3 := nn_add ratR ratO _ _ (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ hz) (ratO.mul_nonneg _ _ ζ0 (to_sub ratR ratO _ _ n01))) (ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ T n10) ζ0)
    exact of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ h1) c1) (nn_add ratR ratO _ _ c2 c3)) (by lib_ring)
  · refine B3Box.cancelN ratR ratO n0 _ _ n0p ?_
    rw [← hb] at h0
    have k := to_sub ratR ratO _ _ n1k
    have c1 := ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ t0 t0) (ratO.mul_nonneg _ _ b0 J0)) k
    have c2 := ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ u0 (nn_add ratR ratO _ _ ε0 ε20)) k
    exact of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ h0) c1) (nn_add ratR ratO _ _ c2 (to_sub ratR ratO _ _ hz))) (by lib_ring)

/-- **one link with an absolute error** -/
theorem na (M : Nat) (η δ μ l C1 κ : Q) (p q : Nat) (e0 : Pos ratR ratO η) (d0 : Pos ratR ratO δ) (d1 : Pos ratR ratO (ratR.add ratR.one (ratR.neg δ))) (m0 : ratO.le ratR.zero μ)
    (m1 : ratO.le (ratR.mul μ (ratR.add ratR.one (rr η))) ratR.one) (em : ratR.mul μ (cN ratR q) = cN ratR p) (hp : 1 ≤ p) (hpq : p ≤ q)
    (hl : ratR.add l l = ratR.one) (l0 : ratO.le ratR.zero l)
    (h3 : ratO.le (ratR.add (ratR.add (ratR.mul (D8 η) (D8 η)) (ratR.mul (D8 η) (D8 η))) (ratR.mul (D8 η) (D8 η))) ratR.one) (hM : Gd η δ M)
    (hC : cu p C1 = cu q (ratR.add ratR.one (ratR.add δ (ratR.add δ δ)))) (hκ : ratO.le C1 (ratR.mul κ (ratR.add ratR.one (ratR.neg δ)))) (κ1 : ratO.le ratR.one κ) :
    ∃ s, Pos ratR ratO s ∧ ∀ (h : Q) (a N : Nat), ratO.le ratR.zero h → Ah η h a → ratO.le h η → a * 8 = (2 * q) * N → ratO.le (ratR.mul (cN ratR p) h) s →
      ∀ (E : Nat) (w1 : Un ratR → Q) (l1 : List (Un ratR)), dk 4 (M + M) ≤ E → (∀ u, ratO.le ratR.zero (w1 u)) → I ratR w1 l1 (fun _ => ratR.one) = ratR.one →
        (∀ f, Pd E f → Ri ratR (unG ratR) w1 l1 f ∧ Li ratR (unG ratR) w1 l1 f) →
      ∀ τ : Q, ratO.le ratR.one τ → ∃ b, ratO.le ratR.zero b ∧ ratO.le (I ratR (fun _ => b) (t3 (a * 8)) (fun _ => ratR.one)) e8 ∧
      ∀ (f : Un ratR → Q) (t ε ε2 ζ F ζ1 : Q), (∀ x, ratO.le ratR.zero (f x)) → (∀ x, ratO.le (f x) F) → (∀ x, Sm η x.1 ∨ ratO.le (f x) ε) →
        ratO.le ratR.zero ε → ratO.le ratR.zero ε2 → ratO.le ratR.zero ζ → ratO.le ratR.zero ζ1 → Os t τ ε2 f →
        (∀ s, ratO.le ratR.zero s → ratO.le s (ratR.mul l (ratR.add ratR.one t)) → ratO.le (PolyCut.pw ratR s (M + M)) ζ) →
        ratO.le (cu (a * 8) (ratR.mul ζ F)) (ratR.mul ζ1 (ratR.mul (ratR.add ratR.one (ratR.neg δ)) (Rf η h a (M + M)))) →
        NaProd.Na w1 l1 (fun _ => b) (t3 (a * 8)) (gu η h) (ratR.mul (ratR.mul τ τ) κ) (ratR.add (ratR.mul (ratR.mul e8 κ) (ratR.add ε ε2)) ζ1) f := by
  have d1' : ratO.le δ ratR.one := of_cert ratR ratO _ _ _ d1.1 rfl
  obtain ⟨s1, s10, H1⟩ := be M η δ μ l p q e0 d0 d1' m0 m1 em hp hpq hl l0 h3 hM
  obtain ⟨s2, s20, H2⟩ := GridFar.far M η δ μ l p q e0 d0 m0 m1 em hp hpq hl l0 h3 hM
  obtain ⟨s, s0, k1, k2⟩ := mn s1 s2 s10 s20
  refine ⟨s, s0, fun h a N h0 g hη eN hh E w1 l1 hE w0 I1 hq τ t1 => ?_⟩
  have T1 : ratO.le ratR.one (ratR.add ratR.one (ratR.add δ (ratR.add δ δ))) :=
    of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ d0.1 (nn_add ratR ratO _ _ d0.1 d0.1)) (by lib_ring)
  have C1T : ratO.le (ratR.add ratR.one (ratR.add δ (ratR.add δ δ))) C1 := cu_can p hp _ _ (by
    rw [hC]
    have c := cu_sc 1 q p (Nat.le_trans hpq (Nat.le_of_eq (Nat.one_mul q).symm)) _ (ratO.le_trans _ _ _ LimLe.one_pos.1 T1)
    have e1 : c3 1 = ratR.one := by decide
    rw [e1, ratR.one_mul] at c
    exact c)
  have a0 : 1 ≤ a := by
    cases a with
    | zero =>
      have z : ratR.mul ratR.zero h = η := g
      exact absurd (z.symm.trans (show ratR.mul ratR.zero h = ratR.zero by lib_ring)) e0.2
    | succ a => exact Nat.succ_le_succ (Nat.zero_le a)
  have Rp : Pos ratR ratO (Rf η h a (M + M)) := BallMass.pos_up _ _ (cu_pos (a * 2) (Nat.le_trans a0 (Nat.le_mul_of_pos_right a (by decide))) _ (pw_pos _ (B0 η e0 h3) (M + M))) (rf_lo η h a h0 g e0 h3 M)
  have C1p : Pos ratR ratO C1 := BallMass.pos_up _ _ LimLe.one_pos (ratO.le_trans _ _ _ T1 C1T)
  have n1p := B2Box.pos_mul ratR ratO _ _ C1p Rp
  have n0p := B2Box.pos_mul ratR ratO _ _ d1 Rp
  have dC : ratO.le (ratR.add ratR.one (ratR.neg δ)) C1 := ratO.le_trans _ _ _ (of_cert ratR ratO _ _ _ d0.1 (by lib_ring)) (ratO.le_trans _ _ _ T1 C1T)
  have n01 : ratO.le (ratR.mul (ratR.add ratR.one (ratR.neg δ)) (Rf η h a (M + M))) (ratR.mul C1 (Rf η h a (M + M))) :=
    of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ (to_sub ratR ratO _ _ dC) Rp.1) (by lib_ring)
  have n1k : ratO.le (ratR.mul C1 (Rf η h a (M + M))) (ratR.mul κ (ratR.mul (ratR.add ratR.one (ratR.neg δ)) (Rf η h a (M + M)))) :=
    of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ (to_sub ratR ratO _ _ hκ) Rp.1) (by lib_ring)
  have en : cu p (ratR.mul C1 (Rf η h a (M + M))) = cu q (ratR.mul (ratR.add ratR.one (ratR.add δ (ratR.add δ δ))) (Rf η h a (M + M))) := by
    rw [ratR.mul_comm C1, cu_c, hC, ← cu_c, ratR.mul_comm]
  have e80 : ratO.le ratR.zero e8 := by
    have o2 := nn_add ratR ratO _ _ LimLe.one_pos.1 LimLe.one_pos.1
    exact ratO.mul_nonneg _ _ o2 (ratO.mul_nonneg _ _ o2 o2)
  have m00 := ratO.mul_nonneg _ _ e80 n1p.1
  have hJ : ∀ x : H4 Q, qn ratR x = ratR.one → ratO.le (GridCmp.s3 ratR (fun b c d => PolyCut.pw ratR (ha l (gp η h b c d) x) (M + M)) (a * 8)) (ratR.mul e8 (ratR.mul C1 (Rf η h a (M + M)))) := fun x ux =>
    cu_can p hp _ _ (by
      have t := H2 h a N h0 g hη eN (ratO.le_trans _ _ _ hh k2) x ux
      rw [cu_dbl, cu_c, ← en, ← cu_c] at t
      exact t)
  have hiv := fun y => iv_e l hl (M + M) E hE w1 l1 hq (gu η h y)
  have hma : ratO.le (ratR.mul (LinkVol.Z1 ratR w1 l1 (fM l (M + M))) (I ratR (fun _ => ratR.one) (t3 (a * 8)) (fun _ => ratR.one))) (ratR.mul e8 (ratR.mul C1 (Rf η h a (M + M)))) := by
    have j := I_mo ratR ratO w1 l1 w0 (fun x => I ratR (fun _ => ratR.one) (t3 (a * 8)) (fun y => PolyCut.pw ratR (ha l (gu η h y).1 x.1) (M + M))) (fun _ => ratR.mul e8 (ratR.mul C1 (Rf η h a (M + M)))) (fun x => by
      have t := hJ x.1 x.2
      rw [← I_t3 (fun b c d => PolyCut.pw ratR (ha l (gp η h b c d) x.1) (M + M)) (a * 8)] at t
      exact t)
    rw [SumUniq.I_sx ratR w1 l1 (fun _ => ratR.one) (fun x y => PolyCut.pw ratR (ha l (gu η h y).1 x.1) (M + M)) (t3 (a * 8)), CubeMono.I_cg ratR (fun _ => ratR.one) (t3 (a * 8)) _ _ hiv,
      NaProd.I_k, NaProd.I_k w1 l1, I1] at j
    exact ratO.le_trans _ _ _ j (R2aAbs.leq ratR ratO _ _ (by lib_ring))
  have tp : Pos ratR ratO τ := BallMass.pos_up _ _ LimLe.one_pos t1
  have q2 := B2Box.pos_mul ratR ratO _ _ tp n1p
  have c0 : ratO.le ratR.zero (LinkVol.Z1 ratR w1 l1 (fM l (M + M))) := by
    rw [← hiv (0, 0, 0)]
    exact I_nn ratR ratO w1 l1 w0 _ (fun x => (pw_1 _ (ha_01 l hl l0 _ x.1 (gp_un η h 0 0 0) x.2) (M + M)).1)
  have i := LibRat.mul_invQ _ q2.2
  have j0 := (SphPos.inv_pos _ q2).1
  have i' : ratR.mul (ratR.mul τ (ratR.mul C1 (Rf η h a (M + M)))) (invQ (ratR.mul τ (ratR.mul C1 (Rf η h a (M + M))))) = ratR.one := i
  generalize invQ (ratR.mul τ (ratR.mul C1 (Rf η h a (M + M)))) = j at i' j0
  have hb : ratR.mul (ratR.mul (LinkVol.Z1 ratR w1 l1 (fM l (M + M))) j) (ratR.mul τ (ratR.mul C1 (Rf η h a (M + M)))) = LinkVol.Z1 ratR w1 l1 (fM l (M + M)) := by
    rw [ratR.mul_assoc, ratR.mul_comm j, i', ratR.mul_comm, ratR.one_mul]
  have b0 := ratO.mul_nonneg _ _ c0 j0
  have wb : ∀ (f : Nat × Nat × Nat → Q), I ratR (fun _ => ratR.mul (LinkVol.Z1 ratR w1 l1 (fM l (M + M))) j) (t3 (a * 8)) f =
      ratR.mul (ratR.mul (LinkVol.Z1 ratR w1 l1 (fM l (M + M))) j) (I ratR (fun _ => ratR.one) (t3 (a * 8)) f) := fun f => by
    rw [← SumUniq.I_w ratR (fun _ => ratR.one) _ f (t3 (a * 8))]
    have e : (fun _ : Nat × Nat × Nat => ratR.mul (ratR.mul (LinkVol.Z1 ratR w1 l1 (fM l (M + M))) j) ratR.one) = fun _ => ratR.mul (LinkVol.Z1 ratR w1 l1 (fM l (M + M))) j := by
      have o : ratR.mul (ratR.mul (LinkVol.Z1 ratR w1 l1 (fM l (M + M))) j) ratR.one = ratR.mul (LinkVol.Z1 ratR w1 l1 (fM l (M + M))) j := by lib_ring
      rw [o]
    rw [e]
  refine ⟨_, b0, ?_, fun f t ε ε2 ζ F ζ1 f0 fF hs ε0 ε20 ζ0 ζ10 o hζ hz => ?_⟩
  · rw [wb]
    refine B3Box.cancelN ratR ratO (ratR.mul τ (ratR.mul C1 (Rf η h a (M + M)))) _ _ q2 ?_
    have r := ratO.mul_nonneg _ _ m00 (to_sub ratR ratO _ _ t1)
    refine ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ (ratR.mul (LinkVol.Z1 ratR w1 l1 (fM l (M + M))) (I ratR (fun _ => ratR.one) (t3 (a * 8)) (fun _ => ratR.one))) ?_)
      (ratO.le_trans _ _ _ hma (of_cert ratR ratO _ _ _ r (by
        generalize e8 = u
        lib_ring)))
    exact ((ratR.mul_assoc _ _ _).symm.trans (congrArg (fun v => ratR.mul v (I ratR (fun _ => ratR.one) (t3 (a * 8)) (fun _ => ratR.one))) ((ratR.mul_comm _ _).trans hb)))
  · have F0 : ratO.le ratR.zero F := ratO.le_trans _ _ _ (f0 (gu η h (0, 0, 0))) (fF _)
    have z0 := ratO.mul_nonneg _ _ ζ0 F0
    have t0 := ratO.le_trans _ _ _ LimLe.one_pos.1 t1
    have B := H1 h a (2 * N) h0 g hη (eN.trans (show 2 * q * N = q * (2 * N) by lib_nat)) (ratO.le_trans _ _ _ hh k1) _ hJ (ratR.mul C1 (Rf η h a (M + M))) ε
      (ratR.mul (ratR.mul e8 (ratR.mul C1 (Rf η h a (M + M)))) ε) en (ratO.mul_nonneg _ _ m00 ε0) (ratO.le_refl _)
      (of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (ratO.mul_nonneg _ _ (to_sub ratR ratO _ _ n01) ε0) (ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ e81 n1p.1) ε0)) (by
        generalize e8 = u
        lib_ring))
      E w1 l1 hE hq f t τ ε2 ζ F (ratR.mul ζ F) f0 fF hs t0 ε20 o hζ z0 (ratO.le_refl _)
    have ej : ratR.mul (ratR.mul ζ F) (cu (a * 8) ratR.one) = cu (a * 8) (ratR.mul ζ F) := by
      rw [← cu_c]
      exact congrArg (cu (a * 8)) (by lib_ring)
    have u1 := BumpErr.be_up ratR ratO _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ w0 (fun _ => LimLe.one_pos.1) t0 ε20 B
    have u0 := BumpErr.be_lo ratR ratO _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ w0 (fun _ => LimLe.one_pos.1) ε20 B
    rw [s3_1, I1, ej] at u1 u0
    have J0 := I_nn ratR ratO (fun _ => ratR.one) (t3 (a * 8)) (fun _ => LimLe.one_pos.1) (fun y => f (gu η h y)) (fun y => f0 _)
    unfold NaProd.Na
    rw [wb]
    exact alg _ _ _ _ τ _ _ e8 κ ε ε2 _ ζ1 hb q2 n0p u1 u0 hz n01 n1k t1 κ1 e80 ε0 ε20 ζ10 b0 J0

end LinkNa
#print axioms LinkNa.alg
#print axioms LinkNa.na
