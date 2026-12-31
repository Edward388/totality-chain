/-
  ym/LinkNr — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47m-9b2, part 24): the comparison MeasLoss.Nr for one link.
  R is the reference sum, n1 = C1 R with p³ C1 = q³ (1 + 3 δ), and every point of the group has at most 8 n1 grid points (ym/GridFar).
    cu_dbl    (2 q)³ = 8 q³
    num       the two conditions of ym/BumpErr.nr_be on the errors from two conditions on the function:
              16 C1 (ε + ε₂) ≤ δ₁ (1 − δ) I(f) and 2 (8a)³ ζ F ≤ δ₁ n0 I(f)
    nr        **for a good degree M there is s > 0 such that for all grids with p h ≤ s the sum of f over SU(2) and the sum over the grid with one
              constant weight agree up to τ² κ, if f is between 0 and F, at most ε outside the small set, satisfies Os t τ ε₂, and the two
              conditions hold; κ is any number with (1 + δ₁) C1 ≤ κ (1 − δ₁)(1 − δ)**
  All conditions on f are relative to its own sum I(f).  They are not proved for the kernel of a box here.
  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.GridFar

namespace LinkNr

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec (to_sub of_cert nn_add)
open SU2Char (cN)
open GridCmp GridBump BumpIn GridCount BumpPick GridBe GridCnt GridPt GridCon GridIv
open TwistGap (H4 qn)
open YMChain (Pos)
open CubeMono (I)
open SliceGp (Un unG)
open PolyInv (Ri Li)
open LinkInv (Pd)
open GqPoly (dk)
open SmallVol (fM)
open GaussSum (sm)

/-- 8 -/
def e8 : Q := ratR.mul (ratR.add ratR.one ratR.one) (ratR.mul (ratR.add ratR.one ratR.one) (ratR.add ratR.one ratR.one))

theorem cu_dbl (q : Nat) (x : Q) : cu (2 * q) x = cu q (ratR.mul e8 x) := by
  have e2 : cN ratR 2 = ratR.add ratR.one ratR.one := by decide
  unfold cu e8
  rw [SU2CharExp.cN_mul, e2]
  lib_ring

theorem e81 : ratO.le ratR.zero (ratR.add e8 (ratR.neg ratR.one)) := by
  have o := LimLe.one_pos.1
  have o2 := nn_add ratR ratO _ _ o o
  refine ratO.le_trans _ _ _ (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ o2 o2) (nn_add ratR ratO _ _ o2 o)) (R2aAbs.leq ratR ratO _ _ ?_)
  unfold e8
  lib_ring

/-- **the errors** -/
theorem num (τ n0 n1 C1 R δ ε ε2 e J1 If δ1 : Q) (t1 : ratO.le ratR.one τ) (n01 : ratO.le n0 n1) (e00 : n0 = ratR.mul (ratR.add ratR.one (ratR.neg δ)) R) (e01 : n1 = ratR.mul C1 R)
    (R0 : ratO.le ratR.zero R) (i0 : ratO.le ratR.zero If) (δ0 : ratO.le ratR.zero δ1) (z1 : ratO.le ratR.zero (ratR.add (ratR.mul e J1) (ratR.mul ε2 (ratR.mul e8 n1))))
    (a1 : ratO.le (ratR.mul (ratR.mul e8 C1) (ratR.add (ratR.add ε ε2) (ratR.add ε ε2))) (ratR.mul δ1 (ratR.mul (ratR.add ratR.one (ratR.neg δ)) If)))
    (a3 : ratO.le (ratR.add (ratR.mul e J1) (ratR.mul e J1)) (ratR.mul δ1 (ratR.mul n0 If))) (l : Q) (hl : ratR.add l l = ratR.one) (l0 : ratO.le ratR.zero l) :
    ratO.le (ratR.mul (ratR.add (ratR.add (ratR.mul τ (ratR.mul (ratR.mul e8 n1) ε)) (ratR.mul e J1)) (ratR.mul ε2 (ratR.mul e8 n1))) ratR.one) (ratR.mul δ1 (ratR.mul (ratR.mul τ n1) If)) ∧
    ratO.le (ratR.mul (ratR.add (ratR.add (ratR.mul (ratR.mul e8 n1) ε) (ratR.mul e J1)) (ratR.mul ε2 (ratR.mul e8 n1))) ratR.one) (ratR.mul δ1 (ratR.mul n0 If)) := by
  have t0 := ratO.le_trans _ _ _ LimLe.one_pos.1 t1
  have b1 := ratO.mul_nonneg _ _ R0 (to_sub ratR ratO _ _ a1)
  have hv := ratO.mul_nonneg _ _ l0 (nn_add ratR ratO _ _ b1 (to_sub ratR ratO _ _ a3))
  have s : ratO.le (ratR.mul (ratR.add (ratR.add (ratR.mul (ratR.mul e8 n1) ε) (ratR.mul e J1)) (ratR.mul ε2 (ratR.mul e8 n1))) ratR.one) (ratR.mul δ1 (ratR.mul n0 If)) := by
    refine of_cert ratR ratO _ _ _ hv ?_
    rw [e00, e01]
    generalize e8 = u
    have r1 : ∀ X Y : Q, ratR.mul l (ratR.add (ratR.add X (ratR.neg (ratR.add Y Y))) ratR.zero) = ratR.add (ratR.mul l X) (ratR.neg (ratR.mul (ratR.add l l) Y)) := fun X Y => by lib_ring
    have r2 : ratR.add (ratR.mul R (ratR.add (ratR.mul δ1 (ratR.mul (ratR.add ratR.one (ratR.neg δ)) If)) (ratR.neg (ratR.mul (ratR.mul u C1) (ratR.add (ratR.add ε ε2) (ratR.add ε ε2))))))
        (ratR.add (ratR.mul δ1 (ratR.mul (ratR.mul (ratR.add ratR.one (ratR.neg δ)) R) If)) (ratR.neg (ratR.add (ratR.mul e J1) (ratR.mul e J1)))) =
        ratR.add (ratR.add (ratR.add (ratR.mul δ1 (ratR.mul (ratR.mul (ratR.add ratR.one (ratR.neg δ)) R) If)) (ratR.mul δ1 (ratR.mul (ratR.mul (ratR.add ratR.one (ratR.neg δ)) R) If)))
          (ratR.neg (ratR.add (ratR.add (ratR.add (ratR.mul (ratR.mul u (ratR.mul C1 R)) ε) (ratR.mul e J1)) (ratR.mul ε2 (ratR.mul u (ratR.mul C1 R))))
            (ratR.add (ratR.add (ratR.mul (ratR.mul u (ratR.mul C1 R)) ε) (ratR.mul e J1)) (ratR.mul ε2 (ratR.mul u (ratR.mul C1 R))))))) ratR.zero := by lib_ring
    rw [r2, r1]
    have r3 : ∀ A : Q, ratR.mul l (ratR.add A A) = ratR.mul (ratR.add l l) A := fun A => by lib_ring
    rw [r3, hl]
    lib_ring
  refine ⟨?_, s⟩
  have k1 := ratO.mul_nonneg _ _ t0 (to_sub ratR ratO _ _ s)
  have k2 := ratO.mul_nonneg _ _ (to_sub ratR ratO _ _ t1) z1
  have k3 := ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ δ0 t0) i0) (to_sub ratR ratO _ _ n01)
  refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ k1 k2) k3) ?_
  generalize e8 = u
  lib_ring

theorem s3_1 (n : Nat) : I ratR (fun _ => ratR.one) (t3 n) (fun _ => ratR.one) = cu n ratR.one := by
  rw [I_t3 (fun _ _ _ => ratR.one) n]
  have k : ∀ (c : Q) (m : Nat), BlockSum.sN ratR (fun _ => c) m = ratR.mul (cN ratR m) c := fun c m => by
    induction m with
    | zero =>
      show ratR.zero = ratR.mul ratR.zero c
      lib_ring
    | succ m ih =>
      show ratR.add (BlockSum.sN ratR (fun _ => c) m) c = ratR.mul (ratR.add ratR.one (cN ratR m)) c
      rw [ih]
      lib_ring
  unfold GridCmp.s3 cu
  rw [k, k, k]

theorem mn (a b : Q) (ha : Pos ratR ratO a) (hb : Pos ratR ratO b) : ∃ s, Pos ratR ratO s ∧ ratO.le s a ∧ ratO.le s b := by
  cases ratO.le_total a b with
  | inl h => exact ⟨a, ha, ratO.le_refl _, h⟩
  | inr h => exact ⟨b, hb, h, ratO.le_refl _⟩

theorem cu_pos (n : Nat) (hn : 1 ≤ n) (x : Q) (hx : Pos ratR ratO x) : Pos ratR ratO (cu n x) := by
  have p0 : Pos ratR ratO (cN ratR n) := BallMass.pos_up _ _ LimLe.one_pos (by
    have t := cn_le hn
    rw [n1] at t
    exact t)
  exact B2Box.pos_mul ratR ratO _ _ p0 (B2Box.pos_mul ratR ratO _ _ p0 (B2Box.pos_mul ratR ratO _ _ p0 hx))

/-- **one link: the sum over SU(2) and the sum over the grid** -/
theorem nr (M : Nat) (η δ μ l C1 : Q) (p q : Nat) (e0 : Pos ratR ratO η) (d0 : Pos ratR ratO δ) (d1 : Pos ratR ratO (ratR.add ratR.one (ratR.neg δ))) (m0 : ratO.le ratR.zero μ)
    (m1 : ratO.le (ratR.mul μ (ratR.add ratR.one (rr η))) ratR.one) (em : ratR.mul μ (cN ratR q) = cN ratR p) (hp : 1 ≤ p) (hpq : p ≤ q)
    (hl : ratR.add l l = ratR.one) (l0 : ratO.le ratR.zero l)
    (h3 : ratO.le (ratR.add (ratR.add (ratR.mul (D8 η) (D8 η)) (ratR.mul (D8 η) (D8 η))) (ratR.mul (D8 η) (D8 η))) ratR.one) (hM : Gd η δ M)
    (hC : cu p C1 = cu q (ratR.add ratR.one (ratR.add δ (ratR.add δ δ)))) :
    ∃ s, Pos ratR ratO s ∧ ∀ (h : Q) (a N : Nat), ratO.le ratR.zero h → Ah η h a → ratO.le h η → a * 8 = (2 * q) * N → ratO.le (ratR.mul (cN ratR p) h) s →
      ∀ (E : Nat) (w1 : Un ratR → Q) (l1 : List (Un ratR)), dk 4 (M + M) ≤ E → (∀ u, ratO.le ratR.zero (w1 u)) → I ratR w1 l1 (fun _ => ratR.one) = ratR.one →
        (∀ f, Pd E f → Ri ratR (unG ratR) w1 l1 f ∧ Li ratR (unG ratR) w1 l1 f) →
      ∀ (f : Un ratR → Q) (t τ ε ε2 ζ F δ1 κ : Q), (∀ x, ratO.le ratR.zero (f x)) → (∀ x, ratO.le (f x) F) → (∀ x, Sm η x.1 ∨ ratO.le (f x) ε) →
        ratO.le ratR.one τ → ratO.le ratR.zero ε → ratO.le ratR.zero ε2 → ratO.le ratR.zero ζ → Os t τ ε2 f →
        (∀ s, ratO.le ratR.zero s → ratO.le s (ratR.mul l (ratR.add ratR.one t)) → ratO.le (PolyCut.pw ratR s (M + M)) ζ) →
        ratO.le ratR.zero δ1 → Pos ratR ratO (ratR.add ratR.one (ratR.neg δ1)) →
        ratO.le (ratR.mul (ratR.mul e8 C1) (ratR.add (ratR.add ε ε2) (ratR.add ε ε2))) (ratR.mul δ1 (ratR.mul (ratR.add ratR.one (ratR.neg δ)) (I ratR w1 l1 f))) →
        ratO.le (ratR.add (cu (a * 8) (ratR.mul ζ F)) (cu (a * 8) (ratR.mul ζ F))) (ratR.mul δ1 (ratR.mul (ratR.mul (ratR.add ratR.one (ratR.neg δ)) (Rf η h a (M + M))) (I ratR w1 l1 f))) →
        ratO.le (ratR.mul (ratR.add ratR.one δ1) C1) (ratR.mul κ (ratR.mul (ratR.add ratR.one (ratR.neg δ1)) (ratR.add ratR.one (ratR.neg δ)))) →
        ∃ b, ratO.le ratR.zero b ∧ MeasLoss.Nr w1 l1 (fun _ => ratR.mul b ratR.one) (t3 (a * 8)) (gu η h) (ratR.mul (ratR.mul τ τ) κ) f := by
  have d1' : ratO.le δ ratR.one := of_cert ratR ratO _ _ _ d1.1 rfl
  obtain ⟨s1, s10, H1⟩ := be M η δ μ l p q e0 d0 d1' m0 m1 em hp hpq hl l0 h3 hM
  obtain ⟨s2, s20, H2⟩ := GridFar.far M η δ μ l p q e0 d0 m0 m1 em hp hpq hl l0 h3 hM
  obtain ⟨s, s0, k1, k2⟩ := mn s1 s2 s10 s20
  refine ⟨s, s0, fun h a N h0 g hη eN hh E w1 l1 hE w0 I1 hq f t τ ε ε2 ζ F δ1 κ f0 fF hs t1 ε0 ε20 ζ0 o hζ δ0 δ1p a1 a3 hκ => ?_⟩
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
  have F0 : ratO.le ratR.zero F := ratO.le_trans _ _ _ (f0 (gu η h (0, 0, 0))) (fF _)
  have z0 := ratO.mul_nonneg _ _ ζ0 F0
  have B := H1 h a (2 * N) h0 g hη (eN.trans (show 2 * q * N = q * (2 * N) by lib_nat)) (ratO.le_trans _ _ _ hh k1) _ hJ (ratR.mul C1 (Rf η h a (M + M))) ε
    (ratR.mul (ratR.mul e8 (ratR.mul C1 (Rf η h a (M + M)))) ε) en (ratO.mul_nonneg _ _ m00 ε0) (ratO.le_refl _)
    (of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (ratO.mul_nonneg _ _ (to_sub ratR ratO _ _ n01) ε0) (ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ e81 n1p.1) ε0)) (by
      generalize e8 = u
      lib_ring))
    E w1 l1 hE hq f t τ ε2 ζ F (ratR.mul ζ F) f0 fF hs (ratO.le_trans _ _ _ LimLe.one_pos.1 t1) ε20 o hζ z0 (ratO.le_refl _)
  have i0 := CubeMono.I_nn ratR ratO w1 l1 w0 f f0
  have ej : ratR.mul (ratR.mul ζ F) (cu (a * 8) ratR.one) = cu (a * 8) (ratR.mul ζ F) := by
    rw [← cu_c]
    exact congrArg (cu (a * 8)) (by lib_ring)
  have nm := num τ _ _ C1 (Rf η h a (M + M)) δ ε ε2 (ratR.mul ζ F) (cu (a * 8) ratR.one) (I ratR w1 l1 f) δ1 t1 n01 rfl rfl Rp.1 i0 δ0
    (nn_add ratR ratO _ _ (ratO.mul_nonneg _ _ z0 (J_nn (a * 8))) (ratO.mul_nonneg _ _ ε20 m00)) a1 (by
      rw [ej]
      exact a3) l hl l0
  have q1 := B2Box.pos_mul ratR ratO _ _ (BallMass.pos_up _ _ LimLe.one_pos (of_cert ratR ratO ratR.one (ratR.add ratR.one δ1) _ δ0 (by lib_ring))) n1p
  have tp : Pos ratR ratO τ := BallMass.pos_up _ _ LimLe.one_pos t1
  have q2 := B2Box.pos_mul ratR ratO _ _ tp q1
  have c0 : ratO.le ratR.zero (LinkVol.Z1 ratR w1 l1 (fM l (M + M))) := by
    rw [← B.iv (0, 0, 0)]
    exact CubeMono.I_nn ratR ratO w1 l1 w0 _ (fun x => (pw_1 _ (ha_01 l hl l0 _ x.1 (gp_un η h 0 0 0) x.2) (M + M)).1)
  refine ⟨ratR.mul (LinkVol.Z1 ratR w1 l1 (fM l (M + M))) (invQ (ratR.mul τ (ratR.mul (ratR.add ratR.one δ1) (ratR.mul C1 (Rf η h a (M + M)))))),
    ratO.mul_nonneg _ _ c0 (SphPos.inv_pos _ q2).1, ?_⟩
  refine BumpErr.nr_be w1 l1 (fun _ => ratR.one) (t3 (a * 8)) (gu η h) _ f _ τ _ _ _ _ ε2 _ _ κ δ1 w0 (fun _ => LimLe.one_pos.1) f0
    (ratO.mul_nonneg _ _ c0 (SphPos.inv_pos _ q2).1) ε20 B tp q1 (B2Box.pos_mul ratR ratO _ _ δ1p n0p) ?_ ?_ ?_ ?_
  · rw [s3_1, I1]
    exact nm.1
  · rw [s3_1, I1]
    exact nm.2
  · have i := LibRat.mul_invQ _ q2.2
    have i' : ratR.mul (ratR.mul τ (ratR.mul (ratR.add ratR.one δ1) (ratR.mul C1 (Rf η h a (M + M))))) (invQ (ratR.mul τ (ratR.mul (ratR.add ratR.one δ1) (ratR.mul C1 (Rf η h a (M + M)))))) = ratR.one := i
    rw [ratR.mul_assoc, ratR.mul_comm (invQ _), i', ratR.mul_comm, ratR.one_mul]
  · exact of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ (to_sub ratR ratO _ _ hκ) Rp.1) (by lib_ring)
where
  J_nn (n : Nat) : ratO.le ratR.zero (cu n ratR.one) := ratO.mul_nonneg _ _ (cn_nn n) (ratO.mul_nonneg _ _ (cn_nn n) (ratO.mul_nonneg _ _ (cn_nn n) LimLe.one_pos.1))

end LinkNr
#print axioms LinkNr.cu_dbl
#print axioms LinkNr.num
#print axioms LinkNr.s3_1
#print axioms LinkNr.mn
#print axioms LinkNr.cu_pos
#print axioms LinkNr.nr
#print axioms LinkNr.e81
