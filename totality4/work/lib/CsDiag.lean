/-
  lib/CsDiag.lean — T46 shared library: cosine of a Cauchy real by the diagonal C(r)_n = cs (r_n) n
  (Archimedean ordered field, 1 ≠ 0; |r_n| ≤ 2; agent3 T45C-b5 (R2)).
    bC                 16·(1/2)^(2k), the uniform bound on the cosine terms
    bC_cauchy          its partial sums are Cauchy
    cs_seg             |cs x (N + j) − cs x N| ≤ Σ_{N ≤ k < N+j} bC k, uniformly in |x| ≤ 2
    csD_cauchy         r Cauchy ⇒ (cs (r n) n)_n Cauchy
    csD_congr          r ≈ r' ⇒ (cs (r n) n)_n ≈ (cs (r' n) n)_n
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.CsSnLip2
import lib.CsSnCauchy2
import lib.SConvRecip

namespace LibCsDiag
open DetChain LibRing LibCS LibGron LibCauchy LibIVTRoot LibExpCauchy LibSConvPoly LibExpBound LibLeibnizTest
  LibSinCosSeries LibSeriesComp LibCsSnCauchy LibEtBound2 LibCsSnCauchy2 LibCsSnLip2

variable {R : Type} (K : CRing R) (P : Pos K) (F : LibOF.OF K P) (h10 : K.one ≠ K.zero)

def bC (k : Nat) : R := K.mul (S16 K) (LibGeomCauchy.pw K (hv K P F) (2 * k))

include h10 in
theorem bC_cauchy (arch : ∀ x, ∃ n, le K P x (castN K n)) : Cauchy K P (fsum K (bC K P F)) :=
  geom16_cauchy K P F h10 arch _ (fun k => P.nn_mul _ _ (s16_nn K P) (LibGeomCauchy.pw_nn K P (hv_nn K P F h10) (2 * k)))
    (fun k => by
      have t := pw_sub_le K P F h10 k k
      rw [show k + k = 2 * k by lib_nat] at t
      exact t)

include h10 in
theorem cs_seg {x : R} (hx : Close K P (two K) x K.zero) (N j : Nat) :
    Close K P (sub K (fsum K (bC K P F) (N + j)) (fsum K (bC K P F) N)) (cs K P F x (N + j)) (cs K P F x N) :=
  seg_close K P (fun k => K.mul (sgn K k) (et K P F x (2 * k))) (bC K P F)
    (fun k => sgn_close K P (et_bound2 K P F h10 hx (2 * k)) k) N j

/-- The constant of cs_lip2. -/
def cL : R := K.mul (S16 K) (two K)

include F h10 in
theorem cL_pos : PosE K P (cL K) := by
  have t2 : PosE K P (two K) := ⟨LibGeomCauchy.nn_two K P, two_ne0 K P F h10⟩
  exact LibSConvRecip.posE_mul K P F (LibSConvRecip.posE_mul K P F (LibSConvRecip.posE_mul K P F t2 t2)
    (LibSConvRecip.posE_mul K P F t2 t2)) t2

include h10 in
theorem inv_posE {c : R} (hc : PosE K P c) : PosE K P (F.inv c) := by
  refine ⟨LibOF.nn_inv K P F _ hc.1 hc.2, fun h => h10 ?_⟩
  have m := F.mul_inv c hc.2
  rw [h] at m
  rw [← m]; lib_ring

section D
variable (r r' : Nat → R) (hr2 : ∀ n, Close K P (two K) (r n) K.zero) (hr2' : ∀ n, Close K P (two K) (r' n) K.zero)

def csD (n : Nat) : R := cs K P F (r n) n

include h10 hr2 in
/-- **The diagonal cosine is Cauchy.** -/
theorem csD_cauchy (arch : ∀ x, ∃ n, le K P x (castN K n)) (hr : Cauchy K P r) : Cauchy K P (csD K P F r) := fun e he => by
  have hh := half_pos K P F he
  have hq := half_pos K P F hh
  have hc := cL_pos K P F h10
  have hd : PosE K P (K.mul (half K P F e) (F.inv (cL K))) := LibSConvRecip.posE_mul K P F hh (inv_posE K P F h10 hc)
  obtain ⟨N1, hN1⟩ := bC_cauchy K P F h10 arch _ hq
  obtain ⟨N2, hN2⟩ := hr _ hd
  have mi := F.mul_inv (cL K) hc.2
  have hδ : K.mul (K.mul (K.mul (half K P F e) (F.inv (cL K))) (S16 K)) (two K) = half K P F e := by
    unfold cL at mi ⊢; lib_lc K [mi] [half K P F e]
  refine ⟨N1 + N2, fun m n hm hn => ?_⟩
  have seg : ∀ p, N1 + N2 ≤ p → ∀ x, Close K P (two K) x K.zero →
      Close K P (half K P F (half K P F e)) (cs K P F x p) (cs K P F x (N1 + N2)) := fun p hp x hx => by
    obtain ⟨i, hi⟩ := Nat.le.dest hp
    rw [← hi]
    exact close_mono K P (hN1 (N1 + N2 + i) (N1 + N2) (LibCauchy.le_l (Nat.le_trans (Nat.le_refl _) (Nat.le_add_right _ i)))
      (Nat.le_add_right N1 N2)).1 (cs_seg K P F h10 hx (N1 + N2) i)
  have t1 := seg m hm (r m) (hr2 m)
  have t3 := close_symm K P (seg n hn (r n) (hr2 n))
  have t2 := cs_lip2 K P F h10 (hr2 m) (hr2 n)
    (hN2 m n (Nat.le_trans (Nat.le_add_left N2 N1) hm) (Nat.le_trans (Nat.le_add_left N2 N1) hn)) (N1 + N2)
  rw [hδ] at t2
  have t := close_tri K P (close_tri K P t1 t2) t3
  have q := half_add K P F hh
  have q2 := half_add K P F he
  have esum : K.add (K.add (half K P F (half K P F e)) (half K P F e)) (half K P F (half K P F e)) = e := by
    rw [show K.add (K.add (half K P F (half K P F e)) (half K P F e)) (half K P F (half K P F e))
      = K.add (K.add (half K P F (half K P F e)) (half K P F (half K P F e))) (half K P F e) by lib_ring, q, q2]
  rw [esum] at t
  exact t

include h10 hr2 hr2' in
/-- **The diagonal cosine respects ≈.** -/
theorem csD_congr (hrr : Eqv K P r r') : Eqv K P (csD K P F r) (csD K P F r') := fun e he => by
  have hc := cL_pos K P F h10
  have hd : PosE K P (K.mul e (F.inv (cL K))) := LibSConvRecip.posE_mul K P F he (inv_posE K P F h10 hc)
  obtain ⟨N, hN⟩ := hrr _ hd
  have mi := F.mul_inv (cL K) hc.2
  have hδ : K.mul (K.mul (K.mul e (F.inv (cL K))) (S16 K)) (two K) = e := by
    unfold cL at mi ⊢; lib_lc K [mi] [e]
  refine ⟨N, fun n hn => ?_⟩
  have t := cs_lip2 K P F h10 (hr2 n) (hr2' n) (hN n hn) n
  rw [hδ] at t
  exact t

end D
end LibCsDiag

#print axioms LibCsDiag.bC_cauchy
#print axioms LibCsDiag.cs_seg
#print axioms LibCsDiag.cL_pos
#print axioms LibCsDiag.inv_posE
#print axioms LibCsDiag.csD_cauchy
#print axioms LibCsDiag.csD_congr
