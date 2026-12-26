/-
  ns/MidRun.lean — T37 goal G795cnB-S6e5, steps (iii)-(iv): the midpoint run with one inner depth J for all steps,
      a_0 = a0,  a_{t+1} = midIt a_t (J + 1),
  keeps the step quantity Z_t = X_t + h (nu/2) D_t below Z_0 + t h^2 for every t <= T, when the data are small for the
  bound B = Z_0 + T h^2 (48 · 4 B <= nu/2) and 2^J (nu/2) h^2 >= 2 · 48 B^2 (such a J exists by PicardJ.j_pick).
    grow_B      one step: Z' <= Z + h^2 while Z <= B
    midRun, run_supp
    run_mid     Z_t <= Z_0 + t h^2 for t <= T
    run_small   with J chosen: the same for small data, for h /= 0
  Lean 4 core plus ns/MidGrow. Proofs by hand.
-/
import ns.MidGrow

namespace MidRun
open Open.RQ LibRat LibRing GalerkinQ FlatV BdLip CxBd VAbs WienerImp WienerImpStep PicardBall MidNext MidIter

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

/-- **One midpoint step grows Z by at most h^2 while Z <= B.** -/
theorem grow_B (R : Nat) (h nu B : Q) (hh : ratPos.nn h) (hnu : ratPos.nn nu) (hz : M nu GalerkinCN.halfQ ≠ zeroQ)
    (J : Nat) (a : K3 → V) (ha : ∀ q, inBox R q = false → a q = vz)
    (hZB : ratPos.nn (A B (N (Zm R h nu a))))
    (hBnu : ratPos.nn (A (M nu GalerkinCN.halfQ) (N (M c48 (A (A B B) (A B B))))))
    (hJ : ratPos.nn (A (M (HalveSeq.tw J) (M (M nu GalerkinCN.halfQ) (M h h)))
      (N (A (M c48 (M B B)) (M c48 (M B B)))))) :
    ratPos.nn (A (A (Zm R h nu a) (M h h)) (N (Zm R h nu (midIt R h nu a (J + 1))))) := by
  have hC : ratPos.nn c48 := c48_nn'
  have hZ := Zm_nn R h nu hh hnu a
  have hn2 : ratPos.nn (M nu GalerkinCN.halfQ) := ratPos.nn_mul _ _ hnu hf_nn
  have hBn : ratPos.nn B := ShiftSum.nn_eq _ (A (A B (N (Zm R h nu a))) (Zm R h nu a)) (by
      generalize Zm R h nu a = Z
      lib_ring) (ratPos.nn_add _ _ hZB hZ)
  have hsmall : ratPos.nn (A (M nu GalerkinCN.halfQ) (N (M c48
      (A (A (Zm R h nu a) (Zm R h nu a)) (A (Zm R h nu a) (Zm R h nu a)))))) :=
    ShiftSum.nn_eq _ (A (A (M nu GalerkinCN.halfQ) (N (M c48 (A (A B B) (A B B)))))
        (M c48 (A (A (A B (N (Zm R h nu a))) (A B (N (Zm R h nu a))))
          (A (A B (N (Zm R h nu a))) (A B (N (Zm R h nu a))))))) (by
      generalize Zm R h nu a = Z
      generalize c48 = C
      generalize M nu GalerkinCN.halfQ = n2
      lib_ring)
      (ratPos.nn_add _ _ hBnu (ratPos.nn_mul _ _ hC
        (ratPos.nn_add _ _ (ratPos.nn_add _ _ hZB hZB) (ratPos.nn_add _ _ hZB hZB))))
  have dW : ratPos.nn (A (M c48 (M B B)) (N (M c48 (M (Zm R h nu a) (Zm R h nu a))))) :=
    ShiftSum.nn_eq _ (M c48 (A (M (A B (N (Zm R h nu a))) B) (M (Zm R h nu a) (A B (N (Zm R h nu a)))))) (by
      generalize Zm R h nu a = Z
      generalize c48 = C
      lib_ring)
      (ratPos.nn_mul _ _ hC (ratPos.nn_add _ _ (ratPos.nn_mul _ _ hZB hBn) (ratPos.nn_mul _ _ hZ hZB)))
  have hWz : ratPos.nn (M c48 (M (Zm R h nu a) (Zm R h nu a))) := ratPos.nn_mul _ _ hC (ratPos.nn_mul _ _ hZ hZ)
  have sm := MidSBd.s_mid R h nu hh hnu a ha
  have one := MidW.mid_one_w R h nu hh hnu hz a ha hsmall J
  have h1 : ratPos.nn (M (M nu GalerkinCN.halfQ) (A (M (HalveSeq.tw J) (M h h))
      (N (M h (lsumK (fun k => vabs (nonlin R (GalerkinCN.mid a a) k)) (box R)))))) :=
    ShiftSum.nn_eq _ _ (by
      generalize lsumK (fun k => vabs (nonlin R (GalerkinCN.mid a a) k)) (box R) = S
      generalize Zm R h nu a = Z
      generalize HalveSeq.tw J = T
      generalize c48 = c
      generalize GalerkinCN.halfQ = t
      lib_ring) (ratPos.nn_add _ _ (ratPos.nn_add _ _ (ratPos.nn_add _ _ (ratPos.nn_add _ _ hJ dW) dW) hWz) sm)
  have h2 := PicardSize.nn_cancel _ _ hn2 hz h1
  have h3 : ratPos.nn (M (HalveSeq.tw J) (A (A (Zm R h nu a) (M h h)) (N (Zm R h nu (midIt R h nu a (J + 1)))))) :=
    ShiftSum.nn_eq _ _ (by
      generalize lsumK (fun k => vabs (nonlin R (GalerkinCN.mid a a) k)) (box R) = S
      generalize Zm R h nu (midIt R h nu a (J + 1)) = Z'
      generalize Zm R h nu a = Z
      generalize HalveSeq.tw J = T
      lib_ring) (ratPos.nn_add _ _ one h2)
  exact PicardSize.nn_cancel _ _ (HalveSeq.tw_nn J) (PicardRun.tw_ne J) h3

/-- The midpoint run with inner depth J. -/
def midRun (R : Nat) (h nu : Q) (J : Nat) (a0 : K3 → V) : Nat → K3 → V
  | 0 => a0
  | t + 1 => midIt R h nu (midRun R h nu J a0 t) (J + 1)

theorem run_supp (R : Nat) (h nu : Q) (J : Nat) (a0 : K3 → V) (ha0 : ∀ q, inBox R q = false → a0 q = vz) :
    ∀ t q, inBox R q = false → midRun R h nu J a0 t q = vz
  | 0, q, hq => ha0 q hq
  | t + 1, q, hq => it_supp R h nu (midRun R h nu J a0 t) (run_supp R h nu J a0 ha0 t) (J + 1) q hq

/-- **Z_t <= Z_0 + t h^2 for every t <= T.** -/
theorem run_mid (R : Nat) (h nu B : Q) (hh : ratPos.nn h) (hnu : ratPos.nn nu) (hz : M nu GalerkinCN.halfQ ≠ zeroQ)
    (J T : Nat) (a0 : K3 → V) (ha0 : ∀ q, inBox R q = false → a0 q = vz)
    (hB : ratPos.nn (A B (N (A (Zm R h nu a0) (M (castN ratR T) (M h h))))))
    (hBnu : ratPos.nn (A (M nu GalerkinCN.halfQ) (N (M c48 (A (A B B) (A B B))))))
    (hJ : ratPos.nn (A (M (HalveSeq.tw J) (M (M nu GalerkinCN.halfQ) (M h h)))
      (N (A (M c48 (M B B)) (M c48 (M B B)))))) :
    ∀ t, t ≤ T → ratPos.nn (A (A (Zm R h nu a0) (M (castN ratR t) (M h h))) (N (Zm R h nu (midRun R h nu J a0 t))))
  | 0, _ => ShiftSum.nn_eq _ ratR.zero (by
      show A (A (Zm R h nu a0) (M ratR.zero (M h h))) (N (Zm R h nu a0)) = ratR.zero
      generalize Zm R h nu a0 = Z
      lib_ring) ratPos.nn_zero
  | t + 1, ht => by
    have ht' : t ≤ T := Nat.le_of_succ_le ht
    have ih := run_mid R h nu B hh hnu hz J T a0 ha0 hB hBnu hJ t ht'
    have ⟨j, hj⟩ := NegKernel.le_ex ht'
    have c := PicardRun.cmul_le (M h h) (ratPos.nn_mul _ _ hh hh) t j
    rw [← hj] at c
    have hZB : ratPos.nn (A B (N (Zm R h nu (midRun R h nu J a0 t)))) :=
      ShiftSum.nn_eq _ (A (A (A B (N (A (Zm R h nu a0) (M (castN ratR T) (M h h)))))
          (A (M (castN ratR T) (M h h)) (N (M (castN ratR t) (M h h)))))
          (A (A (Zm R h nu a0) (M (castN ratR t) (M h h))) (N (Zm R h nu (midRun R h nu J a0 t))))) (by
        generalize Zm R h nu (midRun R h nu J a0 t) = Zt
        generalize Zm R h nu a0 = Z0
        generalize castN ratR T = cT
        generalize castN ratR t = ct
        lib_ring)
        (ratPos.nn_add _ _ (ratPos.nn_add _ _ hB c) ih)
    have st := grow_B R h nu B hh hnu hz J (midRun R h nu J a0 t) (run_supp R h nu J a0 ha0 t) hZB hBnu hJ
    exact ShiftSum.nn_eq _ (A (A (A (Zm R h nu a0) (M (castN ratR t) (M h h))) (N (Zm R h nu (midRun R h nu J a0 t))))
        (A (A (Zm R h nu (midRun R h nu J a0 t)) (M h h))
          (N (Zm R h nu (midIt R h nu (midRun R h nu J a0 t) (J + 1)))))) (by
      show A (A (Zm R h nu a0) (M (A ratR.one (castN ratR t)) (M h h)))
        (N (Zm R h nu (midIt R h nu (midRun R h nu J a0 t) (J + 1)))) = _
      generalize Zm R h nu (midIt R h nu (midRun R h nu J a0 t) (J + 1)) = Z1
      generalize Zm R h nu (midRun R h nu J a0 t) = Zt
      generalize Zm R h nu a0 = Z0
      generalize castN ratR t = ct
      lib_ring)
      (ratPos.nn_add _ _ ih st)

/-- **Small data: some inner depth J keeps Z_t <= Z_0 + t h^2 up to T.** -/
theorem run_small (R : Nat) (h nu : Q) (hh : ratPos.nn h) (hnu : ratPos.nn nu) (hz : M nu GalerkinCN.halfQ ≠ zeroQ)
    (hhz : h ≠ zeroQ) (T : Nat) (a0 : K3 → V) (ha0 : ∀ q, inBox R q = false → a0 q = vz)
    (hBnu : ratPos.nn (A (M nu GalerkinCN.halfQ) (N (M c48
      (A (A (A (Zm R h nu a0) (M (castN ratR T) (M h h))) (A (Zm R h nu a0) (M (castN ratR T) (M h h))))
        (A (A (Zm R h nu a0) (M (castN ratR T) (M h h))) (A (Zm R h nu a0) (M (castN ratR T) (M h h))))))))) :
    ∃ J, ∀ t, t ≤ T →
      ratPos.nn (A (A (Zm R h nu a0) (M (castN ratR t) (M h h))) (N (Zm R h nu (midRun R h nu J a0 t)))) := by
  have hq : ratPos.nn (M (M nu GalerkinCN.halfQ) (M h h)) :=
    ratPos.nn_mul _ _ (ratPos.nn_mul _ _ hnu hf_nn) (ratPos.nn_mul _ _ hh hh)
  have hqz : M (M nu GalerkinCN.halfQ) (M h h) ≠ zeroQ := MidGrow.mul_nz _ _ hz (MidGrow.mul_nz _ _ hhz hhz)
  obtain ⟨J, hJ⟩ := PicardJ.j_pick (M (M nu GalerkinCN.halfQ) (M h h))
    (M c48 (M (A (Zm R h nu a0) (M (castN ratR T) (M h h))) (A (Zm R h nu a0) (M (castN ratR T) (M h h))))) hq hqz
  have hB : ratPos.nn (A (A (Zm R h nu a0) (M (castN ratR T) (M h h)))
      (N (A (Zm R h nu a0) (M (castN ratR T) (M h h))))) :=
    ShiftSum.nn_eq _ ratR.zero (by
      generalize A (Zm R h nu a0) (M (castN ratR T) (M h h)) = B
      lib_ring) ratPos.nn_zero
  exact ⟨J, run_mid R h nu _ hh hnu hz J T a0 ha0 hB hBnu hJ⟩

end MidRun

#print axioms MidRun.grow_B
#print axioms MidRun.midRun
#print axioms MidRun.run_supp
#print axioms MidRun.run_mid
#print axioms MidRun.run_small
