/-
  ym/SumDec — T45, CL1-b3 (Band0, the change of the loss in β, step 47m-17l15e3): the sum over all the scales of the free averages of a summable function.
    tt j     the time 2 N_j;  ct_e: between tt j and tt (j+1) there are 256 · 4^j · x0 steps
    blk      these steps give together at most 512 · 4^(−j)
    total    **t Σ_(n < tt J) (Sⁿ g)(y) ≤ 1024 at every point y, for g ≥ 0 periodic with sum 1, t = 1/x0 and a side which is a multiple of 2^J**
  So if C(z) ≥ |the correlation of an observable at y with the terms of the second order at z| had a sum over z bounded by A, the terms of the second order of ym/CurvTel summed over all the steps would be at
  most 1024 A, with no factor for the number of steps.  THE SUMMABILITY OF THIS CORRELATION IS OPEN.  By hand it does not follow from a closed system with absolute values: the identity for the correlation
  of two curvatures at the distance r gives r^(−2) and not r^(−4), so that a cancellation has to be used.  DefClos.FamB, Band0, OneCell and T45 stay open.  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.FreeKer

namespace SumDec

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec PoinLine BlkProd CycAve FreeDec
open SU2Char (cN)
open ScaleSys (cn_0 sN)
open NashSeq (db xx Nn t5 c_db c_t5)

/-- the time 2 N_j -/
def tt (x0 j : Nat) : Nat := Nn x0 j + Nn x0 j
/-- the steps between two times -/
def gp (x0 j : Nat) : Nat := db (t5 (xx x0 (j + 1)))

theorem tt_s (x0 j : Nat) : tt x0 (j + 1) = tt x0 j + gp x0 j := by
  show (Nn x0 j + t5 (xx x0 (j + 1))) + (Nn x0 j + t5 (xx x0 (j + 1))) = (Nn x0 j + Nn x0 j) + (t5 (xx x0 (j + 1)) + t5 (xx x0 (j + 1)))
  generalize Nn x0 j = a
  generalize t5 (xx x0 (j + 1)) = b
  lib_nat

/-- 256 -/
def k8 : Q := ratR.mul (ratR.add ratR.one ratR.one) (ratR.mul (cN ratR 32) (ratR.mul (ratR.add ratR.one ratR.one) (ratR.add ratR.one ratR.one)))

theorem ct_e (x0 j : Nat) : cN ratR (gp x0 j) = ratR.mul k8 (cN ratR (xx x0 j)) := by
  unfold gp
  rw [c_db, c_t5]
  show ratR.add (ratR.mul (cN ratR 32) (cN ratR (db (db (xx x0 j))))) (ratR.mul (cN ratR 32) (cN ratR (db (db (xx x0 j))))) = _
  rw [c_db, c_db]
  unfold k8
  generalize cN ratR 32 = a
  generalize cN ratR (xx x0 j) = b
  lib_ring

/-- 4^(−j) -/
def wj (j : Nat) : Q := sq (hp j)
theorem wj_0 (j : Nat) : ratO.le ratR.zero (wj j) := sq0 _
theorem wj_s (j : Nat) : ratR.mul (ratR.mul (ratR.add ratR.one ratR.one) (ratR.add ratR.one ratR.one)) (wj (j + 1)) = wj j := by
  have e : ratR.mul (ratR.mul (ratR.add ratR.one ratR.one) (ratR.add ratR.one ratR.one)) (sq (ratR.mul (hp j) hf2)) = ratR.mul (sq (ratR.mul (ratR.add ratR.one ratR.one) hf2)) (sq (hp j)) := by
    generalize hp j = x
    generalize hf2 = y
    unfold sq
    lib_ring
  refine e.trans ?_
  rw [hf_e]
  show ratR.mul (sq ratR.one) (sq (hp j)) = sq (hp j)
  generalize sq (hp j) = x
  unfold sq
  lib_ring

section
variable (l J : Nat) (hL : ∃ m, l + 1 = m * n2 J) (x0 : Nat) (h16 : ∃ i, x0 = 16 + i) (t : Q) (ht : ratR.mul (cN ratR x0) t = ratR.one)

include ht in
/-- 4^j x0 · t · 2^(−4j) = 4^(−j) -/
theorem xv (j : Nat) : ratR.mul (ratR.mul t (cN ratR (xx x0 j))) (vj j) = wj j := by
  rw [xx_e]
  have e : ratR.mul (ratR.mul t (ratR.mul (sq (cN ratR (n2 j))) (cN ratR x0))) (vj j) = ratR.mul (ratR.mul (ratR.mul (cN ratR x0) t) (sq (ratR.mul (cN ratR (n2 j)) (hp j)))) (wj j) := by
    unfold vj wj
    generalize cN ratR (n2 j) = a
    generalize hp j = b
    generalize cN ratR x0 = c
    unfold sq
    lib_ring
  rw [e, ht, hp_e]
  generalize wj j = x
  unfold sq
  lib_ring

variable (g : B4 → Q) (hg : Pr4 l g) (g0 : ∀ b, ratO.le ratR.zero (g b)) (g1 : I4 (l + 1) g = ratR.one)
  (y1 y2 y3 y4 : Nat) (h1 : y1 ≤ l) (h2 : y2 ≤ l) (h3 : y3 ≤ l) (h4 : y4 ≤ l)

/-- the values at the point y -/
def F (l : Nat) (t : Q) (g : B4 → Q) (y1 y2 y3 y4 : Nat) (n : Nat) : Q := it l t g n (y1, y2, y3, y4, ())

include hL h16 ht hg g0 g1 h1 h2 h3 h4 in
/-- **the steps of one scale** -/
theorem blk (j : Nat) (hj : ∃ i, J = j + i) : ratO.le (ratR.mul t (sN (fun e => F l t g y1 y2 y3 y4 (tt x0 j + e)) (gp x0 j))) (ratR.mul (ratR.add k8 k8) (wj j)) := by
  have a := s_mo (fun e => F l t g y1 y2 y3 y4 (tt x0 j + e)) (fun _ => ratR.add (vj j) (vj j)) (gp x0 j) (fun e _ => by
    have p := FreeKer.ptw l t J hL x0 h16 ht g hg g0 g1 j hj 0 e y1 y2 y3 y4 h1 h2 h3 h4
    have q : (Nn x0 j + e) + (Nn x0 j + 0) = tt x0 j + e := by
      unfold tt
      generalize Nn x0 j = a
      lib_nat
    rw [q] at p
    exact p)
  rw [s_c, ct_e] at a
  have t0 := t_0 x0 h16 t ht
  have b := ratO.mul_nonneg _ _ t0 (to_sub ratR ratO _ _ a)
  refine of_cert ratR ratO _ _ _ b ?_
  rw [← xv x0 t ht j]
  generalize sN (fun e => F l t g y1 y2 y3 y4 (tt x0 j + e)) (gp x0 j) = s
  generalize cN ratR (xx x0 j) = x
  generalize vj j = v
  generalize k8 = k
  lib_ring

/-- 1024 -/
def kk : Q := ratR.add (ratR.add k8 k8) (ratR.add k8 k8)
theorem k8_0 : ratO.le ratR.zero k8 := ratO.mul_nonneg _ _ two_p.1 (ratO.mul_nonneg _ _ (cn_0 32) (ratO.mul_nonneg _ _ two_p.1 two_p.1))
theorem kk_e : kk = cN ratR 1024 := by
  show _ = cN ratR (db (db (db (db (db (t5 1))))))
  rw [c_db, c_db, c_db, c_db, c_db, c_t5, c1]
  unfold kk k8
  generalize cN ratR 32 = a
  lib_ring

include hL h16 ht hg g0 g1 h1 h2 h3 h4 in
theorem tot (j : Nat) : (∃ i, J = j + i) → ratO.le (ratR.add (ratR.mul t (sN (F l t g y1 y2 y3 y4) (tt x0 j))) (ratR.mul kk (wj j))) kk := by
  induction j with
  | zero =>
    intro _
    refine R2aAbs.leq ratR ratO _ _ ?_
    show ratR.add (ratR.mul t ratR.zero) (ratR.mul kk (ratR.mul ratR.one ratR.one)) = kk
    generalize kk = k
    lib_ring
  | succ j ih =>
    intro hj
    have hj' : ∃ i, J = j + i := by
      obtain ⟨i, e⟩ := hj
      exact ⟨i + 1, by
        rw [e]
        lib_nat⟩
    have a := ih hj'
    have b := blk l J hL x0 h16 t ht g hg g0 g1 y1 y2 y3 y4 h1 h2 h3 h4 j hj'
    have c := ratO.mul_nonneg _ _ k8_0 (wj_0 (j + 1))
    have c2 := nn_add ratR ratO _ _ c c
    rw [tt_s, s_cut]
    rw [← wj_s j] at a b
    refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ a) (to_sub ratR ratO _ _ b)) (nn_add ratR ratO _ _ c2 c2)) ?_
    unfold kk
    generalize sN (F l t g y1 y2 y3 y4) (tt x0 j) = s
    generalize sN (fun e => F l t g y1 y2 y3 y4 (tt x0 j + e)) (gp x0 j) = s'
    generalize wj (j + 1) = w
    generalize k8 = k
    lib_ring

include hL h16 ht hg g0 g1 h1 h2 h3 h4 in
/-- **the sum over the scales** -/
theorem total : ratO.le (ratR.mul t (sN (F l t g y1 y2 y3 y4) (tt x0 J))) (cN ratR 1024) := by
  rw [← kk_e]
  have a := tot l J hL x0 h16 t ht g hg g0 g1 y1 y2 y3 y4 h1 h2 h3 h4 J ⟨0, rfl⟩
  refine ratO.le_trans _ _ _ (of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ k8_0 k8_0) (nn_add ratR ratO _ _ k8_0 k8_0)) (wj_0 J)) ?_) a
  unfold kk
  generalize ratR.mul t (sN (F l t g y1 y2 y3 y4) (tt x0 J)) = x
  lib_ring
end

end SumDec
#print axioms SumDec.tt_s
#print axioms SumDec.ct_e
#print axioms SumDec.wj_0
#print axioms SumDec.wj_s
#print axioms SumDec.xv
#print axioms SumDec.blk
#print axioms SumDec.k8_0
#print axioms SumDec.kk_e
#print axioms SumDec.tot
#print axioms SumDec.total
