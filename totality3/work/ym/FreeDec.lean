/-
  ym/FreeDec — T45, CL1-b3 (Band0, the change of the loss in β, step 47m-17l15d6): the decay of the free averages on the box with periodic boundary in four dimensions.
    n2 j     2^j;  dvd: a side which is a multiple of 2^J is one of 2^j for j ≤ J
    it       the averages Sⁿ f, S = 1 − t Δ, Δ the operator of ym/CycAve in four directions
    ineq     the inequality of ym/NashSeq at the scale j, from ym/BlkTor and ym/CycAve
    decay    **if the side is a multiple of 2^J, t = 1/x0 with x0 ≥ 16, f ≥ 0 has the period of the box and sum 1, then Σ (Sⁿ f)² ≤ 2 · 2^(−4 j) for all j ≤ J and n ≥ N_j**
    time     N_j ≤ 64 · 4^j · x0
  So the sum of the squares after n steps is at most of the order of n^(−2) + L^(−4), with constants free of the box: the decay of the probability of return in four dimensions, for the free averages.
  The covariant averages of ym/CurvTel have smaller weights (ym/DiaMag).  That the observables of DefClos.FamB have the weights which ym/ScaleSys needs does NOT follow from this alone.
  DefClos.FamB, Band0, OneCell and T45 stay open.  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.CycAve
import ym.NashSeq
import ym.BasePlain
import lib.Semi

namespace FreeDec

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec PoinLine BlkProd BlkTor CycAve
open YMChain (Pos)
open SU2Char (cN)
open ScaleSys (cn_0 sN)
open NashSeq (db xx Nn t5 c_db)

/-- 2^j -/
def n2 : Nat → Nat
  | 0 => 1
  | j + 1 => db (n2 j)

theorem dvd (j : Nat) : ∀ i, ∃ c, n2 (j + i) = c * n2 j
  | 0 => ⟨1, (Nat.one_mul _).symm⟩
  | i + 1 => by
    obtain ⟨c, e⟩ := dvd j i
    refine ⟨c + c, ?_⟩
    show n2 (j + i) + n2 (j + i) = (c + c) * n2 j
    rw [e]
    generalize n2 j = x
    lib_nat

/-- 1/2 and 2^(−j) -/
def hf2 : Q := invQ (ratR.add ratR.one ratR.one)
def hp : Nat → Q
  | 0 => ratR.one
  | j + 1 => ratR.mul (hp j) hf2
theorem two_p : Pos ratR ratO (ratR.add ratR.one ratR.one) := LimLe.pos_add _ _ LimLe.one_pos LimLe.one_pos.1
theorem hf_e : ratR.mul (ratR.add ratR.one ratR.one) hf2 = ratR.one := mul_invQ _ two_p.2
theorem hp_0 : ∀ j, ratO.le ratR.zero (hp j)
  | 0 => LimLe.one_pos.1
  | j + 1 => ratO.mul_nonneg _ _ (hp_0 j) (SphPos.inv_pos _ two_p).1
theorem c1 : cN ratR 1 = ratR.one := by
  show ratR.add ratR.one ratR.zero = ratR.one
  lib_ring
theorem hp_e : ∀ j, ratR.mul (cN ratR (n2 j)) (hp j) = ratR.one
  | 0 => by
    show ratR.mul (cN ratR 1) ratR.one = ratR.one
    rw [c1]
    exact ratR.one_mul _
  | j + 1 => by
    show ratR.mul (cN ratR (db (n2 j))) (ratR.mul (hp j) hf2) = ratR.one
    rw [c_db]
    have a : ratR.mul (ratR.add (cN ratR (n2 j)) (cN ratR (n2 j))) (ratR.mul (hp j) hf2) = ratR.mul (ratR.mul (cN ratR (n2 j)) (hp j)) (ratR.mul (ratR.add ratR.one ratR.one) hf2) := by
      generalize cN ratR (n2 j) = x
      generalize hp j = y
      generalize hf2 = z
      lib_ring
    rw [a, hp_e j, hf_e]
    exact ratR.one_mul _

/-- 2^(−4j) -/
def vj (j : Nat) : Q := sq (sq (hp j))
theorem vj_0 (j : Nat) : ratO.le ratR.zero (vj j) := sq0 _
theorem vj_s (j : Nat) : vj j = ratR.mul (cN ratR 16) (vj (j + 1)) := by
  have c : cN ratR 16 = sq (sq (ratR.add ratR.one ratR.one)) := by
    show cN ratR (db (db (db (db 1)))) = _
    rw [c_db, c_db, c_db, c_db, c1]
    unfold sq
    lib_ring
  have e : ratR.mul (sq (sq (ratR.add ratR.one ratR.one))) (sq (sq (ratR.mul (hp j) hf2))) = ratR.mul (sq (sq (ratR.mul (ratR.add ratR.one ratR.one) hf2))) (vj j) := by
    unfold vj
    generalize hp j = y
    generalize hf2 = z
    unfold sq
    lib_ring
  rw [c]
  refine Eq.symm (e.trans ?_)
  rw [hf_e]
  generalize vj j = x
  unfold sq
  lib_ring

theorem vj_n (j : Nat) : ratR.mul (vj j) (N4 (n2 j)) = ratR.one := by
  have e : ratR.mul (vj j) (N4 (n2 j)) = sq (sq (ratR.mul (cN ratR (n2 j)) (hp j))) := by
    unfold vj N4
    generalize hp j = y
    generalize cN ratR (n2 j) = x
    unfold sq
    lib_ring
  rw [e, hp_e]
  unfold sq
  lib_ring

/-- 4^j x0 -/
theorem xx_e (x0 : Nat) : ∀ j, cN ratR (xx x0 j) = ratR.mul (sq (cN ratR (n2 j))) (cN ratR x0)
  | 0 => by
    show cN ratR x0 = ratR.mul (sq (cN ratR 1)) (cN ratR x0)
    rw [c1]
    generalize cN ratR x0 = x
    unfold sq
    lib_ring
  | j + 1 => by
    show cN ratR (db (db (xx x0 j))) = ratR.mul (sq (cN ratR (db (n2 j)))) (cN ratR x0)
    rw [c_db, c_db, c_db, xx_e x0 j]
    generalize cN ratR x0 = x
    generalize cN ratR (n2 j) = y
    unfold sq
    lib_ring

section
variable (l J : Nat) (hL : ∃ m, l + 1 = m * n2 J) (x0 : Nat) (h16 : ∃ i, x0 = 16 + i) (t : Q) (ht : ratR.mul (cN ratR x0) t = ratR.one)
  (f : B4 → Q) (hf : Pr4 l f) (f0 : ∀ b, ratO.le ratR.zero (f b)) (f1 : I4 (l + 1) f = ratR.one)

/-- **the averages** -/
def it (l : Nat) (t : Q) (f : B4 → Q) : Nat → B4 → Q
  | 0 => f
  | n + 1 => Sv U4 (D4 l) 4 t (it l t f n)
/-- the sum of the squares -/
def us (l : Nat) (t : Q) (f : B4 → Q) (n : Nat) : Q := I4 (l + 1) (fun b => sq (it l t f n b))

include h16 in
theorem x0_p : Pos ratR ratO (cN ratR x0) := by
  obtain ⟨i, e⟩ := h16
  have a : cN ratR x0 = ratR.add (cN ratR 16) (cN ratR i) := by
    rw [e]
    exact SU2Char.cN_add ratR 16 i
  rw [a]
  exact LimLe.pos_add _ _ (ScaleSys.cn_p 15) (cn_0 i)

include h16 ht in
theorem t_0 : ratO.le ratR.zero t := B2Box.nn_cancel ratR ratO _ _ (x0_p x0 h16) (by
  rw [ht]
  exact LimLe.one_pos.1)

include h16 ht in
/-- 16 t ≤ 1 -/
theorem t_1 : ratO.le (ratR.mul (cN ratR 16) t) ratR.one := by
  obtain ⟨i, e⟩ := h16
  have a : cN ratR x0 = ratR.add (cN ratR 16) (cN ratR i) := by
    rw [e]
    exact SU2Char.cN_add ratR 16 i
  refine of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ (cn_0 i) (t_0 x0 ⟨i, e⟩ t ht)) ?_
  rw [← ht, a]
  generalize cN ratR 16 = x
  generalize cN ratR i = y
  lib_ring

theorem c44 : ratR.mul (cN ratR 4) (cN ratR 4) = cN ratR 16 := by
  have a : cN ratR 4 = ratR.mul (ratR.add ratR.one ratR.one) (ratR.add ratR.one ratR.one) := by
    show cN ratR (db (db 1)) = _
    rw [c_db, c_db, c1]
    lib_ring
  have b : cN ratR 16 = ratR.add (ratR.add (cN ratR 4) (cN ratR 4)) (ratR.add (cN ratR 4) (cN ratR 4)) := by
    show cN ratR (db (db 4)) = _
    rw [c_db, c_db]
  rw [b, a]
  lib_ring

include h16 ht in
theorem t_2 : ratO.le (ratR.mul t (ratR.add (cN ratR 4) (cN ratR 4))) ratR.one := by
  have b : cN ratR 16 = ratR.add (ratR.add (cN ratR 4) (cN ratR 4)) (ratR.add (cN ratR 4) (cN ratR 4)) := by
    show cN ratR (db (db 4)) = _
    rw [c_db, c_db]
  have a := t_1 x0 h16 t ht
  rw [b] at a
  refine ratO.le_trans _ _ _ (of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ (t_0 x0 h16 t ht) (nn_add ratR ratO _ _ (cn_0 4) (cn_0 4))) ?_) a
  generalize cN ratR 4 = x
  lib_ring

include hf in
theorem it_p : ∀ n, Pr4 l (it l t f n)
  | 0 => hf
  | n + 1 => pr_S _ _ _ _ _ 4 (c4 l) (cg4 l) t _ (it_p n)

include hf f0 h16 ht in
theorem it_0 : ∀ n b, ratO.le ratR.zero (it l t f n b)
  | 0, b => f0 b
  | n + 1, b => pos _ _ _ _ _ 4 (c4 l) t (t_0 x0 h16 t ht) (t_2 x0 h16 t ht) _ (it_p l t f hf n) (it_0 n) b

include hf f1 in
theorem it_1 : ∀ n, I4 (l + 1) (it l t f n) = ratR.one
  | 0 => f1
  | n + 1 => (mass _ _ _ _ _ 4 (c4 l) (cg4 l) t _ (it_p l t f hf n)).trans (it_1 n)

include hf h16 ht in
/-- one step -/
theorem fall (n : Nat) : ratO.le (ratR.add (us l t f (n + 1)) (ratR.mul t (E4 (l + 1) (it l t f n)))) (us l t f n) :=
  drop _ _ _ _ _ 4 (c4 l) (cg4 l) t (t_0 x0 h16 t ht) (by
    rw [c44]
    exact t_1 x0 h16 t ht) _ (it_p l t f hf n)

include hf h16 ht in
theorem us_m (n : Nat) : ratO.le (us l t f (n + 1)) (us l t f n) := by
  refine ratO.le_trans _ _ _ ?_ (fall l x0 h16 t ht f hf n)
  refine of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ (t_0 x0 h16 t ht) (e_0 _ _ _ _ _ 4 (c4 l) (cg4 l) (it l t f n))) ?_
  lib_ring

include hf f0 f1 h16 ht in
/-- **the inequality at the scale j** -/
theorem ineq (j : Nat) (hj : ∃ m, l + 1 = m * n2 j) (n : Nat) :
    ratO.le (us l t f n) (ratR.add (ratR.mul (cN ratR (xx x0 j)) (ratR.add (us l t f n) (ratR.neg (us l t f (n + 1))))) (vj j)) := by
  obtain ⟨m, e⟩ := hj
  have a := t4 (n2 j) m (it l t f n) (it_0 l x0 h16 t ht f hf f0 n)
  rw [← e, it_1 l t f hf f1 n] at a
  have b := fall l x0 h16 t ht f hf n
  have X0 : ratO.le ratR.zero (ratR.mul (sq (cN ratR (n2 j))) (cN ratR x0)) := ratO.mul_nonneg _ _ (sq0 _) (cn_0 _)
  have k := nn_add ratR ratO _ _ (ratO.mul_nonneg _ _ (vj_0 j) (to_sub ratR ratO _ _ a)) (ratO.mul_nonneg _ _ X0 (to_sub ratR ratO _ _ b))
  rw [xx_e]
  refine of_cert ratR ratO _ _ _ k ?_
  have hN := vj_n j
  change _ = ratR.add (ratR.mul (vj j) (ratR.add _ (ratR.neg (ratR.mul (N4 (n2 j)) (us l t f n))))) _
  generalize us l t f n = u
  generalize us l t f (n + 1) = u'
  generalize E4 (l + 1) (it l t f n) = E
  generalize vj j = v at hN ⊢
  generalize N4 (n2 j) = N at hN ⊢
  generalize sq (cN ratR (n2 j)) = s
  generalize cN ratR x0 = x at ht ⊢
  have o : sq ratR.one = ratR.one := by
    unfold sq
    lib_ring
  rw [o]
  have g : ratR.add (ratR.mul v (ratR.add (ratR.add ratR.one (ratR.mul (ratR.mul s N) E)) (ratR.neg (ratR.mul N u)))) (ratR.mul (ratR.mul s x) (ratR.add u (ratR.neg (ratR.add u' (ratR.mul t E))))) =
      ratR.add (ratR.add v (ratR.add (ratR.mul (ratR.mul v N) (ratR.mul s E)) (ratR.neg (ratR.mul (ratR.mul v N) u)))) (ratR.add (ratR.mul (ratR.mul s x) (ratR.add u (ratR.neg u'))) (ratR.neg (ratR.mul (ratR.mul x t) (ratR.mul s E)))) := by lib_ring
  rw [g, hN, ht]
  lib_ring

include hL hf f0 f1 h16 ht in
/-- **the decay of the free averages** -/
theorem decay (j : Nat) (hj : ∃ i, J = j + i) (k : Nat) : ratO.le (us l t f (Nn x0 j + k)) (ratR.add (vj j) (vj j)) := by
  have D : ∀ i, i ≤ j → ∃ m, l + 1 = m * n2 i := fun i hi => by
    obtain ⟨m, e⟩ := hL
    obtain ⟨a, ea⟩ := hj
    obtain ⟨b, eb⟩ := BasePlain.le_ex i j hi
    obtain ⟨c, ec⟩ := dvd i (b + a)
    refine ⟨m * c, ?_⟩
    rw [e, ea, eb, Nat.add_assoc, ec]
    generalize n2 i = x
    lib_nat
  refine NashSeq.dec (us l t f) (us_m l x0 h16 t ht f hf) x0 vj vj_0 vj_s (x0_p x0 h16) ?_ j (fun i hi n => ineq l x0 h16 t ht f hf f0 f1 i (D i hi) n) k
  have a := (c4 l).s.sq f f0
  rw [f1] at a
  have o : sq ratR.one = ratR.one := by
    unfold sq
    lib_ring
  have v0 : vj 0 = ratR.one := by
    show sq (sq ratR.one) = ratR.one
    rw [o, o]
  rw [o] at a
  rw [v0]
  exact ratO.le_trans _ _ _ a (of_cert ratR ratO _ _ _ LimLe.one_pos.1 (by lib_ring))
end

/-- **the number of steps** -/
theorem time (x0 j : Nat) : Nn x0 j ≤ db (t5 (xx x0 j)) := NashSeq.nn_le x0 j

end FreeDec
#print axioms FreeDec.dvd
#print axioms FreeDec.two_p
#print axioms FreeDec.hf_e
#print axioms FreeDec.hp_0
#print axioms FreeDec.c1
#print axioms FreeDec.hp_e
#print axioms FreeDec.vj_0
#print axioms FreeDec.vj_s
#print axioms FreeDec.vj_n
#print axioms FreeDec.xx_e
#print axioms FreeDec.x0_p
#print axioms FreeDec.t_0
#print axioms FreeDec.t_1
#print axioms FreeDec.c44
#print axioms FreeDec.t_2
#print axioms FreeDec.it_p
#print axioms FreeDec.it_0
#print axioms FreeDec.it_1
#print axioms FreeDec.fall
#print axioms FreeDec.us_m
#print axioms FreeDec.ineq
#print axioms FreeDec.decay
#print axioms FreeDec.time
