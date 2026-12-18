/-
  hodge/UpLoL1.lean — HODGE goal HC-T1c-f2c (xv) (upper/lower pairs, the l1 inequality): for q = (a, b) with
  |a| + |b| <= 1 and q' = (c, d) with m = |c| + |d|, s2 = c^2 + d^2, dot = a c + b d and cr = b c - a d,
    m dot <= s2 + m |cr|.
  Proof: m dot = s2 (sc a + sd b) + cr (sc d - sd c) with sc, sd the signs of c, d (hodge/UpLoDec), and each piece is
  bounded by its absolute value; written as a sum of five nonnegative terms in each of the four sign cases.
  Consequence (with hodge/UpLoDec.re_split): the real part of the wedge is at least 2 (1 - m) - 2 m |cr|.
    l1_dot     the statement
  Lean 4 core plus hodge/UpLoDec, hodge/LoClamp, hodge/LoPolar. Proofs by hand.
-/
import hodge.UpLoDec
import hodge.LoClamp
import hodge.LoPolar

namespace UpLoL1
open Open.HodgeF LibRat Open.RQ LibRing LoClamp QAbs

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

/-- **m dot <= s2 + m |cr|.** -/
theorem l1_dot (a b c d : Q) (hq : ratPos.nn (A ratR.one (N (A (absQ a) (absQ b))))) :
    ratPos.nn (A (A (A (M c c) (M d d)) (M (A (absQ c) (absQ d)) (absQ (A (M b c) (N (M a d))))))
      (N (M (A (absQ c) (absQ d)) (A (M a c) (M b d))))) := by
  have ha := abs_ge a
  have hb := abs_ge b
  have hk := abs_ge (A (M b c) (N (M a d)))
  have hs2 : ratPos.nn (A (M c c) (M d d)) := ratPos.nn_add _ _ (ratPos.nn_sq c) (ratPos.nn_sq d)
  have hcc := abs_cases c
  have hdd := abs_cases d
  generalize hs2e : A (M c c) (M d d) = s2 at hs2 ⊢
  generalize hdote : A (M a c) (M b d) = dot
  generalize hcre : A (M b c) (N (M a d)) = cr at hk ⊢
  generalize absQ a = pa at ha hq
  generalize absQ b = pb at hb hq
  generalize absQ cr = pk at hk ⊢
  have hq' : ratPos.nn (A (A ratR.one (N pa)) (N pb)) := LoPolar.nn_eq _ _ (by lib_ring) hq
  clear hq
  match hcc, hdd with
  | Or.inl hc, Or.inl hd =>
    rw [hc.1, hd.1]
    have e : A (A s2 (M (A c d) pk)) (N (M (A c d) dot))
        = A (A (A (A (M s2 (A (A ratR.one (N pa)) (N pb))) (M s2 (A pa (N a)))) (M s2 (A pb (N b)))) (M d (A pk (N cr)))) (M c (A pk cr)) := by
      subst hs2e hdote hcre
      lib_ring
    rw [e]
    exact ratPos.nn_add _ _ (ratPos.nn_add _ _ (ratPos.nn_add _ _ (ratPos.nn_add _ _ (ratPos.nn_mul _ _ hs2 hq') (ratPos.nn_mul _ _ hs2 ha.1)) (ratPos.nn_mul _ _ hs2 hb.1)) (ratPos.nn_mul _ _ hd.2 hk.1)) (ratPos.nn_mul _ _ hc.2 hk.2)
  | Or.inl hc, Or.inr hd =>
    rw [hc.1, hd.1]
    have e : A (A s2 (M (A c (N d)) pk)) (N (M (A c (N d)) dot))
        = A (A (A (A (M s2 (A (A ratR.one (N pa)) (N pb))) (M s2 (A pa (N a)))) (M s2 (A pb b))) (M (N d) (A pk cr))) (M c (A pk (N cr))) := by
      subst hs2e hdote hcre
      lib_ring
    rw [e]
    exact ratPos.nn_add _ _ (ratPos.nn_add _ _ (ratPos.nn_add _ _ (ratPos.nn_add _ _ (ratPos.nn_mul _ _ hs2 hq') (ratPos.nn_mul _ _ hs2 ha.1)) (ratPos.nn_mul _ _ hs2 hb.2)) (ratPos.nn_mul _ _ hd.2 hk.2)) (ratPos.nn_mul _ _ hc.2 hk.1)
  | Or.inr hc, Or.inl hd =>
    rw [hc.1, hd.1]
    have e : A (A s2 (M (A (N c) d) pk)) (N (M (A (N c) d) dot))
        = A (A (A (A (M s2 (A (A ratR.one (N pa)) (N pb))) (M s2 (A pa a))) (M s2 (A pb (N b)))) (M d (A pk cr))) (M (N c) (A pk (N cr))) := by
      subst hs2e hdote hcre
      lib_ring
    rw [e]
    exact ratPos.nn_add _ _ (ratPos.nn_add _ _ (ratPos.nn_add _ _ (ratPos.nn_add _ _ (ratPos.nn_mul _ _ hs2 hq') (ratPos.nn_mul _ _ hs2 ha.2)) (ratPos.nn_mul _ _ hs2 hb.1)) (ratPos.nn_mul _ _ hd.2 hk.2)) (ratPos.nn_mul _ _ hc.2 hk.1)
  | Or.inr hc, Or.inr hd =>
    rw [hc.1, hd.1]
    have e : A (A s2 (M (A (N c) (N d)) pk)) (N (M (A (N c) (N d)) dot))
        = A (A (A (A (M s2 (A (A ratR.one (N pa)) (N pb))) (M s2 (A pa a))) (M s2 (A pb b))) (M (N d) (A pk (N cr)))) (M (N c) (A pk cr)) := by
      subst hs2e hdote hcre
      lib_ring
    rw [e]
    exact ratPos.nn_add _ _ (ratPos.nn_add _ _ (ratPos.nn_add _ _ (ratPos.nn_add _ _ (ratPos.nn_mul _ _ hs2 hq') (ratPos.nn_mul _ _ hs2 ha.2)) (ratPos.nn_mul _ _ hs2 hb.2)) (ratPos.nn_mul _ _ hd.2 hk.1)) (ratPos.nn_mul _ _ hc.2 hk.2)

end UpLoL1

#print axioms UpLoL1.l1_dot
