/-
  hodge/LoLoA.lean — HODGE goal HC-T1c-f2c (xiii) (uniform injectivity, lower/lower, at one index): on the 9
  simplices of hodge/P1Oct through the south pole 5 (4 triangles, 4 edges, the vertex) the point of |K| is
  Fv5 (qOf s t) (hodge/KPtLo) and |qOf s t|_1 = mOf s t in [0, 1] (hodge/LoL1). If the lower lines of two such
  points are within angle f and D^2 >= 68 f, the points of |K| are within 4D (hodge/LoPair.lo_pair, then
  hodge/LoClose.lo_close).
    loS          the 9 lower simplices
    kl_5_val, kl_5   the vertex 5
    lo_data      kPoint = Fv5 q, |q|_1 = m, 0 <= m <= 1 on every lower simplex
    lo_lo        the statement
  Lean 4 core plus hodge/LoPair, hodge/LoClose, hodge/LoL1, hodge/UpUpA. Proofs by hand.
-/
import hodge.LoPair
import hodge.LoClose
import hodge.LoL1
import hodge.UpUpA

namespace LoLoA
open Open.HodgeF LibRat Open.RQ P1Oct P1OctMap P1OctBox QBle LibRing QAbs KPtUp KPtLo

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg
local notation "T2" => A ratR.one ratR.one

/-- The 9 simplices through the south pole 5 that are not equatorial. -/
def loS : List Simp := [[0, 1, 5], [1, 2, 5], [2, 3, 5], [0, 3, 5], [0, 5], [1, 5], [2, 5], [3, 5], [5]]

theorem kl_5_val : kPoint 6 [5] [] = [ratR.zero, ratR.zero, ratR.zero, ratR.zero, ratR.zero, (A ratR.one (N ratR.zero))] := rfl

theorem kl_5 : kPoint 6 [5] [] = Fv5 (qOf [5] []) := by
  have p0 : pp (qOf [5] []).1 = ratR.zero :=
    pp_zero _ _ (by show ratR.zero = (N ratR.zero); lib_ring) nn_z
  have p1 : pp (qOf [5] []).2 = ratR.zero :=
    pp_zero _ _ (by show ratR.zero = (N ratR.zero); lib_ring) nn_z
  have p2 : pp (N (qOf [5] []).1) = ratR.zero :=
    pp_zero _ _ (by show (N ratR.zero) = (N ratR.zero); lib_ring) nn_z
  have p3 : pp (N (qOf [5] []).2) = ratR.zero :=
    pp_zero _ _ (by show (N ratR.zero) = (N ratR.zero); lib_ring) nn_z
  show kPoint 6 [5] [] = fv5 (pp (qOf [5] []).1) (pp (qOf [5] []).2) (pp (N (qOf [5] []).1)) (pp (N (qOf [5] []).2))
  rw [kl_5_val, p0, p1, p2, p3]
  exact list6 _ _ _ _ _ _ _ _ _ _ _ _ (by first | rfl | lib_ring) (by first | rfl | lib_ring) (by first | rfl | lib_ring) (by first | rfl | lib_ring) (by first | rfl | lib_ring) (by first | rfl | lib_ring)

/-- **On every lower simplex**: kPoint = Fv5 q, |q|_1 = m and 0 <= m <= 1. -/
theorem lo_data (s : Simp) (hs0 : s ∈ loS) (t : List Q) (ht : InSimplex (s.length - 1) t) :
    kPoint 6 s t = Fv5 (qOf s t) ∧ (A (absQ (qOf s t).1) (absQ (qOf s t).2) = mOf s t ∧
      ratPos.nn (mOf s t) ∧ ratPos.nn (A ratR.one (N (mOf s t)))) := by
  have hs : s ∈ [[0, 1, 5], [1, 2, 5], [2, 3, 5], [0, 3, 5], [0, 5], [1, 5], [2, 5], [3, 5], [5]] := hs0
  cases hs with
  | head =>
    obtain ⟨a, b, e⟩ := UpUpA.len2 t ht.1
    subst e
    exact ⟨KPtLo.kl_015 a b (UpUpA.nnq ht a (List.Mem.head _)) (QLe.nn_sub_of_le ht.2.2),
      LoL1.l1_015 a b (UpUpA.nnq ht a (List.Mem.head _)) (UpUpA.nnq ht b (List.Mem.tail _ (List.Mem.head _)))
        (QLe.nn_sub_of_le ht.2.2)⟩
  | tail _ hs =>
    cases hs with
    | head =>
      obtain ⟨a, b, e⟩ := UpUpA.len2 t ht.1
      subst e
      exact ⟨KPtLo.kl_125 a b (UpUpA.nnq ht a (List.Mem.head _)) (QLe.nn_sub_of_le ht.2.2),
        LoL1.l1_125 a b (UpUpA.nnq ht a (List.Mem.head _)) (UpUpA.nnq ht b (List.Mem.tail _ (List.Mem.head _)))
          (QLe.nn_sub_of_le ht.2.2)⟩
    | tail _ hs =>
      cases hs with
      | head =>
        obtain ⟨a, b, e⟩ := UpUpA.len2 t ht.1
        subst e
        exact ⟨KPtLo.kl_235 a b (UpUpA.nnq ht a (List.Mem.head _)) (QLe.nn_sub_of_le ht.2.2),
          LoL1.l1_235 a b (UpUpA.nnq ht a (List.Mem.head _)) (UpUpA.nnq ht b (List.Mem.tail _ (List.Mem.head _)))
            (QLe.nn_sub_of_le ht.2.2)⟩
      | tail _ hs =>
        cases hs with
        | head =>
          obtain ⟨a, b, e⟩ := UpUpA.len2 t ht.1
          subst e
          exact ⟨KPtLo.kl_035 a b (UpUpA.nnq ht a (List.Mem.head _)) (QLe.nn_sub_of_le ht.2.2),
            LoL1.l1_035 a b (UpUpA.nnq ht a (List.Mem.head _)) (UpUpA.nnq ht b (List.Mem.tail _ (List.Mem.head _)))
              (QLe.nn_sub_of_le ht.2.2)⟩
        | tail _ hs =>
          cases hs with
          | head =>
            obtain ⟨a, e⟩ := UpUpA.len1 t ht.1
            subst e
            exact ⟨KPtLo.kl_05 a (QLe.nn_sub_of_le ht.2.2),
              LoL1.l1_05 a (UpUpA.nnq ht a (List.Mem.head _)) (QLe.nn_sub_of_le ht.2.2)⟩
          | tail _ hs =>
            cases hs with
            | head =>
              obtain ⟨a, e⟩ := UpUpA.len1 t ht.1
              subst e
              exact ⟨KPtLo.kl_15 a (QLe.nn_sub_of_le ht.2.2),
                LoL1.l1_15 a (UpUpA.nnq ht a (List.Mem.head _)) (QLe.nn_sub_of_le ht.2.2)⟩
            | tail _ hs =>
              cases hs with
              | head =>
                obtain ⟨a, e⟩ := UpUpA.len1 t ht.1
                subst e
                exact ⟨KPtLo.kl_25 a (QLe.nn_sub_of_le ht.2.2),
                  LoL1.l1_25 a (UpUpA.nnq ht a (List.Mem.head _)) (QLe.nn_sub_of_le ht.2.2)⟩
              | tail _ hs =>
                cases hs with
                | head =>
                  obtain ⟨a, e⟩ := UpUpA.len1 t ht.1
                  subst e
                  exact ⟨KPtLo.kl_35 a (QLe.nn_sub_of_le ht.2.2),
                    LoL1.l1_35 a (UpUpA.nnq ht a (List.Mem.head _)) (QLe.nn_sub_of_le ht.2.2)⟩
                | tail _ hs =>
                  cases hs with
                  | head =>
                    have e := UpUpA.len0 t ht.1
                    subst e
                    exact ⟨kl_5, LoL1.l1_5⟩
                  | tail _ hs => nomatch hs

/-- **Lower/lower injectivity at one index**: lower lines within angle f and D^2 >= 68 f give points of |K|
within 4D. -/
theorem lo_lo (s s' : Simp) (hs : s ∈ loS) (hs' : s' ∈ loS) (t t' : List Q)
    (ht : InSimplex (s.length - 1) t) (ht' : InSimplex (s'.length - 1) t') (f D : Q) (hf : ratPos.nn f)
    (hD : ratPos.nn D) (hDf : ratPos.nn (A (M D D) (N (M (A (A (A (A (A (A T2 T2) (A T2 T2)) (A (A T2 T2) (A T2 T2))) (A (A (A T2 T2) (A T2 T2)) (A (A T2 T2) (A T2 T2)))) T2) (A (A (A (A (A T2 T2) (A T2 T2)) (A (A T2 T2) (A T2 T2))) (A (A (A T2 T2) (A T2 T2)) (A (A T2 T2) (A T2 T2)))) T2)) f))))
    (h : AngleLeN (loL (qOf s t) (mOf s t)) (loL (qOf s' t') (mOf s' t')) f) :
    CloseL (kPoint 6 s t) (kPoint 6 s' t') (A (A D D) (A D D)) := by
  obtain ⟨k1, l1, m0, m1⟩ := lo_data s hs t ht
  obtain ⟨k1', l1', m0', m1'⟩ := lo_data s' hs' t' ht'
  rw [k1, k1']
  have p := LoPair.lo_pair (qOf s t) (qOf s' t') (mOf s t) (mOf s' t') f hf m0 m1 m0' m1' l1 l1' h
  apply LoClose.lo_close (qOf s t) (qOf s' t') D hD
  generalize M (A (absQ (A (qOf s t).1 (N (qOf s' t').1))) (absQ (A (qOf s t).2 (N (qOf s' t').2))))
    (A (absQ (A (qOf s t).1 (N (qOf s' t').1))) (absQ (A (qOf s t).2 (N (qOf s' t').2)))) = dd at p ⊢
  generalize M (A (A (A (A (A (A T2 T2) (A T2 T2)) (A (A T2 T2) (A T2 T2))) (A (A (A T2 T2) (A T2 T2)) (A (A T2 T2) (A T2 T2)))) T2) (A (A (A (A (A T2 T2) (A T2 T2)) (A (A T2 T2) (A T2 T2))) (A (A (A T2 T2) (A T2 T2)) (A (A T2 T2) (A T2 T2)))) T2)) f = cf at p hDf
  exact LoPolar.nn_eq _ (A (A (M D D) (N cf)) (A cf (N dd))) (by lib_ring) (ratPos.nn_add _ _ hDf p)

end LoLoA

#print axioms LoLoA.loS
#print axioms LoLoA.kl_5_val
#print axioms LoLoA.kl_5
#print axioms LoLoA.lo_data
#print axioms LoLoA.lo_lo
