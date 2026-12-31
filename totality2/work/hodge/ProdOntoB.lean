/-
  hodge/ProdOntoB.lean — HODGE goal HC-T1d-2c-7c1 (the onto clause of the product triangulation, the bridge from the
  factors): for two simplices s1, s2 of the octahedral complex of P^1 and points t1, t2 of their parameter simplices,
  the Segre point of the two octahedral values is a value of the product map at some simplex of prodK
  (prod_hit), through the nine size cases of hodge/ProdHit.
    shape      a simplex of octK has 1, 2 or 3 vertices
    w0, w1, w2 a point of the parameter simplex of dimension 0, 1, 2 as an explicit list with its sign conditions
    prod_hit   s1, s2 in octK, InSimplex (s1.length - 1) t1, InSimplex (s2.length - 1) t2 give c in prodK and u
               (u >= 0, sum u <= 1, u.length = tl1.length + tl2.length) with prodSig c u = segre of the two values
  Lean 4 core plus hodge/ProdHit, hodge/OctOntoP, hodge/SimpUnit, hodge/QLe. Proofs by hand.
-/
import hodge.ProdHit
import hodge.OctOntoP
import hodge.SimpUnit
import hodge.QLe
import hodge.PpLip

namespace ProdOntoB
open Open.HodgeF LibRat Open.RQ LibRing P1Oct P1OctMap StairC StairGrp StairWt ProdOct ProdMap SegreP ProdHit

local notation "A" => ratR.add
local notation "N" => ratR.neg

/-- **A simplex of the octahedral complex has 1, 2 or 3 vertices.** -/
theorem shape (s : Simp) (h : s ∈ octK) :
    (∃ a, s = [a]) ∨ (∃ a b, s = [a, b]) ∨ (∃ a b c, s = [a, b, c]) :=
  match s, h with
  | _, (List.Mem.head _) => Or.inr (Or.inr ⟨0, 1, 4, rfl⟩)
  | _, (List.Mem.tail _ (List.Mem.head _)) => Or.inr (Or.inr ⟨1, 2, 4, rfl⟩)
  | _, (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) => Or.inr (Or.inr ⟨2, 3, 4, rfl⟩)
  | _, (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) => Or.inr (Or.inr ⟨0, 3, 4, rfl⟩)
  | _, (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) => Or.inr (Or.inr ⟨0, 1, 5, rfl⟩)
  | _, (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))) => Or.inr (Or.inr ⟨1, 2, 5, rfl⟩)
  | _, (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))) => Or.inr (Or.inr ⟨2, 3, 5, rfl⟩)
  | _, (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))) => Or.inr (Or.inr ⟨0, 3, 5, rfl⟩)
  | _, (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))) => Or.inr (Or.inl ⟨0, 1, rfl⟩)
  | _, (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))) => Or.inr (Or.inl ⟨1, 2, rfl⟩)
  | _, (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))) => Or.inr (Or.inl ⟨2, 3, rfl⟩)
  | _, (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))) => Or.inr (Or.inl ⟨0, 3, rfl⟩)
  | _, (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))) => Or.inr (Or.inl ⟨0, 4, rfl⟩)
  | _, (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))) => Or.inr (Or.inl ⟨1, 4, rfl⟩)
  | _, (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))) => Or.inr (Or.inl ⟨2, 4, rfl⟩)
  | _, (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))))) => Or.inr (Or.inl ⟨3, 4, rfl⟩)
  | _, (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))))) => Or.inr (Or.inl ⟨0, 5, rfl⟩)
  | _, (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))))))) => Or.inr (Or.inl ⟨1, 5, rfl⟩)
  | _, (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))))))) => Or.inr (Or.inl ⟨2, 5, rfl⟩)
  | _, (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))))))))) => Or.inr (Or.inl ⟨3, 5, rfl⟩)
  | _, (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))))))))) => Or.inl ⟨0, rfl⟩
  | _, (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))))))))))) => Or.inl ⟨1, rfl⟩
  | _, (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))))))))))) => Or.inl ⟨2, rfl⟩
  | _, (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))))))))))))) => Or.inl ⟨3, rfl⟩
  | _, (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))))))))))))) => Or.inl ⟨4, rfl⟩
  | _, (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))))))))))))))) => Or.inl ⟨5, rfl⟩
  | _, (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ h)))))))))))))))))))))))))) => nomatch h

/-- A point of the 0-simplex. -/
theorem w0 (t : List Q) (h : InSimplex 0 t) : t = [] :=
  match t, h with
  | [], _ => rfl
  | _ :: _, h => Nat.noConfusion h.1

/-- A point of the 1-simplex. -/
theorem w1 (t : List Q) (h : InSimplex 1 t) :
    ∃ a, t = [a] ∧ ratPos.nn a ∧ ratPos.nn (A ratR.one (N a)) :=
  match t, h with
  | [], h => Nat.noConfusion h.1
  | _ :: _ :: _, h => Nat.noConfusion (Nat.succ.inj h.1)
  | [a], h => ⟨a, rfl, SimpUnit.nn_of_nnq a (h.2.1 a (List.Mem.head _)),
      PpLip.nn_eq (show A ratR.one (N a) = A ratR.one (N (A ratR.zero a)) by lib_ring) (QLe.nn_sub_of_le h.2.2)⟩

/-- A point of the 2-simplex. -/
theorem w2 (t : List Q) (h : InSimplex 2 t) :
    ∃ a b, t = [a, b] ∧ ratPos.nn a ∧ ratPos.nn b ∧ ratPos.nn (A ratR.one (N (A a b))) :=
  match t, h with
  | [], h => Nat.noConfusion h.1
  | [_], h => Nat.noConfusion (Nat.succ.inj h.1)
  | _ :: _ :: _ :: _, h => Nat.noConfusion (Nat.succ.inj (Nat.succ.inj h.1))
  | [a, b], h => ⟨a, b, rfl, SimpUnit.nn_of_nnq a (h.2.1 a (List.Mem.head _)),
      SimpUnit.nn_of_nnq b (h.2.1 b (List.Mem.tail _ (List.Mem.head _))),
      PpLip.nn_eq (show A ratR.one (N (A a b)) = A ratR.one (N (A (A ratR.zero a) b)) by lib_ring) (QLe.nn_sub_of_le h.2.2)⟩

/-- **The Segre point of two octahedral values is a value of the product map.** -/
theorem prod_hit (s1 s2 : Simp) (tl1 tl2 : List Q) (h1 : s1 ∈ octK) (h2 : s2 ∈ octK)
    (i1 : InSimplex (s1.length - 1) tl1) (i2 : InSimplex (s2.length - 1) tl2) :
    ∃ (c : Simp) (u : List Q), c ∈ prodK ∧ u.length = tl1.length + tl2.length ∧ allNN u ∧
      ratPos.nn (A ratR.one (N (sumL u))) ∧
      prodSig c u = segre (hdC (sigMap s1 tl1)) (hdC (tlC (sigMap s1 tl1))) (hdC (sigMap s2 tl2)) (hdC (tlC (sigMap s2 tl2))) := by
  rcases shape s1 h1 with ⟨x0, e1⟩ | ⟨x0, x1, e1⟩ | ⟨x0, x1, x2, e1⟩ <;>
  rcases shape s2 h2 with ⟨y0, e2⟩ | ⟨y0, y1, e2⟩ | ⟨y0, y1, y2, e2⟩ <;> subst e1 <;> subst e2
  · -- sizes 1 and 1
    have f1 := w0 tl1 i1
    subst f1
    have f2 := w0 tl2 i2
    subst f2
    obtain ⟨c, u, hc, hl, hu, hs, he⟩ := hit_00 x0 y0  h1 h2 
    exact ⟨c, u, hc, hl, hu, hs, he⟩
  · -- sizes 1 and 2
    have f1 := w0 tl1 i1
    subst f1
    obtain ⟨s1, f2, hs1, hS⟩ := w1 _ i2
    subst f2
    obtain ⟨c, u, hc, hl, hu, hs, he⟩ := hit_01 x0 y0 y1 s1 h1 h2 hs1 hS
    exact ⟨c, u, hc, hl, hu, hs, he⟩
  · -- sizes 1 and 3
    have f1 := w0 tl1 i1
    subst f1
    obtain ⟨s1, s2, f2, hs1, hs2, hS⟩ := w2 _ i2
    subst f2
    obtain ⟨c, u, hc, hl, hu, hs, he⟩ := hit_02 x0 y0 y1 y2 s1 s2 h1 h2 hs1 hs2 hS
    exact ⟨c, u, hc, hl, hu, hs, he⟩
  · -- sizes 2 and 1
    obtain ⟨t1, f1, ht1, hT⟩ := w1 _ i1
    subst f1
    have f2 := w0 tl2 i2
    subst f2
    obtain ⟨c, u, hc, hl, hu, hs, he⟩ := hit_10 x0 x1 y0 t1 h1 h2 ht1 hT
    exact ⟨c, u, hc, hl, hu, hs, he⟩
  · -- sizes 2 and 2
    obtain ⟨t1, f1, ht1, hT⟩ := w1 _ i1
    subst f1
    obtain ⟨s1, f2, hs1, hS⟩ := w1 _ i2
    subst f2
    obtain ⟨c, u, hc, hl, hu, hs, he⟩ := hit_11 x0 x1 y0 y1 t1 s1 h1 h2 ht1 hT hs1 hS
    exact ⟨c, u, hc, hl, hu, hs, he⟩
  · -- sizes 2 and 3
    obtain ⟨t1, f1, ht1, hT⟩ := w1 _ i1
    subst f1
    obtain ⟨s1, s2, f2, hs1, hs2, hS⟩ := w2 _ i2
    subst f2
    obtain ⟨c, u, hc, hl, hu, hs, he⟩ := hit_12 x0 x1 y0 y1 y2 t1 s1 s2 h1 h2 ht1 hT hs1 hs2 hS
    exact ⟨c, u, hc, hl, hu, hs, he⟩
  · -- sizes 3 and 1
    obtain ⟨t1, t2, f1, ht1, ht2, hT⟩ := w2 _ i1
    subst f1
    have f2 := w0 tl2 i2
    subst f2
    obtain ⟨c, u, hc, hl, hu, hs, he⟩ := hit_20 x0 x1 x2 y0 t1 t2 h1 h2 ht1 ht2 hT
    exact ⟨c, u, hc, hl, hu, hs, he⟩
  · -- sizes 3 and 2
    obtain ⟨t1, t2, f1, ht1, ht2, hT⟩ := w2 _ i1
    subst f1
    obtain ⟨s1, f2, hs1, hS⟩ := w1 _ i2
    subst f2
    obtain ⟨c, u, hc, hl, hu, hs, he⟩ := hit_21 x0 x1 x2 y0 y1 t1 t2 s1 h1 h2 ht1 ht2 hT hs1 hS
    exact ⟨c, u, hc, hl, hu, hs, he⟩
  · -- sizes 3 and 3
    obtain ⟨t1, t2, f1, ht1, ht2, hT⟩ := w2 _ i1
    subst f1
    obtain ⟨s1, s2, f2, hs1, hs2, hS⟩ := w2 _ i2
    subst f2
    obtain ⟨c, u, hc, hl, hu, hs, he⟩ := hit_22 x0 x1 x2 y0 y1 y2 t1 t2 s1 s2 h1 h2 ht1 ht2 hT hs1 hs2 hS
    exact ⟨c, u, hc, hl, hu, hs, he⟩

end ProdOntoB

#print axioms ProdOntoB.shape
#print axioms ProdOntoB.w0
#print axioms ProdOntoB.w1
#print axioms ProdOntoB.w2
#print axioms ProdOntoB.prod_hit
