/-
  hodge/ProdOntoF.lean — HODGE goal HC-T1d-2c-7d (the onto clause of the product triangulation in the form of
  IsTriang 3 [segQ]): every point z of the Segre quadric (PtX 3 [segQ] z) makes angle at most e with a value of the
  product map at a simplex of prodK, for every e > 0 (onto_pt).
    pq          componentwise equality of pairs of rationals
    g_one_mul, g_mul_one   1 x = x = x 1 in the Gaussian rationals
    quad_core, quad_val    |segQ(z)|^2 = |z2 z1 - z0 z3|^2 at each index
    len4        a list of length 4 has four entries
    eighth      e = 8 q with q > 0
    onto_pt
  Lean 4 core plus hodge/ProdOntoE, hodge/OctOntoA. Proofs by hand.
-/
import hodge.ProdOntoE
import hodge.OctOntoA

namespace ProdOntoF
open Open.HodgeF LibRat Open.RQ LibRing P1Oct P1OctMap StairC StairGrp StairWt ProdOct ProdMap SegreP ProdHit

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

theorem pq (a b c d : Q) (h1 : a = c) (h2 : b = d) : (a, b) = (c, d) := by
  rw [h1, h2]

/-- 1 x = x. -/
theorem g_one_mul (x : GQ) : gmul gone x = x := by
  show (A (M ratR.one x.1) (N (M ratR.zero x.2)), A (M ratR.one x.2) (M ratR.zero x.1)) = (x.1, x.2)
  exact pq _ _ _ _ (by lib_ring) (by lib_ring)

/-- x 1 = x. -/
theorem g_mul_one (x : GQ) : gmul x gone = x := by
  show (A (M x.1 ratR.one) (N (M x.2 ratR.zero)), A (M x.1 ratR.zero) (M x.2 ratR.one)) = (x.1, x.2)
  exact pq _ _ _ _ (by lib_ring) (by lib_ring)

/-- The core of the quadric value. -/
theorem quad_core (u v : GQ) :
    gnorm2 (gsub (gadd (gadd gzero u) (gmul (gneg gone) v)) gzero) = gnorm2 (gsub (gsub v u) gzero) := by
  show A (M (A (A (A ratR.zero u.1) (A (M (N ratR.one) v.1) (N (M (N ratR.zero) v.2)))) (N ratR.zero))
          (A (A (A ratR.zero u.1) (A (M (N ratR.one) v.1) (N (M (N ratR.zero) v.2)))) (N ratR.zero)))
        (M (A (A (A ratR.zero u.2) (A (M (N ratR.one) v.2) (M (N ratR.zero) v.1))) (N ratR.zero))
          (A (A (A ratR.zero u.2) (A (M (N ratR.one) v.2) (M (N ratR.zero) v.1))) (N ratR.zero)))
      = A (M (A (A v.1 (N u.1)) (N ratR.zero)) (A (A v.1 (N u.1)) (N ratR.zero)))
          (M (A (A v.2 (N u.2)) (N ratR.zero)) (A (A v.2 (N u.2)) (N ratR.zero)))
  lib_ring

/-- **|segQ(z)|^2 = |z2 z1 - z0 z3|^2 at each index.** -/
theorem quad_val (z0 z1 z2 z3 : CR) (n : Nat) :
    gnorm2 (gsub (evalC segQ [z0, z1, z2, z3] n) gzero)
      = gnorm2 (gsub (gsub (gmul (z2 n) (z1 n)) (gmul (z0 n) (z3 n))) gzero) := by
  show gnorm2 (gsub (gadd (gadd gzero (gmul gone (gmul (gmul gone (z0 n)) (gmul gone (gmul gone
      (gmul (gmul gone (z3 n)) gone)))))) (gmul (gneg gone) (gmul gone (gmul (gmul gone (z1 n))
      (gmul (gmul gone (z2 n)) (gmul gone gone)))))) gzero) = _
  repeat rw [g_one_mul]
  repeat rw [g_mul_one]
  rw [quad_core, ProdOntoC.gm_comm (z1 n) (z2 n)]

/-- A list of length 4 has four entries. -/
theorem len4 {α : Type} : ∀ (z : List α), z.length = 3 + 1 → ∃ a b c d, z = [a, b, c, d]
  | [], h => Nat.noConfusion h
  | [_], h => Nat.noConfusion (Nat.succ.inj h)
  | [_, _], h => Nat.noConfusion (Nat.succ.inj (Nat.succ.inj h))
  | [_, _, _], h => Nat.noConfusion (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj h)))
  | [a, b, c, d], _ => ⟨a, b, c, d, rfl⟩
  | _ :: _ :: _ :: _ :: _ :: _, h => Nat.noConfusion (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj h))))

/-- **e = 8 q with q > 0.** -/
theorem eighth (e : Q) (he : PosQ e) :
    ∃ q, PosQ q ∧ M (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (addQ q q) = e := by
  obtain ⟨q1, h1, e1⟩ := OctOntoA.half_ex e he
  obtain ⟨q2, h2, e2⟩ := OctOntoA.half_ex q1 h1
  obtain ⟨q3, h3, e3⟩ := OctOntoA.half_ex q2 h2
  refine ⟨q3, h3, ?_⟩
  rw [← e1, ← e2, ← e3]
  show M (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A q3 q3)
    = M (A ratR.one ratR.one) (M (A ratR.one ratR.one) (M (A ratR.one ratR.one) q3))
  lib_ring

/-- **The onto clause of the product triangulation, IsTriang form.** -/
theorem onto_pt (z : CVec) (hz : PtX 3 [segQ] z) (e : Q) (he : PosQ e) :
    ∃ (cc : Simp) (u : List Q), cc ∈ prodK ∧ allNN u ∧ ratPos.nn (A ratR.one (N (sumL u))) ∧
      AngleLe z (prodSig cc u) e := by
  obtain ⟨hl, hc, hnz, hf⟩ := hz
  obtain ⟨z0, z1, z2, z3, rfl⟩ := len4 z hl
  have c0 := hc z0 (List.Mem.head _)
  have c1 := hc z1 (List.Mem.tail _ (List.Mem.head _))
  have c2 := hc z2 (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
  have c3 := hc z3 (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))
  have hseg := hf segQ (List.Mem.head _)
  have hq : EqC (fun n => gsub (gmul (z2 n) (z1 n)) (gmul (z0 n) (z3 n))) zeroC := fun η hη => by
    obtain ⟨N1, h1⟩ := hseg η hη
    refine ⟨N1, fun n hn => ?_⟩
    have g := h1 n hn
    show leQ (gnorm2 (gsub (gsub (gmul (z2 n) (z1 n)) (gmul (z0 n) (z3 n))) gzero)) _
    rw [← quad_val z0 z1 z2 z3 n]
    exact g
  obtain ⟨q, hq0, eq8⟩ := eighth e he
  obtain ⟨cc, u, hcc, hnn, hsum, hang⟩ := ProdOntoE.onto_all z0 z1 z2 z3 c0 c1 c2 c3 hnz hq q hq0
  rw [eq8] at hang
  exact ⟨cc, u, hcc, hnn, hsum, hang⟩

end ProdOntoF

#print axioms ProdOntoF.pq
#print axioms ProdOntoF.g_one_mul
#print axioms ProdOntoF.g_mul_one
#print axioms ProdOntoF.quad_core
#print axioms ProdOntoF.quad_val
#print axioms ProdOntoF.len4
#print axioms ProdOntoF.eighth
#print axioms ProdOntoF.onto_pt
