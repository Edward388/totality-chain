/-
  hodge/GProd.lean — HODGE goal HC-T3c-3b (the product estimate in Q(i), squared form): with |a - a'| <= u,
  |b| <= Y, |a'| <= X, |b - b'| <= v (all as squares, u, v, X, Y >= 0),
      |a b - a' b'| <= u Y + X v,
  from a b - a' b' = (a - a') b + a' (b - b'), |c d|^2 = |c|^2 |d|^2 and hodge/GTri.tri_sq.
    g_ext       equality of complex rationals by components
    gn_mul      |c d|^2 = |c|^2 |d|^2
    mul_bd      |c| <= u, |d| <= Y gives |c d| <= u Y
    split       a b - a' b' = (a - a') b + a' (b - b')
    prod_bd     the statement
  Lean 4 core plus hodge/GTri. Proofs by hand.
-/
import hodge.GTri

namespace GProd
open Open.HodgeF LibRat Open.RQ LibRing GTri

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

theorem g_ext : ∀ (p q : GQ), p.1 = q.1 → p.2 = q.2 → p = q
  | (_, _), (_, _), rfl, rfl => rfl

/-- **|c d|^2 = |c|^2 |d|^2.** -/
theorem gn_mul (c d : GQ) : gnorm2 (gmul c d) = M (gnorm2 c) (gnorm2 d) := by
  show A (M (A (M c.1 d.1) (N (M c.2 d.2))) (A (M c.1 d.1) (N (M c.2 d.2))))
      (M (A (M c.1 d.2) (M c.2 d.1)) (A (M c.1 d.2) (M c.2 d.1)))
    = M (A (M c.1 c.1) (M c.2 c.2)) (A (M d.1 d.1) (M d.2 d.2))
  lib_ring

/-- **|c| <= u and |d| <= Y give |c d| <= u Y.** -/
theorem mul_bd (c d : GQ) (u Y : Q) (hY : ratPos.nn Y)
    (hc : ratPos.nn (A (M u u) (N (gnorm2 c)))) (hd : ratPos.nn (A (M Y Y) (N (gnorm2 d)))) :
    ratPos.nn (A (M (M u Y) (M u Y)) (N (gnorm2 (gmul c d)))) := by
  rw [gn_mul]
  have hnc : ratPos.nn (gnorm2 c) := ratPos.nn_add _ _ (ratPos.nn_sq c.1) (ratPos.nn_sq c.2)
  have t := ratPos.nn_add _ _ (ratPos.nn_mul _ _ hc (ratPos.nn_mul _ _ hY hY)) (ratPos.nn_mul _ _ hnc hd)
  refine nn_eq _ _ ?_ t
  generalize gnorm2 c = P at t ⊢
  generalize gnorm2 d = R at t ⊢
  lib_ring

/-- **a b - a' b' = (a - a') b + a' (b - b').** -/
theorem split (a a' b b' : GQ) :
    gsub (gmul a b) (gmul a' b') = gadd (gmul (gsub a a') b) (gmul a' (gsub b b')) :=
  g_ext _ _
    (show A (A (M a.1 b.1) (N (M a.2 b.2))) (N (A (M a'.1 b'.1) (N (M a'.2 b'.2))))
        = A (A (M (A a.1 (N a'.1)) b.1) (N (M (A a.2 (N a'.2)) b.2)))
            (A (M a'.1 (A b.1 (N b'.1))) (N (M a'.2 (A b.2 (N b'.2))))) by lib_ring)
    (show A (A (M a.1 b.2) (M a.2 b.1)) (N (A (M a'.1 b'.2) (M a'.2 b'.1)))
        = A (A (M (A a.1 (N a'.1)) b.2) (M (A a.2 (N a'.2)) b.1))
            (A (M a'.1 (A b.2 (N b'.2))) (M a'.2 (A b.1 (N b'.1)))) by lib_ring)

/-- **|a b - a' b'| <= u Y + X v.** -/
theorem prod_bd (a a' b b' : GQ) (X Y u v : Q) (hX : ratPos.nn X) (hY : ratPos.nn Y) (hu : ratPos.nn u)
    (hv : ratPos.nn v)
    (haa : ratPos.nn (A (M u u) (N (gnorm2 (gsub a a'))))) (hb : ratPos.nn (A (M Y Y) (N (gnorm2 b))))
    (ha' : ratPos.nn (A (M X X) (N (gnorm2 a')))) (hbb : ratPos.nn (A (M v v) (N (gnorm2 (gsub b b'))))) :
    ratPos.nn (A (M (A (M u Y) (M X v)) (A (M u Y) (M X v))) (N (gnorm2 (gsub (gmul a b) (gmul a' b'))))) := by
  rw [split]
  exact tri_sq _ _ _ _ (ratPos.nn_mul _ _ hu hY) (ratPos.nn_mul _ _ hX hv)
    (mul_bd _ _ u Y hY haa hb) (mul_bd _ _ X v hv ha' hbb)

end GProd

#print axioms GProd.g_ext
#print axioms GProd.gn_mul
#print axioms GProd.mul_bd
#print axioms GProd.split
#print axioms GProd.prod_bd
