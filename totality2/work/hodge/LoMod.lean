/-
  hodge/LoMod.lean — HODGE goal HC-T1c-e4e (onto, lower case, modulus error, bracket branch): on the lower chart
  with c = |d|₁, c² ≤ 2, and a bisection bracket lo ≤ hi of the squared test (hodge/OctBisSq) inside [0, 1/c] ∩ [0, 1],
  the defect of the upper end point is bounded linearly by the width:
    0 ≤ fn(hi)² − U·fd(hi)² ≤ 32 (hi − lo).
  Steps: 2·fd(r) − 1 ≥ 0 (hodge/OctBis2.fd_lb and c² ≤ 2), fn(r) ≤ 1 and fd(r) ≤ 2 on [0, 1/c] ∩ [0, 1],
  so S = fn(hi)fd(lo) + fn(lo)fd(hi) ≤ 4 and c (lo + hi) ≤ 2; then hodge/OctBisSq.hi_close2 and
  4Y − X = 4(Y − X fd(lo)²) + X·H·(H + 2) with H = 2 fd(lo) − 1.
    cancel2, half_fd, fd_nn, fn_le, fd_le, prod_le, s_le, p_le, y_le, x_le, lo_mod
  Lean 4 core plus hodge/OctBis2, hodge/OctBisSq. Proofs by hand.
-/
import hodge.OctBis2
import hodge.OctBisSq

namespace LoMod
open Open.HodgeF LibRat Open.RQ P1OctBox Bisect QBle OctBis OctBis2 OctBisSq

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg
local notation "q2" => ratR.add ratR.one ratR.one

theorem one_nn : ratPos.nn ratR.one := ⟨1, rfl⟩

theorem q2_nn : ratPos.nn q2 := ratPos.nn_add _ _ one_nn one_nn

/-- 1/2. -/
def i2 : Q := normQ 1 2 (Nat.succ_le_succ (Nat.zero_le 1))

theorem inv2 : M q2 i2 = ratR.one := rfl

theorem i2_nn : ratPos.nn i2 := ⟨1, rfl⟩

theorem cancel2 (x : Q) (h : ratPos.nn (M q2 x)) : ratPos.nn x := by
  have e : x = M i2 (M q2 x) := by
    have e1 : M i2 (M q2 x) = M (M q2 i2) x := by
      generalize i2 = v
      lib_ring
    rw [e1, inv2]
    lib_ring
  rw [e]
  exact ratPos.nn_mul _ _ i2_nn h

/-- **The lower-chart denominator is at least 1/2**: 2·fd(r) − 1 ≥ 0 when c² ≤ 2. -/
theorem half_fd (c r : Q) (hc2 : ratPos.nn (A q2 (N (M c c)))) :
    ratPos.nn (A (M q2 (fd c r)) (N ratR.one)) := by
  apply cancel2
  have h := fd_lb c r
  have e : M q2 (A (M q2 (fd c r)) (N ratR.one))
      = A (A (M (M q2 q2) (fd c r)) (N (A (M q2 q2) (N (M c c))))) (A q2 (N (M c c))) := by
    generalize fd c r = F
    lib_ring
  rw [e]
  exact ratPos.nn_add _ _ h hc2

theorem fd_nn (c r : Q) (hc2 : ratPos.nn (A q2 (N (M c c)))) : ratPos.nn (fd c r) := by
  apply cancel2
  have e : M q2 (fd c r) = A (A (M q2 (fd c r)) (N ratR.one)) ratR.one := by
    generalize fd c r = F
    lib_ring
  rw [e]
  exact ratPos.nn_add _ _ (half_fd c r hc2) one_nn

theorem fn_nn (c r : Q) (hc : ratPos.nn c) : ratPos.nn (fn c r) :=
  ratPos.nn_mul _ _ hc (ratPos.nn_sq r)

/-- fn(r) ≤ 1 when c r ≤ 1, r ≤ 1. -/
theorem fn_le (c r : Q) (hc : ratPos.nn c) (hr : ratPos.nn r)
    (ha : ratPos.nn (A ratR.one (N (M c r)))) (hb : ratPos.nn (A ratR.one (N r))) :
    ratPos.nn (A ratR.one (N (fn c r))) := by
  have e : A ratR.one (N (fn c r)) = A (A ratR.one (N (M c r))) (M (M c r) (A ratR.one (N r))) := by
    show A ratR.one (N (M c (M r r))) = _
    lib_ring
  rw [e]
  exact ratPos.nn_add _ _ ha (ratPos.nn_mul _ _ (ratPos.nn_mul _ _ hc hr) hb)

/-- fd(r) ≤ 2 when 0 ≤ r ≤ 1. -/
theorem fd_le (c r : Q) (hc : ratPos.nn c) (hr : ratPos.nn r) (hb : ratPos.nn (A ratR.one (N r))) :
    ratPos.nn (A q2 (N (fd c r))) := by
  have e : A q2 (N (fd c r)) = A (M (A ratR.one (N r)) (A ratR.one r)) (M c r) := by
    show A q2 (N (A (A (M r r) ratR.one) (N (M c r)))) = _
    lib_ring
  rw [e]
  exact ratPos.nn_add _ _ (ratPos.nn_mul _ _ hb (ratPos.nn_add _ _ one_nn hr)) (ratPos.nn_mul _ _ hc hr)

/-- 0 ≤ a ≤ 1, 0 ≤ b ≤ 2 ⇒ a b ≤ 2. -/
theorem prod_le (a b : Q) (ha : ratPos.nn a) (ha1 : ratPos.nn (A ratR.one (N a)))
    (hb2 : ratPos.nn (A q2 (N b))) : ratPos.nn (A q2 (N (M a b))) := by
  have e : A q2 (N (M a b)) = A (M q2 (A ratR.one (N a))) (M a (A q2 (N b))) := by lib_ring
  rw [e]
  exact ratPos.nn_add _ _ (ratPos.nn_mul _ _ q2_nn ha1) (ratPos.nn_mul _ _ ha hb2)

/-- The facts at one end point. -/
structure EndOk (c r : Q) : Prop where
  r_nn : ratPos.nn r
  a_nn : ratPos.nn (A ratR.one (N (M c r)))
  b_nn : ratPos.nn (A ratR.one (N r))

theorem lo_ok (c lo hi : Q) (hc : ratPos.nn c) (hlo : ratPos.nn lo) (hw : ratPos.nn (A hi (N lo)))
    (hh : EndOk c hi) : EndOk c lo := by
  refine ⟨hlo, ?_, ?_⟩
  · have e : A ratR.one (N (M c lo)) = A (A ratR.one (N (M c hi))) (M c (A hi (N lo))) := by lib_ring
    rw [e]
    exact ratPos.nn_add _ _ hh.a_nn (ratPos.nn_mul _ _ hc hw)
  · have e : A ratR.one (N lo) = A (A ratR.one (N hi)) (A hi (N lo)) := by lib_ring
    rw [e]
    exact ratPos.nn_add _ _ hh.b_nn hw

/-- S = fn(hi)fd(lo) + fn(lo)fd(hi) ≤ 4. -/
theorem s_le (c lo hi : Q) (hc : ratPos.nn c)
    (el : EndOk c lo) (eh : EndOk c hi) :
    ratPos.nn (A (M q2 q2) (N (A (M (fn c hi) (fd c lo)) (M (fn c lo) (fd c hi))))) := by
  have p1 := prod_le (fn c hi) (fd c lo) (fn_nn c hi hc) (fn_le c hi hc eh.r_nn eh.a_nn eh.b_nn)
    (fd_le c lo hc el.r_nn el.b_nn)
  have p2 := prod_le (fn c lo) (fd c hi) (fn_nn c lo hc) (fn_le c lo hc el.r_nn el.a_nn el.b_nn)
    (fd_le c hi hc eh.r_nn eh.b_nn)
  have e : A (M q2 q2) (N (A (M (fn c hi) (fd c lo)) (M (fn c lo) (fd c hi))))
      = A (A q2 (N (M (fn c hi) (fd c lo)))) (A q2 (N (M (fn c lo) (fd c hi)))) := by
    generalize M (fn c hi) (fd c lo) = x
    generalize M (fn c lo) (fd c hi) = y
    lib_ring
  rw [e]
  exact ratPos.nn_add _ _ p1 p2

/-- c (lo + hi) ≤ 2. -/
theorem p_le (c lo hi : Q) (el : EndOk c lo) (eh : EndOk c hi) :
    ratPos.nn (A q2 (N (M c (A lo hi)))) := by
  have e : A q2 (N (M c (A lo hi))) = A (A ratR.one (N (M c lo))) (A ratR.one (N (M c hi))) := by lib_ring
  rw [e]
  exact ratPos.nn_add _ _ el.a_nn eh.a_nn

/-- **The bracket bound** Y = c (hi − lo)(lo + hi) S ≤ 8 (hi − lo). -/
theorem y_le (c lo hi S : Q) (hw : ratPos.nn (A hi (N lo)))
    (hP0 : ratPos.nn (M c (A lo hi))) (hP : ratPos.nn (A q2 (N (M c (A lo hi)))))
    (hS : ratPos.nn (A (M q2 q2) (N S))) :
    ratPos.nn (A (M (M q2 (M q2 q2)) (A hi (N lo))) (N (M (M (M c (A hi (N lo))) (A lo hi)) S))) := by
  have e : A (M (M q2 (M q2 q2)) (A hi (N lo))) (N (M (M (M c (A hi (N lo))) (A lo hi)) S))
      = M (A hi (N lo)) (A (M (M q2 q2) (A q2 (N (M c (A lo hi))))) (M (M c (A lo hi)) (A (M q2 q2) (N S)))) := by
    lib_ring
  rw [e]
  exact ratPos.nn_mul _ _ hw (ratPos.nn_add _ _ (ratPos.nn_mul _ _ (ratPos.nn_mul _ _ q2_nn q2_nn) hP)
    (ratPos.nn_mul _ _ hP0 hS))

/-- X ≥ 0, X·F² ≤ Y, 2F − 1 ≥ 0 ⇒ X ≤ 4 Y. -/
theorem x_le (X Y F : Q) (hX : ratPos.nn X) (hY : ratPos.nn (A Y (N (M X (M F F)))))
    (hF : ratPos.nn (A (M q2 F) (N ratR.one))) :
    ratPos.nn (A (M (M q2 q2) Y) (N X)) := by
  have e : A (M (M q2 q2) Y) (N X)
      = A (M (M q2 q2) (A Y (N (M X (M F F)))))
          (M X (M (A (M q2 F) (N ratR.one)) (A (A (M q2 F) (N ratR.one)) q2))) := by
    lib_ring
  rw [e]
  exact ratPos.nn_add _ _ (ratPos.nn_mul _ _ (ratPos.nn_mul _ _ q2_nn q2_nn) hY)
    (ratPos.nn_mul _ _ hX (ratPos.nn_mul _ _ hF (ratPos.nn_add _ _ hF q2_nn)))

/-- **The modulus defect of the bracket's upper end**: 0 ≤ fn(hi)² − U fd(hi)² ≤ 32 (hi − lo). -/
theorem lo_mod (c U lo hi : Q) (hc : ratPos.nn c) (hc2 : ratPos.nn (A q2 (N (M c c))))
    (hlo : ratPos.nn lo) (hw : ratPos.nn (A hi (N lo))) (eh : EndOk c hi)
    (hl : ratPos.nn (A (M U (M (fd c lo) (fd c lo))) (N (M (fn c lo) (fn c lo)))))
    (hh : ratPos.nn (A (M (fn c hi) (fn c hi)) (N (M U (M (fd c hi) (fd c hi)))))) :
    ratPos.nn (A (M (M q2 (M q2 (M q2 (M q2 q2)))) (A hi (N lo)))
      (N (A (M (fn c hi) (fn c hi)) (N (M U (M (fd c hi) (fd c hi))))))) := by
  have el := lo_ok c lo hi hc hlo hw eh
  have hS : ratPos.nn (A (M (fn c hi) (fd c lo)) (M (fn c lo) (fd c hi))) :=
    ratPos.nn_add _ _ (ratPos.nn_mul _ _ (fn_nn c hi hc) (fd_nn c lo hc2))
      (ratPos.nn_mul _ _ (fn_nn c lo hc) (fd_nn c hi hc2))
  have hc' := hi_close2 c U lo hi hc hlo hw hS hl hh
  have hx := x_le _ _ (fd c lo) hh hc'.2 (half_fd c lo hc2)
  have hP0 : ratPos.nn (M c (A lo hi)) := ratPos.nn_mul _ _ hc (ratPos.nn_add _ _ hlo eh.r_nn)
  have hy := y_le c lo hi _ hw hP0 (p_le c lo hi el eh) (s_le c lo hi hc el eh)
  revert hx hy
  generalize A (M (fn c hi) (fn c hi)) (N (M U (M (fd c hi) (fd c hi)))) = X
  generalize M (M (M c (A hi (N lo))) (A lo hi)) (A (M (fn c hi) (fd c lo)) (M (fn c lo) (fd c hi))) = Y
  generalize A hi (N lo) = w
  intro hx hy
  have e : A (M (M q2 (M q2 (M q2 (M q2 q2)))) w) (N X)
      = A (M (M q2 q2) (A (M (M q2 (M q2 q2)) w) (N Y))) (A (M (M q2 q2) Y) (N X)) := by
    lib_ring
  rw [e]
  exact ratPos.nn_add _ _ (ratPos.nn_mul _ _ (ratPos.nn_mul _ _ q2_nn q2_nn) hy) hx

end LoMod

#print axioms LoMod.one_nn
#print axioms LoMod.q2_nn
#print axioms LoMod.i2
#print axioms LoMod.inv2
#print axioms LoMod.i2_nn
#print axioms LoMod.cancel2
#print axioms LoMod.half_fd
#print axioms LoMod.fd_nn
#print axioms LoMod.fn_nn
#print axioms LoMod.fn_le
#print axioms LoMod.fd_le
#print axioms LoMod.prod_le
#print axioms LoMod.lo_ok
#print axioms LoMod.s_le
#print axioms LoMod.p_le
#print axioms LoMod.y_le
#print axioms LoMod.x_le
#print axioms LoMod.lo_mod
