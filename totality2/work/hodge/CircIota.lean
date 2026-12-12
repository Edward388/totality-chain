/-
  hodge/CircIota.lean — HODGE goal HC-T1c-e4a (onto, lower half, direction): the rational unit direction
  d(t) = ((1 − t²), 2t)/(1 + t²) of hodge/CircDir and the direction error of hodge/LoWedge:
    wt_ne       1 + t² ≠ 0
    nd_dir      |d(t)|² = 1
    iota_dir    (1 + t²)·Im(u·d(t)) = wq(u₁, −u₂, t)      (the CircDir wedge of conj(u) with (1 − t², 2t))
  so the bisection bracket of CircDir for (a, b) = conj(u) bounds the direction error ι of LoWedge.lo_close.
  Lean 4 core plus hodge/CircDir, hodge/LoWedge, lib/RatField. Proofs by hand.
-/
import hodge.CircDir
import hodge.LoWedge
import lib.RatField

namespace CircIota
open Open.HodgeF LibRat Open.RQ P1OctBox CircDir LoWedge

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg
local notation "q2" => ratR.add ratR.one ratR.one

/-- 1 + t². -/
def wt (t : Q) : Q := A ratR.one (M t t)

/-- The rational unit direction of parameter t. -/
def dir (t : Q) : GQ := (M (A ratR.one (N (M t t))) (invQ (wt t)), M (M q2 t) (invQ (wt t)))

theorem wt_ne (t : Q) : wt t ≠ zeroQ := fun h => by
  have h' : A ratR.one (M t t) = ratR.zero := h
  have e : N ratR.one = M t t := by
    calc N ratR.one = A (N ratR.one) (A ratR.one (M t t)) := by rw [h']; lib_ring
      _ = M t t := by lib_ring
  have hn : ratPos.nn (N ratR.one) := by rw [e]; exact ratPos.nn_sq t
  have h1 := rat_antisymm ratR.one ex_one_nn hn
  have e1 : (ratR.one).num = 1 := rfl
  have e0 : (ratR.zero).num = 0 := rfl
  have h2 := congrArg Q.num h1
  rw [e1, e0] at h2
  exact Int.noConfusion h2 (fun h3 => Nat.noConfusion h3)

theorem wt_inv (t : Q) : M (wt t) (invQ (wt t)) = ratR.one := mul_invQ _ (wt_ne t)

/-- **|d(t)|² = 1.** -/
theorem nd_dir (t : Q) : nd (dir t) = ratR.one := by
  show A (M (M (A ratR.one (N (M t t))) (invQ (wt t))) (M (A ratR.one (N (M t t))) (invQ (wt t))))
      (M (M (M q2 t) (invQ (wt t))) (M (M q2 t) (invQ (wt t)))) = ratR.one
  have h := wt_inv t
  generalize invQ (wt t) = v at h ⊢
  calc A (M (M (A ratR.one (N (M t t))) v) (M (A ratR.one (N (M t t))) v)) (M (M (M q2 t) v) (M (M q2 t) v))
      = M (M v v) (A (M (A ratR.one (N (M t t))) (A ratR.one (N (M t t)))) (M (M q2 t) (M q2 t))) := by lib_ring
    _ = M (M v v) (M (wt t) (wt t)) := by rw [circ_id t, show A ratR.one (M t t) = wt t from rfl]
    _ = M (M (wt t) v) (M (wt t) v) := by lib_ring
    _ = ratR.one := by rw [h]; lib_ring

/-- **The CircDir wedge of conj(u) is (1 + t²) times the direction error Im(u·d(t)).** -/
theorem iota_dir (u : GQ) (t : Q) : M (wt t) (iota u (dir t)) = wq u.1 (N u.2) t := by
  show M (wt t) (A (M u.1 (M (M q2 t) (invQ (wt t)))) (M u.2 (M (A ratR.one (N (M t t))) (invQ (wt t)))))
      = A (M u.1 (M q2 t)) (N (M (N u.2) (A ratR.one (N (M t t)))))
  have h := wt_inv t
  generalize invQ (wt t) = v at h ⊢
  calc M (wt t) (A (M u.1 (M (M q2 t) v)) (M u.2 (M (A ratR.one (N (M t t))) v)))
      = M (M (wt t) v) (A (M u.1 (M q2 t)) (M u.2 (A ratR.one (N (M t t))))) := by lib_ring
    _ = A (M u.1 (M q2 t)) (N (M (N u.2) (A ratR.one (N (M t t))))) := by rw [h]; lib_ring

end CircIota

#print axioms CircIota.wt
#print axioms CircIota.dir
#print axioms CircIota.wt_ne
#print axioms CircIota.wt_inv
#print axioms CircIota.nd_dir
#print axioms CircIota.iota_dir
