/-
  hodge/UpLoPair.lean — HODGE goal HC-T1c-f2c (xvi) (uniform injectivity, upper/lower, at one index): for a point
  of an upper simplex s (hodge/UpUpA, kPoint = Fv q, |q|_1 <= 1) and a point of a lower simplex s' (hodge/LoLoA,
  kPoint = Fv5 q', |q'|_1 = m'), if the upper line of q and the lower line of q' are within angle f, then the
  points of |K| are within 4D, D = 300 f (hodge/UpLoMix.up_lo_mix).
    up_l1      on an upper simplex |q1| + |q2| <= 1 (the fifth coordinate of Fv q is >= 0)
    up_lo      the statement
  Lean 4 core plus hodge/UpLoMix, hodge/UpUpA, hodge/LoLoA. Proofs by hand.
-/
import hodge.UpLoMix
import hodge.UpUpA
import hodge.LoLoA

namespace UpLoPair
open Open.HodgeF LibRat Open.RQ PpLip LoClamp QAbs P1OctMap KPtUp KPtLo

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg
local notation "k2" => A ratR.one ratR.one
local notation "k3" => A (A ratR.one ratR.one) ratR.one
local notation "K100" => M (A (A k2 k3) (A k2 k3)) (A (A k2 k3) (A k2 k3))

/-- **On an upper simplex |q1| + |q2| <= 1.** -/
theorem up_l1 (s : Simp) (hs : s ∈ UpUpA.upS) (t : List Q) (ht : InSimplex (s.length - 1) t) :
    ratPos.nn (A ratR.one (N (A (absQ (qOf s t).1) (absQ (qOf s t).2)))) := by
  have h4 := KPtNN.nth_nn 6 (s.length - 1) s t ht 4
  rw [UpUpA.kp_up s hs t ht] at h4
  have h4' : ratPos.nn (A ratR.one (N (A (A (pp (qOf s t).1) (pp (N (qOf s t).1)))
      (A (pp (qOf s t).2) (pp (N (qOf s t).2)))))) := h4
  rw [UpLoMix.pp_abs, UpLoMix.pp_abs] at h4'
  exact h4'

/-- **Upper/lower injectivity at one index**: an upper and a lower line within angle f give points of |K| within
4 (300 f). -/
theorem up_lo (s s' : Simp) (hs : s ∈ UpUpA.upS) (hs' : s' ∈ LoLoA.loS) (t t' : List Q)
    (ht : InSimplex (s.length - 1) t) (ht' : InSimplex (s'.length - 1) t') (f : Q) (hf : ratPos.nn f)
    (h : AngleLeN (upL (qOf s t) (mOf s' t')) (loL (qOf s' t') (mOf s' t')) f) :
    CloseL (kPoint 6 s t) (kPoint 6 s' t')
      (A (A (M (M k3 K100) f) (M (M k3 K100) f)) (A (M (M k3 K100) f) (M (M k3 K100) f))) := by
  obtain ⟨k1', l1', m0', m1'⟩ := LoLoA.lo_data s' hs' t' ht'
  rw [UpUpA.kp_up s hs t ht, k1']
  rw [← l1'] at h m1'
  exact UpLoMix.up_lo_mix (qOf s t).1 (qOf s t).2 (qOf s' t').1 (qOf s' t').2 f hf (up_l1 s hs t ht) m1' h

end UpLoPair

#print axioms UpLoPair.up_l1
#print axioms UpLoPair.up_lo
