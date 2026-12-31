/-
  hodge/CumLip.lean — HODGE goal HC-T1d-2c-8c3 (toward the injective clause of the product triangulation): the
  cumulative sums S_k = w_0 + ... + w_{k-1} of two points of a factor simplex move by at most k·e when every
  coordinate moves by at most e (cum_lip), and the coordinate bound comes from CloseL, the closeness relation of the
  injective clause (lb_of_close, cum_close). With hodge/OvlLip.ovl_lip this carries the closeness of the two factor
  points (hodge/OctInj.oct_inj) to the overlap coordinates of the staircase point.
    cum, kd       the k-th cumulative sum and k·d as a repeated sum
    cum_lip       |S_k(w) - S_k(w')| <= k·d when every |w_i - w'_i| <= d (i < k)
    lb_of_close   CloseL s t e gives |s_i - t_i| <= e for i < length s
    cum_close     the statement for CloseL points
  Lean 4 core plus hodge/OvlLip, hodge/UpLoAbs, hodge/QLe. Proofs by hand.
-/
import hodge.OvlLip
import hodge.UpLoAbs
import hodge.QLe

namespace CumLip
open Open.HodgeF LibRat Open.RQ QBle LibRing OctInj OvlLip

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

/-- The k-th cumulative sum w_0 + ... + w_{k-1}. -/
def cum (w : List Q) : Nat → Q
  | 0 => ratR.zero
  | k + 1 => A (cum w k) (nthD w k zeroQ)

/-- k·d as a repeated sum. -/
def kd (d : Q) : Nat → Q
  | 0 => ratR.zero
  | k + 1 => A (kd d k) d

/-- **Cumulative sums move by at most k·d.** -/
theorem cum_lip (w w' : List Q) (d : Q) : ∀ k : Nat,
    (∀ i, i < k → LB (A (nthD w i zeroQ) (N (nthD w' i zeroQ))) d) → LB (A (cum w k) (N (cum w' k))) (kd d k)
  | 0, _ => zero_lb
  | k + 1, h => by
    have ih := cum_lip w w' d k (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have hk := h k (Nat.lt_succ_self k)
    show LB (A (A (cum w k) (nthD w k zeroQ)) (N (A (cum w' k) (nthD w' k zeroQ)))) (A (kd d k) d)
    exact ⟨PpLip.nn_eq (by lib_ring) (ratPos.nn_add _ _ ih.1 hk.1), PpLip.nn_eq (by lib_ring) (ratPos.nn_add _ _ ih.2 hk.2)⟩

/-- **CloseL gives the coordinate bounds.** -/
theorem lb_of_close (s t : List Q) (e : Q) (h : CloseL s t e) (i : Nat) (hi : i < s.length) :
    LB (A (nthD s i zeroQ) (N (nthD t i zeroQ))) e := by
  have hd : ratPos.nn (A e (N (absQ (A (nthD s i zeroQ) (N (nthD t i zeroQ)))))) := QLe.nn_sub_of_le (h i hi)
  have hb := UpLoAbs.bnd_abs (A (nthD s i zeroQ) (N (nthD t i zeroQ)))
  exact ⟨PpLip.nn_eq (by lib_ring) (ratPos.nn_add _ _ hd hb.1), PpLip.nn_eq (by lib_ring) (ratPos.nn_add _ _ hd hb.2)⟩

/-- **The cumulative sums of two CloseL points differ by at most k·e.** -/
theorem cum_close (s t : List Q) (e : Q) (h : CloseL s t e) (k : Nat) (hk : k ≤ s.length) :
    LB (A (cum s k) (N (cum t k))) (kd e k) :=
  cum_lip s t e k (fun i hi => lb_of_close s t e h i (Nat.lt_of_lt_of_le hi hk))

end CumLip

#print axioms CumLip.cum
#print axioms CumLip.kd
#print axioms CumLip.cum_lip
#print axioms CumLip.lb_of_close
#print axioms CumLip.cum_close
