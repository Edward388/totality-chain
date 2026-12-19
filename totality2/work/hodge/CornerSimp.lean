/-
  hodge/CornerSimp.lean — HODGE goal HC-T3c-3g4d (the corner points lie in the simplex): for k > 0 and a corner
  c in corners d k (length d, sum c + d <= k) the point c / k = (c_i / k)_i read by the Riemann sum rsumS is in the
  simplex InSimplex d: its coordinates are nonnegative and its sum (sum c) / k is at most 1. So the uniform bound of
  the pulled-back form on the simplex (hodge/UnifBd) applies at every point read by the Riemann sums.
    cornerPt         the point c / k
    fold_map         the running sum of the coordinates
    len_map', mem_map'   lengths and members of a mapped list (own lemmas)
    corner_simp      the statement
  Lean 4 core plus hodge/CornerMem, hodge/BandQ, hodge/QLe, hodge/PpLip, hodge/NegKernel, ns/CxBd. Proofs by hand.
-/
import hodge.CornerMem
import hodge.BandQ
import hodge.QLe
import hodge.PpLip
import hodge.NegKernel
import ns.CxBd

namespace CornerSimp
open Open.HodgeF LibRat Open.RQ LibRing

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

/-- The point c / k. -/
def cornerPt (k : Nat) (c : List Nat) : List Q := c.map (fun i => mulQ (qN i) (invQ (qN k)))

theorem qN_cast (i : Nat) : qN i = castN ratR i := (RatArch.cast_q i).symm

/-- **The running sum of the coordinates of c / k.** -/
theorem fold_map (k : Nat) : ∀ (c : List Nat) (a : Q),
    (c.map (fun i => mulQ (qN i) (invQ (qN k)))).foldl addQ a = A a (M (castN ratR (sumN c)) (invQ (qN k)))
  | [], a => by
    show a = A a (M ratR.zero (invQ (qN k)))
    lib_ring
  | i :: c, a => by
    show (c.map (fun i => mulQ (qN i) (invQ (qN k)))).foldl addQ (A a (M (qN i) (invQ (qN k)))) = _
    rw [fold_map k c, CornerMem.sumN_cons, RatModel.cast_add ratR i (sumN c), qN_cast i]
    generalize castN ratR i = x
    generalize castN ratR (sumN c) = y
    generalize invQ (qN k) = w
    lib_ring

theorem len_map' {α β : Type} (f : α → β) : ∀ l : List α, (l.map f).length = l.length
  | [] => rfl
  | _ :: l => congrArg Nat.succ (len_map' f l)

theorem mem_map' {α β : Type} (f : α → β) (y : β) : ∀ l : List α, y ∈ l.map f → ∃ x, x ∈ l ∧ y = f x
  | [], h => nomatch h
  | x :: l, h => by
    cases h with
    | head => exact ⟨x, List.Mem.head _, rfl⟩
    | tail _ h' =>
      obtain ⟨z, hz, e⟩ := mem_map' f y l h'
      exact ⟨z, List.Mem.tail _ hz, e⟩

/-- **A corner point c / k (k > 0, c in corners d k) is in the simplex.** -/
theorem corner_simp (d k : Nat) (hk : 0 < k) (c : List Nat) (hc : c ∈ corners d k) :
    InSimplex d (cornerPt k c) := by
  obtain ⟨hl, hs⟩ := CornerMem.corners_mem d k c hc
  have hw := BandQ.inv_nn k hk
  refine ⟨(len_map' _ c).trans hl, ?_, ?_⟩
  · intro x hx
    obtain ⟨i, _, e⟩ := mem_map' _ x c hx
    rw [e]
    apply QLe.le_of_nn_sub
    exact PpLip.nn_eq (show A (M (qN i) (invQ (qN k))) (N ratR.zero) = M (qN i) (invQ (qN k)) by lib_ring)
      (ratPos.nn_mul _ _ (CxBd.nn_nat i) hw)
  · apply QLe.le_of_nn_sub
    obtain ⟨m, em⟩ := NegKernel.le_ex (Nat.le_trans (Nat.le_add_right (sumN c) d) hs)
    have hone : M (A (castN ratR (sumN c)) (castN ratR m)) (invQ (qN k)) = ratR.one := by
      rw [← RatModel.cast_add ratR (sumN c) m, ← em, ← qN_cast k]
      exact BandQ.kinv k hk
    have hsum : sumQL (cornerPt k c) = A zeroQ (M (castN ratR (sumN c)) (invQ (qN k))) := fold_map k c zeroQ
    show ratPos.nn (A ratR.one (N (sumQL (cornerPt k c))))
    rw [hsum, ← hone]
    exact PpLip.nn_eq (show A (M (A (castN ratR (sumN c)) (castN ratR m)) (invQ (qN k)))
        (N (A ratR.zero (M (castN ratR (sumN c)) (invQ (qN k))))) = M (castN ratR m) (invQ (qN k)) by
          generalize castN ratR (sumN c) = x
          generalize castN ratR m = y
          generalize invQ (qN k) = w
          lib_ring)
      (ratPos.nn_mul _ _ (RatModel.nn_cast ratR RatModel.ratCone m) hw)

end CornerSimp

#print axioms CornerSimp.cornerPt
#print axioms CornerSimp.qN_cast
#print axioms CornerSimp.fold_map
#print axioms CornerSimp.len_map'
#print axioms CornerSimp.mem_map'
#print axioms CornerSimp.corner_simp
