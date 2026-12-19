/-
  hodge/GridRound.lean — HODGE goal HC-T3c-3g2a (rounding to a grid): a nondecreasing sequence g with g 0 <= B <= g n
  has a step T <= n with g T <= B <= g (T + 1) (floor_le, by recursion on n and the totality of the order on Q); with
  g j = j / (K + 1) every t in [0, 1] has a grid point j / (K + 1), j <= K + 1, with
      0 <= t - j / (K + 1) <= 1 / (K + 1)        (round_down).
  The first step of the uniform bound of a uniformly continuous map on the simplex (finitely many grid points).
    floor_le     the bounded floor
    round_down   the statement
  Lean 4 core plus ns/CNParam. Proofs by hand.
-/
import ns.CNParam

namespace GridRound
open LibRat LibRing

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

theorem nn_eq (x y : Q) (e : x = y) (h : ratPos.nn y) : ratPos.nn x := by
  rw [e]
  exact h

/-- **A nondecreasing g with g 0 <= B <= g n has a step T <= n with g T <= B <= g (T + 1).** -/
theorem floor_le (g : Nat → Q) (B : Q) (hmono : ∀ n, ratPos.nn (A (g (n + 1)) (N (g n))))
    (h0 : ratPos.nn (A B (N (g 0)))) :
    ∀ n, ratPos.nn (A (g n) (N B)) →
      ∃ T, T ≤ n ∧ ratPos.nn (A B (N (g T))) ∧ ratPos.nn (A (g (T + 1)) (N B))
  | 0, hB => ⟨0, Nat.le_refl 0, h0,
      nn_eq (A (g (0 + 1)) (N B)) (A (A (g (0 + 1)) (N (g 0))) (A (g 0) (N B))) (by lib_ring) (ratPos.nn_add _ _ (hmono 0) hB)⟩
  | n + 1, hB =>
    match rat_total (A B (N (g n))) with
    | Or.inl hl => ⟨n, Nat.le.step (Nat.le_refl n), hl, hB⟩
    | Or.inr hr =>
      match floor_le g B hmono h0 n (nn_eq _ (ratR.neg (A B (N (g n)))) (by lib_ring) hr) with
      | ⟨T, hT, h1, h2⟩ => ⟨T, Nat.le.step hT, h1, h2⟩

/-- **Every t in [0, 1] is within 1/(K + 1) above a grid point j/(K + 1), j <= K + 1.** -/
theorem round_down (K : Nat) (t : Q) (h0 : ratPos.nn t) (h1 : ratPos.nn (A ratR.one (N t))) :
    ∃ j, j ≤ K + 1 ∧ ratPos.nn (A t (N (M (castN ratR j) (invQ (castN ratR (K + 1)))))) ∧
      ratPos.nn (A (M (castN ratR (j + 1)) (invQ (castN ratR (K + 1)))) (N t)) := by
  have hs := CNParam.iv_nn K
  have hone := CNParam.inv_one K
  refine floor_le (fun j => M (castN ratR j) (invQ (castN ratR (K + 1)))) t ?_ ?_ (K + 1) ?_
  · intro j
    show ratPos.nn (A (M (A ratR.one (castN ratR j)) (invQ (castN ratR (K + 1))))
      (N (M (castN ratR j) (invQ (castN ratR (K + 1))))))
    exact nn_eq _ (invQ (castN ratR (K + 1))) (by generalize invQ (castN ratR (K + 1)) = s; lib_ring) hs
  · show ratPos.nn (A t (N (M ratR.zero (invQ (castN ratR (K + 1))))))
    exact nn_eq _ t (by generalize invQ (castN ratR (K + 1)) = s; lib_ring) h0
  · show ratPos.nn (A (M (castN ratR (K + 1)) (invQ (castN ratR (K + 1)))) (N t))
    rw [hone]
    exact h1

end GridRound

#print axioms GridRound.nn_eq
#print axioms GridRound.floor_le
#print axioms GridRound.round_down
