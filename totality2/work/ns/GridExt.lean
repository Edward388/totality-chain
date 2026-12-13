/-
  ns/GridExt.lean — T37 goal NS-CN1c-9e3 (the linear extension outside the box): with the clamped vertex cl M v
  (ns/GridClamp) and the overshoot o_i(v) = gs v i − gs (cl M v) i, the extended field P_i(v) = P'_i(cl M v) + o_i(v)
  (1) changes by at most 2h in o between grid neighbours, and
  (2) keeps the acute bound up to −Σ P'_i^2:
      2 (x + o)(g0 + o) − (g0 + o)^2 = [2 x g0 − g0^2] + [(x + o)^2 − x^2]   (x = P'_i, g0 = gs (cl M v) i),
  so Σ_i [2 P_i g_i − g_i^2] >= Σ_i [2 x_i g0_i − g0_i^2] − Σ_i x_i^2.
    bd_neg, bd_sub              two-sided bounds of negatives and differences
    over, over_nbr              the overshoot and its neighbour bound (2h)
    ext_id, ext_term, ext_sum   the acute identity and the summed bound
  Lean 4 core plus ns/GridNbr, ns/GridClamp. Proofs by hand.
-/
import ns.GridNbr
import ns.GridClamp

namespace GridExt
open LibRat LibRing Kuhn3 GridMap BdLip GridClamp GridNbr AcuteSum

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

theorem bd_neg (x L : Q) (h : Bd x L) : Bd (N x) L := by
  have e1 : A L (N (N x)) = A L x := by lib_ring
  show ratPos.nn (A L (N (N x))) ∧ ratPos.nn (A L (N x))
  rw [e1]
  exact And.intro h.2 h.1

theorem bd_sub (x y L K : Q) (hx : Bd x L) (hy : Bd y K) : Bd (A x (N y)) (A L K) :=
  bd_add x (N y) L K hx (bd_neg y K hy)

/-- The overshoot of v beyond the clamped vertex. -/
def over (h : Q) (K Mx : Nat) (v : List Nat) (i : Nat) : Q := A (gs h K v i) (N (gs h K (clv Mx v) i))

theorem gs_cl (h : Q) (K Mx : Nat) (v : List Nat) (i : Nat) :
    gs h K (clv Mx v) i = M h (A (castN ratR (cl Mx (atN v i))) (N (castN ratR K))) := by
  show M h (A (castN ratR (atN (clv Mx v) i)) (N (castN ratR K))) = _
  rw [at_clv]

/-- **The overshoot changes by at most 2h between neighbours.** -/
theorem over_nbr (h : Q) (K Mx : Nat) (v w : List Nat) (i : Nat) (hh : ratPos.nn h)
    (h1 : atN v i ≤ atN w i + 1) (h2 : atN w i ≤ atN v i + 1) :
    Bd (A (over h K Mx v i) (N (over h K Mx w i))) (A h h) := by
  have b1 := gs_nbr h K v w i hh h1 h2
  have c := cl_nbr Mx (atN v i) (atN w i) h1 h2
  rw [← at_clv Mx v i, ← at_clv Mx w i] at c
  have b2 := gs_nbr h K (clv Mx v) (clv Mx w) i hh c.1 c.2
  have e : A (over h K Mx v i) (N (over h K Mx w i))
      = A (A (gs h K v i) (N (gs h K w i))) (N (A (gs h K (clv Mx v) i) (N (gs h K (clv Mx w) i)))) := by
    show A (A (gs h K v i) (N (gs h K (clv Mx v) i))) (N (A (gs h K w i) (N (gs h K (clv Mx w) i)))) = _
    lib_ring
  rw [e]
  exact bd_sub _ _ _ _ b1 b2

/-- The acute identity for the extension. -/
theorem ext_id (x g0 o : Q) :
    A (A (M (A x o) (A g0 o)) (M (A x o) (A g0 o))) (N (M (A g0 o) (A g0 o)))
      = A (A (A (M x g0) (M x g0)) (N (M g0 g0))) (A (M (A x o) (A x o)) (N (M x x))) := by
  lib_ring

theorem ext_term (x g0 o : Q) :
    ratPos.nn (A (A (A (M (A x o) (A g0 o)) (M (A x o) (A g0 o))) (N (M (A g0 o) (A g0 o))))
      (N (A (A (A (M x g0) (M x g0)) (N (M g0 g0))) (N (M x x))))) := by
  have e : A (A (A (M (A x o) (A g0 o)) (M (A x o) (A g0 o))) (N (M (A g0 o) (A g0 o))))
      (N (A (A (A (M x g0) (M x g0)) (N (M g0 g0))) (N (M x x)))) = M (A x o) (A x o) := by
    rw [ext_id]
    lib_ring
  rw [e]
  exact ratPos.nn_sq _

/-- **The summed acute bound for the extension.** -/
theorem ext_sum (x g0 o : Nat → Q) : ∀ m : Nat,
    ratPos.nn (A (sumQ (fun i => A (A (M (A (x i) (o i)) (A (g0 i) (o i))) (M (A (x i) (o i)) (A (g0 i) (o i))))
        (N (M (A (g0 i) (o i)) (A (g0 i) (o i))))) m)
      (N (A (sumQ (fun i => A (A (M (x i) (g0 i)) (M (x i) (g0 i))) (N (M (g0 i) (g0 i)))) m)
        (N (sumQ (fun i => M (x i) (x i)) m)))))
  | 0 => by
    have e : A ratR.zero (N (A ratR.zero (N ratR.zero))) = M ratR.zero ratR.zero := by lib_ring
    show ratPos.nn (A ratR.zero (N (A ratR.zero (N ratR.zero))))
    rw [e]
    exact ratPos.nn_sq _
  | m + 1 => by
    have ih := ext_sum x g0 o m
    have t := ext_term (x m) (g0 m) (o m)
    have e : ∀ (S T U a b c : Q), A (A S a) (N (A (A T b) (N (A U c))))
        = A (A S (N (A T (N U)))) (A a (N (A b (N c)))) := by
      intro S T U a b c
      lib_ring
    show ratPos.nn (A (A _ _) (N (A (A _ _) (N (A _ _)))))
    rw [e]
    exact ratPos.nn_add _ _ ih t

end GridExt

#print axioms GridExt.bd_neg
#print axioms GridExt.bd_sub
#print axioms GridExt.over
#print axioms GridExt.gs_cl
#print axioms GridExt.over_nbr
#print axioms GridExt.ext_id
#print axioms GridExt.ext_term
#print axioms GridExt.ext_sum
