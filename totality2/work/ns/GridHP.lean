/-
  ns/GridHP.lean — T37 goal NS-CN1c-9e4b (the Lipschitz hypothesis of the lattice step for the extended field):
  for a coordinate function F (later the dual coordinate P'_q, ns/DualM) that changes by at most Lq between points
  of the box |c_i| <= hK at distance <= h, the extension
    Pext F v = F (c(cl v)) + o_q(v),   c(cl v)_i = gs h K (cl (K+K) v) i,  o = ns/GridExt.over,
  changes by at most Lq + 2h between any two grid neighbours v, w (any lists, also outside the box): this is
  hypothesis hP of ns/GridStepA with Lp = Lq + 2h.
    cl_box     |gs h K (cl v) i| <= hK
    cl_nbr'    clamped neighbours have coordinates within h
    Pext       the extended field
    ext_hP     the statement
  Lean 4 core plus ns/GridExt. Proofs by hand.
-/
import ns.GridExt

namespace GridHP
open LibRat LibRing Kuhn3 GridMap BdLip GridClamp GridNbr GridExt

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

theorem cl_box (h : Q) (hh : ratPos.nn h) (K : Nat) (v : List Nat) (i : Nat) :
    Bd (gs h K (clv (K + K) v) i) (M h (castN ratR K)) := by
  have hv : atN (clv (K + K) v) i ≤ K + K := by
    rw [at_clv]
    exact cl_le (K + K) (atN v i)
  have b := gs_box h hh K (clv (K + K) v) i hv
  have e : A (M h (castN ratR K)) (gs h K (clv (K + K) v) i) = A (gs h K (clv (K + K) v) i) (M h (castN ratR K)) := by
    lib_ring
  refine And.intro b.2 ?_
  show ratPos.nn (A (M h (castN ratR K)) (gs h K (clv (K + K) v) i))
  rw [e]
  exact b.1

theorem cl_nbr' (h : Q) (hh : ratPos.nn h) (K : Nat) (v w : List Nat) (i : Nat)
    (h1 : atN v i ≤ atN w i + 1) (h2 : atN w i ≤ atN v i + 1) :
    Bd (A (gs h K (clv (K + K) v) i) (N (gs h K (clv (K + K) w) i))) h := by
  have c := cl_nbr (K + K) (atN v i) (atN w i) h1 h2
  rw [← at_clv (K + K) v i, ← at_clv (K + K) w i] at c
  exact gs_nbr h K (clv (K + K) v) (clv (K + K) w) i hh c.1 c.2

/-- The extended field: F at the clamped vertex plus the overshoot in coordinate q. -/
def Pext (F : (Nat → Q) → Q) (h : Q) (K : Nat) (v : List Nat) (q : Nat) : Q :=
  A (F (fun i => gs h K (clv (K + K) v) i)) (over h K (K + K) v q)

/-- **The extended field is Lipschitz between all grid neighbours.** -/
theorem ext_hP (m : Nat) (F : (Nat → Q) → Q) (h Lq : Q) (K : Nat) (hh : ratPos.nn h)
    (hF : ∀ c d : Nat → Q, (∀ i, i < m → Bd (c i) (M h (castN ratR K))) → (∀ i, i < m → Bd (d i) (M h (castN ratR K))) →
      (∀ i, i < m → Bd (A (c i) (N (d i))) h) → Bd (A (F c) (N (F d))) Lq)
    (v w : List Nat) (hn : ∀ q, q < m → atN v q ≤ atN w q + 1 ∧ atN w q ≤ atN v q + 1) (q : Nat) (hq : q < m) :
    Bd (A (Pext F h K v q) (N (Pext F h K w q))) (A Lq (A h h)) := by
  have bF := hF (fun i => gs h K (clv (K + K) v) i) (fun i => gs h K (clv (K + K) w) i)
    (fun i _ => cl_box h hh K v i) (fun i _ => cl_box h hh K w i)
    (fun i hi => cl_nbr' h hh K v w i (hn i hi).1 (hn i hi).2)
  have bo := over_nbr h K (K + K) v w q hh (hn q hq).1 (hn q hq).2
  have e : A (Pext F h K v q) (N (Pext F h K w q))
      = A (A (F (fun i => gs h K (clv (K + K) v) i)) (N (F (fun i => gs h K (clv (K + K) w) i))))
          (A (over h K (K + K) v q) (N (over h K (K + K) w q))) := by
    show A (A (F (fun i => gs h K (clv (K + K) v) i)) (over h K (K + K) v q))
        (N (A (F (fun i => gs h K (clv (K + K) w) i)) (over h K (K + K) w q))) = _
    lib_ring
  rw [e]
  exact bd_add _ _ _ _ bF bo

end GridHP

#print axioms GridHP.cl_box
#print axioms GridHP.cl_nbr'
#print axioms GridHP.Pext
#print axioms GridHP.ext_hP
