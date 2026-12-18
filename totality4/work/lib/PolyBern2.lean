/-
  lib/PolyBern2.lean — T46 shared library: Bernstein certificates on rectangles [l1, h1] × [l2, h2] without division,
  in the tensor basis (x − l1)^i (h1 − x)^(n−i) (y − l2)^j (h2 − y)^(m−j); polynomials in two variables are lists
  (in x) of coefficient lists (in y), evaluated by ev2 of lib/PolyShift2.
    outer, ev2_outer      ev2 (outer px py) x y = px(x) · py(y)
    bas2, bas2_nn         the tensor basis, nonnegative on the rectangle
    sumRow, sum2, sum2_nn nonnegative combinations
    eqLL, eqLL_ev2        Boolean coefficientwise equality over Q  ⇒  equal values
    bchk2B, bern2_sound   b ≥ 0 and Σ b_ij · basis = p (checked)  ⇒  p ≥ 0 on the rectangle
    ex_bern2              1 − x − y + 2xy ≥ 0 on [0, 1]^2 (checked by rfl; the one-cell test of lib/PolyCells2 fails)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.PolyBernLH

namespace LibPolyBern2
open DetChain YMChain LibORingBnd LibRing LibPolyShift LibPolyShift2 LibPolyArith LibPolyBern LibPolyBernLH

section
variable {R : Type} (K : DetChain.CRing R)

def outer (px py : List R) : List (List R) := px.map (fun c => smulL K c py)

theorem ev2_outer (y : R) (py : List R) (x : R) : ∀ px, ev2 K (outer K px py) x y = K.mul (ev K px x) (ev K py y)
  | [] => by show K.zero = K.mul K.zero (ev K py y); lib_ring
  | c :: cs => by
    show K.add (ev K (smulL K c py) y) (K.mul x (ev2 K (outer K cs py) x y)) = K.mul (K.add c (K.mul x (ev K cs x))) (ev K py y)
    rw [ev_smulL, ev2_outer y py x cs]; lib_ring

def bas2 (l1 h1 l2 h2 : R) (n m i j : Nat) : List (List R) := outer K (basLH K l1 h1 n i) (basLH K l2 h2 m j)

/-- Σ_j b_j · bas2 … i (j0 + j). -/
def sumRow (l1 h1 l2 h2 : R) (n m i : Nat) : List R → Nat → List (List R)
  | [], _ => []
  | c :: cs, j => addLL K (smulLL K c (bas2 K l1 h1 l2 h2 n m i j)) (sumRow l1 h1 l2 h2 n m i cs (j + 1))

/-- Σ_i row_i. -/
def sum2 (l1 h1 l2 h2 : R) (n m : Nat) : List (List R) → Nat → List (List R)
  | [], _ => []
  | r :: rs, i => addLL K (sumRow K l1 h1 l2 h2 n m i r 0) (sum2 l1 h1 l2 h2 n m rs (i + 1))
end

section
variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem bas2_nn (h01 : O.le K.zero K.one) {l1 h1 l2 h2 x y : R} (hx0 : O.le l1 x) (hx1 : O.le x h1)
    (hy0 : O.le l2 y) (hy1 : O.le y h2) (n m i j : Nat) : O.le K.zero (ev2 K (bas2 K l1 h1 l2 h2 n m i j) x y) := by
  show O.le K.zero (ev2 K (outer K (basLH K l1 h1 n i) (basLH K l2 h2 m j)) x y)
  rw [ev2_outer]
  exact O.mul_nonneg _ _ (basLH_nn K O h01 hx0 hx1 n i) (basLH_nn K O h01 hy0 hy1 m j)

theorem sumRow_nn (h01 : O.le K.zero K.one) {l1 h1 l2 h2 x y : R} (hx0 : O.le l1 x) (hx1 : O.le x h1)
    (hy0 : O.le l2 y) (hy1 : O.le y h2) (n m i : Nat) :
    ∀ r j, AllNN K O r → O.le K.zero (ev2 K (sumRow K l1 h1 l2 h2 n m i r j) x y)
  | [], _, _ => O.le_refl _
  | c :: cs, j, ⟨hc, hcs⟩ => by
    show O.le K.zero (ev2 K (addLL K (smulLL K c (bas2 K l1 h1 l2 h2 n m i j)) (sumRow K l1 h1 l2 h2 n m i cs (j + 1))) x y)
    rw [ev2_addLL, ev2_smulLL]
    exact le_congr K O (by lib_ring) rfl (O.add_le_add _ _ _ _
      (O.mul_nonneg _ _ hc (bas2_nn K O h01 hx0 hx1 hy0 hy1 n m i j)) (sumRow_nn h01 hx0 hx1 hy0 hy1 n m i cs (j + 1) hcs))

theorem sum2_nn (h01 : O.le K.zero K.one) {l1 h1 l2 h2 x y : R} (hx0 : O.le l1 x) (hx1 : O.le x h1)
    (hy0 : O.le l2 y) (hy1 : O.le y h2) (n m : Nat) :
    ∀ b i, AllNN2 K O b → O.le K.zero (ev2 K (sum2 K l1 h1 l2 h2 n m b i) x y)
  | [], _, _ => O.le_refl _
  | r :: rs, i, ⟨hr, hrs⟩ => by
    show O.le K.zero (ev2 K (addLL K (sumRow K l1 h1 l2 h2 n m i r 0) (sum2 K l1 h1 l2 h2 n m rs (i + 1))) x y)
    rw [ev2_addLL]
    exact le_congr K O (by lib_ring) rfl (O.add_le_add _ _ _ _
      (sumRow_nn K O h01 hx0 hx1 hy0 hy1 n m i r 0 hr) (sum2_nn h01 hx0 hx1 hy0 hy1 n m rs (i + 1) hrs))
end

open LibRat LibRatORing LibLDLCheck LibPolyCells

def eqLL : List (List Q) → List (List Q) → Bool
  | [], [] => true
  | [], _ :: _ => false
  | _ :: _, [] => false
  | a :: p, b :: q => eqL a b && eqLL p q

theorem eqLL_ev2 (x y : Q) : ∀ p q, eqLL p q = true → ev2 ratR p x y = ev2 ratR q x y
  | [], [], _ => rfl
  | [], _ :: _, h => Bool.noConfusion h
  | _ :: _, [], h => Bool.noConfusion h
  | a :: p, b :: q, h => by
    show ratR.add (ev ratR a y) (ratR.mul x (ev2 ratR p x y)) = ratR.add (ev ratR b y) (ratR.mul x (ev2 ratR q x y))
    rw [eqL_ev y a b (andl _ _ h), eqLL_ev2 x y p q (andr _ _ h)]

def bchk2B (p b : List (List Q)) (n m : Nat) (l1 h1 l2 h2 : Q) : Bool :=
  LibPolyShift2.allnn2 b && eqLL (sum2 ratR l1 h1 l2 h2 n m b 0) p

/-- **Bernstein certificate on a rectangle.** -/
theorem bern2_sound (p b : List (List Q)) (n m : Nat) (l1 h1 l2 h2 : Q) (hc : bchk2B p b n m l1 h1 l2 h2 = true) :
    ∀ x y, ratO.le l1 x → ratO.le x h1 → ratO.le l2 y → ratO.le y h2 → ratO.le ratR.zero (ev2 ratR p x y) :=
  fun x y hx0 hx1 hy0 hy1 => by
    rw [← eqLL_ev2 x y _ _ (andr _ _ hc)]
    exact sum2_nn ratR ratO LibQBnd.q01 hx0 hx1 hy0 hy1 n m b 0 (LibPolyShift2.allnn2_sound b (andl _ _ hc))

/-- **Example: 1 − x − y + 2xy ≥ 0 on [0, 1]^2.** -/
theorem ex_bern2 : ∀ x y, ratO.le ratR.zero x → ratO.le x ratR.one → ratO.le ratR.zero y → ratO.le y ratR.one →
    ratO.le ratR.zero (ev2 ratR [[ratR.one, mkQ (-1) 0], [mkQ (-1) 0, mkQ 2 0]] x y) :=
  bern2_sound _ [[ratR.one, ratR.zero], [ratR.zero, ratR.one]] 1 1 _ _ _ _ rfl

end LibPolyBern2

#print axioms LibPolyBern2.ev2_outer
#print axioms LibPolyBern2.bas2_nn
#print axioms LibPolyBern2.sumRow_nn
#print axioms LibPolyBern2.sum2_nn
#print axioms LibPolyBern2.eqLL_ev2
#print axioms LibPolyBern2.bern2_sound
#print axioms LibPolyBern2.ex_bern2
