/-
  ym/CellPair — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 24-4): the assembly: the loss of the power of a kernel
  from the number of cells and two numbers D and J'.
    cells     if e Σ V(p,p) V(q,q) ≤ Σ V(p,q)² over the pairs of points in one cell, then e (tr V)² ≤ N tr V², N cells
    Mv        the data of ym/TwoSide for all pairs of points: the moves of two closed paths apart and in the opposite direction, with their
              costs and the second difference d
    Mean      **the open statement**: over the pairs in the cells the mean of d is at most D and the weights at the ends of the opposite
              move are at most J' times those at the ends
    loss      **Mv and Mean give ex(−(D + J − 1)) (tr Vᵀ)² ≤ N tr (Vᵀ)², 2 J = 1 + J'**
  For the kernel of a lattice slice wanted: N a power of β, D and J' constants, for all sides a with a⁴ below a power of β.  Moves for
  that kernel are not constructed here.
  Finite sums over an ordered commutative ring with Rt and an exponential function.  Lean 4 core only, no axioms.
-/
import ym.EndMove

namespace CellPair

open YMChain QBinom UVRec GaussSum CellLoss PathShift FlatStep PathMean TwoLoop BoxModes
open SU2Char (cN)

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem sm_li {A B : Type} (g : B → R) (f : A → List B) : ∀ l : List A, sm K g (li f l) = sm K (fun a => sm K g (f a)) l
  | [] => rfl
  | a :: l => by
    show sm K g (f a ++ li f l) = K.add (sm K g (f a)) (sm K (fun a => sm K g (f a)) l)
    rw [sm_app, sm_li g f l]

section
variable {A : Type} (w : A → R) (V : A → A → R)

/-- the pairs of points in one cell -/
def cps (C : List (List A)) : List (A × A) := li (fun c => prs c c) C
/-- the product of the diagonal values, and the square of the value, over these pairs -/
def dg (L : List (A × A)) : R := sm K (fun p => K.mul (w2 K w p) (K.mul (V p.1 p.1) (V p.2 p.2))) L
def of (L : List (A × A)) : R := sm K (fun p => K.mul (w2 K w p) (K.mul (V p.1 p.2) (V p.1 p.2))) L

theorem dg_cells (C : List (List A)) : dg K w V (cps C) = sm K (fun c => K.mul (tr K w V c) (tr K w V c)) C := by
  unfold dg cps
  rw [sm_li]
  refine sm_cg K _ _ (fun c => ?_) C
  rw [sm_prs, tr_sq]
  refine sm_cg K _ _ (fun x => sm_cg K _ _ (fun y => ?_) c) c
  show K.mul (K.mul (w x) (w y)) (K.mul (V x x) (V y y)) = K.mul (K.mul (w x) (V x x)) (K.mul (w y) (V y y))
  lib_ring

theorem of_cells (C : List (List A)) : of K w V (cps C) = sm K (hs K w V) C := by
  unfold of cps
  rw [sm_li]
  refine sm_cg K _ _ (fun c => ?_) C
  rw [sm_prs]
  rfl

/-- **from the cells to the trace** -/
theorem cells (h1 : O.le K.zero K.one) (w0 : ∀ x, O.le K.zero (w x)) (e : R) (e0 : O.le K.zero e) (C : List (List A)) (h : O.le (K.mul e (dg K w V (cps C))) (of K w V (cps C))) :
    O.le (K.mul e (K.mul (tr K w V (li (fun c => c) C)) (tr K w V (li (fun c => c) C)))) (K.mul (cN K C.length) (hs K w V (li (fun c => c) C))) := by
  rw [dg_cells, of_cells] at h
  rw [tr_cells]
  have a := O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 C.length) (to_sub K O _ _ (O.le_trans _ _ _ h (hs_cells K O w V w0 C)))
  have b := O.mul_nonneg _ _ e0 (to_sub K O _ _ (sq_cs K O (tr K w V) C))
  refine of_cert K O _ _ _ (nn_add K O _ _ a b) ?_
  generalize sm K (fun c => K.mul (tr K w V c) (tr K w V c)) C = x
  generalize sm K (tr K w V) C = z
  generalize hs K w V (li (fun c => c) C) = u
  generalize cN K C.length = n
  lib_ring

variable (l : List A) (ex : R → R) (n : Nat)

/-- **the moves of two closed paths**, for every pair of points -/
structure Mv where
  kf : A × A → Nat → A × A → A × A → R
  kb : A × A → Nat → A × A → A × A → R
  d : A × A → Nat → A × A → A × A → R
  af : A × A → Nat → A × A → A × A
  ab : A × A → Nat → A × A → A × A
  m : A × A → A
  m' : A × A → A
  ia : ∀ i t (f : A × A → R), sm K (fun z => K.mul (w2 K w z) (f (af i t z))) (prs l l) = sm K (fun z => K.mul (w2 K w z) (f z)) (prs l l)
  ib : ∀ i t (f : A × A → R), sm K (fun z => K.mul (w2 K w z) (f (ab i t z))) (prs l l) = sm K (fun z => K.mul (w2 K w z) (f z)) (prs l l)
  hf : ∀ i t x y, O.le (g K (V2 K V) ex (kf i) t x y) (V2 K V (af i t x) (af i (t + 1) y))
  hb : ∀ i t x y, O.le (g K (V2 K V) ex (kb i) t x y) (V2 K V (ab i t x) (ab i (t + 1) y))
  hd : ∀ i t x y, O.le (K.add (kf i t x y) (kb i t x y)) (d i t x y)
  es : ∀ p, af p 0 p = p
  et : ∀ p : A × A, af p (0 + n + 1) p = (p.2, p.1)
  bs : ∀ p, ab p 0 p = p
  bt : ∀ p, ab p (0 + n + 1) p = (m p, m' p)

/-- **open** for the kernel of a lattice slice: the two means over the pairs of points in the cells -/
def Mean (M : Mv K O w V l ex n) (C : List (List A)) (D J' : R) : Prop :=
  O.le (sm K (fun p => K.mul (w2 K w p) (kp K (w2 K w) (V2 K V) (prs l l) (M.d p) 0 n p p)) (cps C)) (K.mul D (dg K w (pow K w V l n) (cps C))) ∧
  O.le (sm K (fun p => K.mul (w2 K w p) (K.mul (pow K w V l n (M.m p) (M.m p)) (pow K w V l n (M.m' p) (M.m' p)))) (cps C)) (K.mul J' (dg K w (pow K w V l n) (cps C)))

/-- **the loss** -/
theorem loss (rt : Rt K O) (h1 : O.le K.zero K.one) (w0 : ∀ z, O.le K.zero (w z)) (V0 : ∀ x y, O.le K.zero (V x y)) (e0 : ∀ u, O.le K.zero (ex u)) (E : Ex K O ex)
    (tan : ∀ u, O.le (K.add K.one u) (ex u)) (e1 : ex K.zero = K.one) (sn : ∀ x y, pow K w V l n x y = pow K w V l n y x)
    (pd : ∀ x y, O.le (K.mul (pow K w V l n x y) (pow K w V l n x y)) (K.mul (pow K w V l n x x) (pow K w V l n y y)))
    (M : Mv K O w V l ex n) (C : List (List A)) (D J J' : R) (hJ : K.add J J = K.add K.one J') (h : Mean K O w V l ex n M C D J') :
    O.le (K.mul (ex (K.neg (K.add D (K.add J (K.neg K.one))))) (K.mul (tr K w (pow K w V l n) (li (fun c => c) C)) (tr K w (pow K w V l n) (li (fun c => c) C))))
      (K.mul (cN K C.length) (hs K w (pow K w V l n) (li (fun c => c) C))) := by
  refine cells K O w (pow K w V l n) h1 w0 _ (e0 _) C ?_
  have j := EndMove.diag K O (pow K w V l n) (w2 K w) M.m M.m' (cps C) rt (fun p => O.mul_nonneg _ _ (w0 p.1) (w0 p.2)) (pow_nn K O w V l w0 V0 n) pd J J' hJ h.2
  refine TwoSide.pairs K O w V l ex w0 V0 e0 E tan e1 (cps C) M.kf M.kb M.d M.af M.ab M.ia M.ib M.hf M.hb M.hd n sn M.es M.et D J ?_ h.1
  have q : sm K (fun p => K.mul (w2 K w p) (pow K (w2 K w) (V2 K V) (prs l l) n (M.ab p 0 p) (M.ab p (0 + n + 1) p))) (cps C) =
      sm K (fun p => K.mul (w2 K w p) (K.mul (pow K w V l n p.1 (M.m p)) (pow K w V l n p.2 (M.m' p)))) (cps C) :=
    sm_cg K _ _ (fun p => by rw [M.bs p, M.bt p, pow_two]) (cps C)
  rw [q]
  exact j

end

end CellPair

#print axioms CellPair.dg_cells
#print axioms CellPair.of_cells
#print axioms CellPair.cells
#print axioms CellPair.loss
