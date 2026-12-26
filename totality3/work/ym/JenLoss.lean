/-
  ym/JenLoss — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 18): the flat directions and the fluctuations in one bound
  of the loss: number of cells times the exponential of a mean cost.
  V is a kernel on weighted points, divided into N cells; t_x = w_x V(x,x).  Two points of one cell have the overlap
  V(x,y)² ≥ ex(−Q(x,y)) V(x,x) V(y,y) with a cost Q which may be large for some pairs.
    jen       Σ t_x t_y ex(−Q) ≥ ex(−m) Σ t_x t_y when the mean of Q over the pairs is at most m   (Jensen, from 1 + u ≤ ex u)
    loss      **if the mean of Q over the pairs of points in one cell, with the weights t_x t_y, is at most m, then
              ex(−m) (tr V)² ≤ N Σ w_x w_y V(x,y)²: the loss is at most N ex(m)**
  The cells are needed for the flat directions only: for a fluctuation of frequency ω the cost of the time T is of order e^(−ωT) times the
  square of the amplitude over its variance, so its mean is of order e^(−ωT), summable over the modes as in ym/BoxModes (an estimate, not
  proved here).  With one cell and Q = 0 off no pair this contains ym/CellLoss.
    MeanCost  the open statement for the powers of a kernel: such cells and such a mean cost with N and m given
  Finite sums over an ordered commutative ring.  Lean 4 core only, no axioms.
-/
import ym.FlatStep

namespace JenLoss

open YMChain QBinom UVRec GaussSum CellLoss FlatStep BoxModes
open SU2Char (cN)

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

section
variable {A : Type} (w : A → R) (V Q : A → A → R) (ex : R → R)

/-- the sum of f over the pairs of a list with the weights t_x t_y -/
def pa (f : A → A → R) (l : List A) : R := sm K (fun x => sm K (fun y => K.mul (K.mul (K.mul (w x) (V x x)) (K.mul (w y) (V y y))) (f x y)) l) l

theorem pa_one (l : List A) : pa K w V (fun _ _ => K.one) l = K.mul (tr K w V l) (tr K w V l) := by
  rw [tr_sq]
  exact sm_cg K _ _ (fun x => sm_cg K _ _ (fun y => by rw [K.mul_comm, K.one_mul]) l) l

theorem pa_mo (w0 : ∀ x, O.le K.zero (w x)) (V0 : ∀ x, O.le K.zero (V x x)) (f g : A → A → R) (l : List A) (h : ∀ x, x ∈ l → ∀ y, y ∈ l → O.le (f x y) (g x y)) :
    O.le (pa K w V f l) (pa K w V g l) :=
  sm_mo K O _ _ l (fun x hx => sm_mo K O _ _ l (fun y hy =>
    of_cert K O _ _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ (w0 x) (V0 x)) (O.mul_nonneg _ _ (w0 y) (V0 y))) (to_sub K O _ _ (h x hx y hy))) (by lib_ring)))

/-- the pairs are linear in f -/
theorem pa_lin (c d : R) (f : A → A → R) (l : List A) : pa K w V (fun x y => K.mul c (K.add d (K.neg (f x y)))) l =
    K.mul c (K.add (K.mul d (K.mul (tr K w V l) (tr K w V l))) (K.neg (pa K w V f l))) := by
  have a : ∀ x, sm K (fun y => K.mul (K.mul (K.mul (w x) (V x x)) (K.mul (w y) (V y y))) (K.mul c (K.add d (K.neg (f x y))))) l =
      K.add (K.mul (K.mul c d) (sm K (fun y => K.mul (K.mul (K.mul (w x) (V x x)) (K.mul (w y) (V y y))) K.one) l))
        (K.mul (K.neg c) (sm K (fun y => K.mul (K.mul (K.mul (w x) (V x x)) (K.mul (w y) (V y y))) (f x y)) l)) := fun x => by
    rw [← sm_sc, ← sm_sc, ← sm_ad]
    exact sm_cg K _ _ (fun y => by lib_ring) l
  show sm K _ l = _
  rw [sm_cg K _ _ a l, sm_ad, sm_sc, sm_sc]
  show K.add (K.mul (K.mul c d) (pa K w V (fun _ _ => K.one) l)) (K.mul (K.neg c) (pa K w V f l)) = _
  rw [pa_one]
  generalize pa K w V f l = p
  generalize K.mul (tr K w V l) (tr K w V l) = q
  lib_ring

/-- **Jensen over the cells** -/
theorem jen (E : Ex K O ex) (tan : ∀ u, O.le (K.add K.one u) (ex u)) (e0 : ∀ u, O.le K.zero (ex u)) (w0 : ∀ x, O.le K.zero (w x)) (V0 : ∀ x, O.le K.zero (V x x)) (m : R) (l : List A) :
    O.le (K.mul (ex (K.neg m)) (K.add (K.mul (K.add K.one m) (K.mul (tr K w V l) (tr K w V l))) (K.neg (pa K w V Q l)))) (pa K w V (fun x y => ex (K.neg (Q x y))) l) := by
  rw [← pa_lin]
  refine pa_mo K O w V w0 V0 _ _ l (fun x _ y _ => ?_)
  have a := O.mul_nonneg _ _ (e0 (K.neg m)) (to_sub K O _ _ (tan (K.add m (K.neg (Q x y)))))
  have s : ex (K.neg (Q x y)) = K.mul (ex (K.neg m)) (ex (K.add m (K.neg (Q x y)))) := by
    rw [← E.ad]
    exact congrArg ex (by lib_ring)
  rw [s]
  refine of_cert K O _ _ _ a ?_
  generalize ex (K.neg m) = p
  generalize ex (K.add m (K.neg (Q x y))) = q
  lib_ring

/-- **the loss: the number of cells times the exponential of the mean cost** -/
theorem loss (h1 : O.le K.zero K.one) (E : Ex K O ex) (tan : ∀ u, O.le (K.add K.one u) (ex u)) (e0 : ∀ u, O.le K.zero (ex u)) (w0 : ∀ x, O.le K.zero (w x)) (V0 : ∀ x, O.le K.zero (V x x))
    (m : R) (C : List (List A))
    (ov : ∀ c, c ∈ C → ∀ x, x ∈ c → ∀ y, y ∈ c → O.le (K.mul (ex (K.neg (Q x y))) (K.mul (V x x) (V y y))) (K.mul (V x y) (V x y)))
    (mean : O.le (sm K (pa K w V Q) C) (K.mul m (sm K (fun c => K.mul (tr K w V c) (tr K w V c)) C))) :
    O.le (K.mul (ex (K.neg m)) (K.mul (tr K w V (li (fun c => c) C)) (tr K w V (li (fun c => c) C)))) (K.mul (cN K C.length) (hs K w V (li (fun c => c) C))) := by
  rw [tr_cells]
  -- one cell
  have a := sm_mo K O (fun c => K.mul (ex (K.neg m)) (K.add (K.mul (K.add K.one m) (K.mul (tr K w V c) (tr K w V c))) (K.neg (pa K w V Q c)))) (hs K w V) C (fun c hc =>
    O.le_trans _ _ _ (jen K O w V Q ex E tan e0 w0 V0 m c) (sm_mo K O _ _ c (fun x hx => sm_mo K O _ _ c (fun y hy =>
      of_cert K O _ _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ (w0 x) (w0 y)) (to_sub K O _ _ (ov c hc x hx y hy))) (by
        show K.add (K.mul (K.mul (w x) (w y)) (K.mul (V x y) (V x y))) (K.neg (K.mul (K.mul (K.mul (w x) (V x x)) (K.mul (w y) (V y y))) (ex (K.neg (Q x y))))) = _
        generalize ex (K.neg (Q x y)) = q
        lib_ring)))))
  have s : sm K (fun c => K.mul (ex (K.neg m)) (K.add (K.mul (K.add K.one m) (K.mul (tr K w V c) (tr K w V c))) (K.neg (pa K w V Q c)))) C =
      K.mul (ex (K.neg m)) (K.add (K.mul (K.add K.one m) (sm K (fun c => K.mul (tr K w V c) (tr K w V c)) C)) (K.neg (sm K (pa K w V Q) C))) := by
    rw [sm_sc, sm_ad, sm_sc]
    have n : ∀ l : List (List A), sm K (fun c => K.neg (pa K w V Q c)) l = K.neg (sm K (pa K w V Q) l) := fun l => by
      induction l with
      | nil =>
        show K.zero = K.neg K.zero
        lib_ring
      | cons c l ih =>
        show K.add (K.neg (pa K w V Q c)) (sm K (fun c => K.neg (pa K w V Q c)) l) = K.neg (K.add (pa K w V Q c) (sm K (pa K w V Q) l))
        rw [ih]
        lib_ring
    rw [n]
  rw [s] at a
  have b := to_sub K O _ _ (O.le_trans _ _ _ a (hs_cells K O w V w0 C))
  have N := SU2CharExp.cN_nn K O h1 C.length
  have p1 := O.mul_nonneg _ _ N b
  have p2 := O.mul_nonneg _ _ N (O.mul_nonneg _ _ (e0 (K.neg m)) (to_sub K O _ _ mean))
  have p3 := O.mul_nonneg _ _ (e0 (K.neg m)) (to_sub K O _ _ (sq_cs K O (tr K w V) C))
  refine of_cert K O _ _ _ (nn_add K O _ _ (nn_add K O _ _ p1 p2) p3) ?_
  generalize ex (K.neg m) = e
  generalize sm K (fun c => K.mul (tr K w V c) (tr K w V c)) C = x
  generalize sm K (pa K w V Q) C = y
  generalize sm K (tr K w V) C = z
  generalize hs K w V (li (fun c => c) C) = u
  generalize cN K C.length = n
  lib_ring

/-- **open**: cells and a mean cost for the T-th power of the kernel V.  For the lattice slice of side a, T ~ a and β ≥ a^s this is wanted
with N a power of β and m a constant, neither depending on a otherwise. -/
def MeanCost (T N : Nat) (m : R) (C : List (List A)) : Prop :=
  C.length ≤ N ∧
  (∀ c, c ∈ C → ∀ x, x ∈ c → ∀ y, y ∈ c → O.le (K.mul (ex (K.neg (Q x y)))
    (K.mul (pow K w V (li (fun c => c) C) T x x) (pow K w V (li (fun c => c) C) T y y))) (K.mul (pow K w V (li (fun c => c) C) T x y) (pow K w V (li (fun c => c) C) T x y))) ∧
  O.le (sm K (pa K w (pow K w V (li (fun c => c) C) T) Q) C)
    (K.mul m (sm K (fun c => K.mul (tr K w (pow K w V (li (fun c => c) C) T) c) (tr K w (pow K w V (li (fun c => c) C) T) c)) C))

end

end JenLoss

#print axioms JenLoss.pa_lin
#print axioms JenLoss.jen
#print axioms JenLoss.loss
