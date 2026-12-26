/-
  ym/TwoLoop — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 23): the overlap of ym/JenLoss from two closed paths which
  are moved in opposite directions until they are paths from y to z and from z to y.
  The paths γ from y to y and δ from z to z have the weight Vᵀ(y,y) Vᵀ(z,z); a_t moves γ_t, b_t moves δ_t, with a_0 = b_0 = id at the ends
  y, z and a_T y = z, b_T z = y.
    one       ex(−m) Uⁿ(x,y) ≤ Uⁿ(a_0 x, a_T y) for one kernel U when ex(−k_t(x,y)) U(x,y) ≤ U(a_t x, a_{t+1} y) and the mean of the
              cost over the paths is at most m; the cost may have any sign, and no square root is used
    pow_two   the power of the product kernel is the product of the powers
    overlap   **ex(−m) Vᵀ(y,y) Vᵀ(z,z) ≤ Vᵀ(y,z)²** when the mean cost over the pairs of paths is at most m
  This is the hypothesis of ym/JenLoss with Q(y,z) = m; no volume of a ball enters.  In the Gaussian model the shift by the classical
  solution has the exact cost v (y − z)² of ym/GaussCost (an estimate by hand, not proved here).  For the kernel of a lattice slice
  neither the maps nor the bound of the mean cost are given here.
  Finite sums over an ordered commutative ring with an exponential function.  Lean 4 core only, no axioms.
-/
import ym.LoopMean

namespace TwoLoop

open YMChain QBinom UVRec GaussSum CellLoss PathShift FlatStep PathMean LoopMean

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

section
variable {A : Type} (w : A → R) (V : A → A → R) (l : List A) (ex : R → R) (k : Nat → A → A → R)

/-- the power with cost is at most the power at the moved ends -/
theorem gp_le (w0 : ∀ z, O.le K.zero (w z)) (V0 : ∀ x y, O.le K.zero (V x y)) (e0 : ∀ u, O.le K.zero (ex u)) (a : Nat → A → A)
    (ia : ∀ t (f : A → R), sm K (fun z => K.mul (w z) (f (a t z))) l = sm K (fun z => K.mul (w z) (f z)) l)
    (h : ∀ t x y, O.le (g K V ex k t x y) (V (a t x) (a (t + 1) y))) : ∀ n t x y,
    O.le (gp K w V l ex k t n x y) (pow K w V l n (a t x) (a (t + n + 1) y))
  | 0, t, x, y => h t x y
  | n + 1, t, x, y => by
    have j : t + (n + 1) + 1 = t + 1 + n + 1 := by lib_nat
    rw [j]
    have ea : pow K w V l (n + 1) (a t x) (a (t + 1 + n + 1) y) =
        sm K (fun z => K.mul (w z) (K.mul (V (a t x) (a (t + 1) z)) (pow K w V l n (a (t + 1) z) (a (t + 1 + n + 1) y)))) l :=
      (ia (t + 1) (fun z => K.mul (V (a t x) z) (pow K w V l n z (a (t + 1 + n + 1) y)))).symm
    rw [ea]
    exact sm_mo K O _ _ l (fun z _ => by
      have i := gp_le w0 V0 e0 a ia h n (t + 1) z y
      have s := PlaqMove.mul_sq K O _ _ _ _ (g_nn K O V ex k V0 e0 t x z) (pow_nn K O w V l w0 V0 n _ _) (h t x z) i
      exact of_cert K O _ _ _ (O.mul_nonneg _ _ (w0 z) (to_sub K O _ _ s)) (by lib_ring))

/-- **one kernel** -/
theorem one (w0 : ∀ z, O.le K.zero (w z)) (V0 : ∀ x y, O.le K.zero (V x y)) (e0 : ∀ u, O.le K.zero (ex u)) (E : Ex K O ex) (tan : ∀ u, O.le (K.add K.one u) (ex u)) (a : Nat → A → A)
    (ia : ∀ t (f : A → R), sm K (fun z => K.mul (w z) (f (a t z))) l = sm K (fun z => K.mul (w z) (f z)) l)
    (h : ∀ t x y, O.le (g K V ex k t x y) (V (a t x) (a (t + 1) y))) (n t : Nat) (x y : A) (m : R) (hm : O.le (kp K w V l k t n x y) (K.mul m (pow K w V l n x y))) :
    O.le (K.mul (ex (K.neg m)) (pow K w V l n x y)) (pow K w V l n (a t x) (a (t + n + 1) y)) := by
  refine O.le_trans _ _ _ ?_ (gp_le K O w V l ex k w0 V0 e0 a ia h n t x y)
  refine of_cert K O _ _ _ (nn_add K O _ _ (to_sub K O _ _ (tangent K O w V l ex k w0 V0 e0 E tan n t x y m)) (O.mul_nonneg _ _ (e0 (K.neg m)) (to_sub K O _ _ hm))) ?_
  generalize ex (K.neg m) = p
  generalize gp K w V l ex k t n x y = u
  generalize kp K w V l k t n x y = v
  generalize pow K w V l n x y = f
  lib_ring

end

/-! ## pairs of points -/

section
variable {A : Type}

/-- x with every point of a list, and all pairs -/
def ro (x : A) : List A → List (A × A)
  | [] => []
  | y :: l => (x, y) :: ro x l
def ap : List (A × A) → List (A × A) → List (A × A)
  | [], m => m
  | p :: l, m => p :: ap l m
def prs (l' : List A) : List A → List (A × A)
  | [] => []
  | x :: l => ap (ro x l') (prs l' l)

theorem sm_ro (f : A × A → R) (x : A) : ∀ l : List A, sm K f (ro x l) = sm K (fun y => f (x, y)) l
  | [] => rfl
  | y :: l => congrArg (K.add (f (x, y))) (sm_ro f x l)

theorem sm_ap (f : A × A → R) (m : List (A × A)) : ∀ l, sm K f (ap l m) = K.add (sm K f l) (sm K f m)
  | [] => by
    show sm K f m = K.add K.zero (sm K f m)
    lib_ring
  | p :: l => by
    show K.add (f p) (sm K f (ap l m)) = K.add (K.add (f p) (sm K f l)) (sm K f m)
    rw [sm_ap f m l]
    lib_ring

theorem sm_prs (f : A × A → R) (l' : List A) : ∀ l, sm K f (prs l' l) = sm K (fun x => sm K (fun y => f (x, y)) l') l
  | [] => rfl
  | x :: l => by
    show sm K f (ap (ro x l') (prs l' l)) = K.add (sm K (fun y => f (x, y)) l') (sm K (fun x => sm K (fun y => f (x, y)) l') l)
    rw [sm_ap, sm_ro, sm_prs f l' l]

variable (w : A → R) (V : A → A → R) (l : List A)

def w2 (p : A × A) : R := K.mul (w p.1) (w p.2)
def V2 (p q : A × A) : R := K.mul (V p.1 q.1) (V p.2 q.2)

/-- **the power of the product kernel** -/
theorem pow_two : ∀ n (p q : A × A), pow K (w2 K w) (V2 K V) (prs l l) n p q = K.mul (pow K w V l n p.1 q.1) (pow K w V l n p.2 q.2)
  | 0, p, q => rfl
  | n + 1, p, q => by
    show sm K (fun z => K.mul (w2 K w z) (K.mul (V2 K V p z) (pow K (w2 K w) (V2 K V) (prs l l) n z q))) (prs l l) = _
    rw [sm_cg K _ (fun z : A × A => K.mul (w2 K w z) (K.mul (V2 K V p z) (K.mul (pow K w V l n z.1 q.1) (pow K w V l n z.2 q.2)))) (fun z => by rw [pow_two n z q]) (prs l l), sm_prs]
    show _ = K.mul (sm K (fun z => K.mul (w z) (K.mul (V p.1 z) (pow K w V l n z q.1))) l) (sm K (fun z => K.mul (w z) (K.mul (V p.2 z) (pow K w V l n z q.2))) l)
    rw [K.mul_comm (sm K (fun z => K.mul (w z) (K.mul (V p.1 z) (pow K w V l n z q.1))) l), ← sm_sc]
    refine sm_cg K _ _ (fun x => ?_) l
    rw [K.mul_comm (sm K (fun z => K.mul (w z) (K.mul (V p.2 z) (pow K w V l n z q.2))) l), ← sm_sc]
    refine sm_cg K _ _ (fun y => ?_) l
    show K.mul (K.mul (w x) (w y)) (K.mul (K.mul (V p.1 x) (V p.2 y)) (K.mul (pow K w V l n x q.1) (pow K w V l n y q.2))) =
      K.mul (K.mul (w x) (K.mul (V p.1 x) (pow K w V l n x q.1))) (K.mul (w y) (K.mul (V p.2 y) (pow K w V l n y q.2)))
    lib_ring

variable (ex : R → R) (k : Nat → A × A → A × A → R)

/-- **the overlap from two closed paths** -/
theorem overlap (w0 : ∀ z, O.le K.zero (w z)) (V0 : ∀ x y, O.le K.zero (V x y)) (e0 : ∀ u, O.le K.zero (ex u)) (E : Ex K O ex) (tan : ∀ u, O.le (K.add K.one u) (ex u))
    (a b : Nat → A → A)
    (ia : ∀ t (f : A → R), sm K (fun z => K.mul (w z) (f (a t z))) l = sm K (fun z => K.mul (w z) (f z)) l)
    (ib : ∀ t (f : A → R), sm K (fun z => K.mul (w z) (f (b t z))) l = sm K (fun z => K.mul (w z) (f z)) l)
    (h : ∀ t (p q : A × A), O.le (K.mul (ex (K.neg (k t p q))) (K.mul (V p.1 q.1) (V p.2 q.2))) (K.mul (V (a t p.1) (a (t + 1) q.1)) (V (b t p.2) (b (t + 1) q.2))))
    (n : Nat) (sn : ∀ x y, pow K w V l n x y = pow K w V l n y x) (y z : A) (ay : a 0 y = y) (bz : b 0 z = z) (ayz : a (0 + n + 1) y = z) (bzy : b (0 + n + 1) z = y)
    (m : R) (hm : O.le (kp K (w2 K w) (V2 K V) (prs l l) k 0 n (y, z) (y, z)) (K.mul m (K.mul (pow K w V l n y y) (pow K w V l n z z)))) :
    O.le (K.mul (ex (K.neg m)) (K.mul (pow K w V l n y y) (pow K w V l n z z))) (K.mul (pow K w V l n y z) (pow K w V l n y z)) := by
  have i2 : ∀ t (f : A × A → R), sm K (fun p => K.mul (w2 K w p) (f (a t p.1, b t p.2))) (prs l l) = sm K (fun p => K.mul (w2 K w p) (f p)) (prs l l) := fun t f => by
    rw [sm_prs, sm_prs]
    -- the second point, then the first
    have s1 : ∀ x, sm K (fun u => K.mul (w2 K w (x, u)) (f (a t x, b t u))) l = K.mul (w x) (sm K (fun u => K.mul (w u) (f (a t x, u))) l) := fun x => by
      rw [← ib t (fun u => f (a t x, u)), ← sm_sc]
      exact sm_cg K _ _ (fun u => by
        show K.mul (K.mul (w x) (w u)) (f (a t x, b t u)) = _
        lib_ring) l
    have s2 : ∀ x, sm K (fun u => K.mul (w2 K w (x, u)) (f (x, u))) l = K.mul (w x) (sm K (fun u => K.mul (w u) (f (x, u))) l) := fun x => by
      rw [← sm_sc]
      exact sm_cg K _ _ (fun u => by
        show K.mul (K.mul (w x) (w u)) (f (x, u)) = _
        lib_ring) l
    rw [sm_cg K _ _ s1 l, sm_cg K _ _ s2 l]
    exact ia t (fun x => sm K (fun u => K.mul (w u) (f (x, u))) l)
  have r := one K O (w2 K w) (V2 K V) (prs l l) ex k (fun p => O.mul_nonneg _ _ (w0 p.1) (w0 p.2)) (fun p q => O.mul_nonneg _ _ (V0 _ _) (V0 _ _)) e0 E tan
    (fun t p => (a t p.1, b t p.2)) i2 h n 0 (y, z) (y, z) m (by rw [pow_two]; exact hm)
  rw [pow_two, pow_two] at r
  have r' : O.le (K.mul (ex (K.neg m)) (K.mul (pow K w V l n y y) (pow K w V l n z z))) (K.mul (pow K w V l n (a 0 y) (a (0 + n + 1) y)) (pow K w V l n (b 0 z) (b (0 + n + 1) z))) := r
  rw [ay, bz, ayz, bzy, sn z y] at r'
  exact r'

end

end TwoLoop

#print axioms TwoLoop.gp_le
#print axioms TwoLoop.one
#print axioms TwoLoop.pow_two
#print axioms TwoLoop.overlap
