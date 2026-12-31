/-
  lib/NewtonK2.lean — T46 shared library (G1035): Newton's second inequality for any number of variables.

  Lists l = [x₁, …, x_n] in a commutative ring (s1, p2, e2 from LibNewtonK1):
    p3, e3                 Σ x_i³,  e₃
    e3_id                  6 e₃ = s₁³ − 3 s₁ p₂ + 2 p₃
    g S P x y              (x−y)² ((S−x−y)² + P − x² − y²)
    inner / full / pairs   Σ_{y∈L} g x y,  Σ_{x∈M} Σ_{y∈L} g x y,  Σ_{i<j} g x_i x_j
    inner_eq, full_eq      closed forms in power sums (the y-degree of g is 3, so no p₄ appears)
    pairs_full             Σ_{x,y∈l} g x y = 2 Σ_{i<j} g x_i x_j
  Ordered commutative ring (YMChain.ORing), no sign assumptions:
    pairs_nonneg           p₂(l) ≤ P ⇒ 0 ≤ Σ_{i<j} g x_i x_j      (P − x_i² − x_j² ≥ Σ_{a≠i,j} x_a² ≥ 0)
    newton_k2              for m + 2 numbers: 3(m+1) e₁ e₃ ≤ 2m e₂²   (Newton, k = 2: (e₂/C(n,2))² ≥ (e₁/n)(e₃/C(n,3)))
  Certificate: 4(n−2)e₂² − 6(n−1)e₁e₃ = Σ_{i<j} (x_i−x_j)² ((Σ_{a≠i,j} x_a)² + Σ_{a≠i,j} x_a²).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.NewtonK1
import lib.LinCombZ

namespace LibNewtonK2
open DetChain LibRing LibCS LibGron YMChain LibNewtonK1 LibPascalLC LibLCHeat

variable {R : Type} (K : CRing R)

def p3 : List R → R
  | [] => K.zero
  | x :: l => K.add (K.mul x (K.mul x x)) (p3 l)

def e3 : List R → R
  | [] => K.zero
  | x :: l => K.add (K.mul x (e2 K l)) (e3 l)

theorem e3_id : ∀ l : List R, K.mul (castN K 6) (e3 K l)
    = K.add (K.add (K.mul (s1 K l) (K.mul (s1 K l) (s1 K l))) (K.neg (K.mul (castN K 3) (K.mul (s1 K l) (p2 K l)))))
        (K.mul (castN K 2) (p3 K l))
  | [] => by show K.mul (castN K 6) K.zero = K.add (K.add (K.mul K.zero (K.mul K.zero K.zero))
      (K.neg (K.mul (castN K 3) (K.mul K.zero K.zero)))) (K.mul (castN K 2) K.zero); lib_ring
  | x :: l => by
    show K.mul (castN K 6) (K.add (K.mul x (e2 K l)) (e3 K l))
      = K.add (K.add (K.mul (K.add x (s1 K l)) (K.mul (K.add x (s1 K l)) (K.add x (s1 K l))))
          (K.neg (K.mul (castN K 3) (K.mul (K.add x (s1 K l)) (K.add (K.mul x x) (p2 K l))))))
        (K.mul (castN K 2) (K.add (K.mul x (K.mul x x)) (p3 K l)))
    have ih := e3_id l
    have h2 := sq_s1 K l
    lib_lcz K [ih, h2] [K.one, K.neg (K.mul (castN K 3) x)]

def g (S P x y : R) : R :=
  K.mul (K.mul (sub K x y) (sub K x y))
    (K.add (K.mul (sub K (sub K S x) y) (sub K (sub K S x) y)) (sub K (sub K P (K.mul x x)) (K.mul y y)))

def inner (S P x : R) : List R → R
  | [] => K.zero
  | y :: l => K.add (g K S P x y) (inner S P x l)

def full (S P : R) : List R → List R → R
  | [], _ => K.zero
  | x :: m, l => K.add (inner K S P x l) (full S P m l)

def pairs (S P : R) : List R → R
  | [] => K.zero
  | x :: l => K.add (inner K S P x l) (pairs S P l)

/-- Closed form of the inner sum; A = S² + P. -/
theorem inner_eq (S P x : R) : ∀ l : List R, inner K S P x l =
    K.add (K.add (K.add
      (K.mul (castN K l.length) (K.add (K.mul (K.add (K.mul S S) P) (K.mul x x)) (K.neg (K.mul (castN K 2) (K.mul S (K.mul x (K.mul x x)))))))
      (K.mul (s1 K l) (K.add (K.add (K.mul (castN K 2) (K.mul x (K.mul x x))) (K.mul (castN K 2) (K.mul S (K.mul x x))))
        (K.neg (K.mul (castN K 2) (K.mul (K.add (K.mul S S) P) x))))))
      (K.mul (p2 K l) (K.add (K.add (K.add (K.mul S S) P) (K.mul (castN K 2) (K.mul S x))) (K.neg (K.mul (castN K 4) (K.mul x x))))))
      (K.mul (p3 K l) (K.add (K.mul (castN K 2) x) (K.neg (K.mul (castN K 2) S))))
  | [] => by
    show K.zero = K.add (K.add (K.add
      (K.mul K.zero (K.add (K.mul (K.add (K.mul S S) P) (K.mul x x)) (K.neg (K.mul (castN K 2) (K.mul S (K.mul x (K.mul x x)))))))
      (K.mul K.zero (K.add (K.add (K.mul (castN K 2) (K.mul x (K.mul x x))) (K.mul (castN K 2) (K.mul S (K.mul x x))))
        (K.neg (K.mul (castN K 2) (K.mul (K.add (K.mul S S) P) x))))))
      (K.mul K.zero (K.add (K.add (K.add (K.mul S S) P) (K.mul (castN K 2) (K.mul S x))) (K.neg (K.mul (castN K 4) (K.mul x x))))))
      (K.mul K.zero (K.add (K.mul (castN K 2) x) (K.neg (K.mul (castN K 2) S))))
    lib_ring
  | y :: l => by
    show K.add (g K S P x y) (inner K S P x l) =
      K.add (K.add (K.add
        (K.mul (K.add K.one (castN K l.length)) (K.add (K.mul (K.add (K.mul S S) P) (K.mul x x)) (K.neg (K.mul (castN K 2) (K.mul S (K.mul x (K.mul x x)))))))
        (K.mul (K.add y (s1 K l)) (K.add (K.add (K.mul (castN K 2) (K.mul x (K.mul x x))) (K.mul (castN K 2) (K.mul S (K.mul x x))))
          (K.neg (K.mul (castN K 2) (K.mul (K.add (K.mul S S) P) x))))))
        (K.mul (K.add (K.mul y y) (p2 K l)) (K.add (K.add (K.add (K.mul S S) P) (K.mul (castN K 2) (K.mul S x))) (K.neg (K.mul (castN K 4) (K.mul x x))))))
        (K.mul (K.add (K.mul y (K.mul y y)) (p3 K l)) (K.add (K.mul (castN K 2) x) (K.neg (K.mul (castN K 2) S))))
    rw [inner_eq S P x l]; unfold g; lib_ringz

/-- Closed form of the double sum. -/
theorem full_eq (S P : R) (l : List R) : ∀ m : List R, full K S P m l =
    K.add (K.add (K.add
      (K.mul (castN K l.length) (K.add (K.mul (K.add (K.mul S S) P) (p2 K m)) (K.neg (K.mul (castN K 2) (K.mul S (p3 K m))))))
      (K.mul (s1 K l) (K.add (K.add (K.mul (castN K 2) (p3 K m)) (K.mul (castN K 2) (K.mul S (p2 K m))))
        (K.neg (K.mul (castN K 2) (K.mul (K.add (K.mul S S) P) (s1 K m)))))))
      (K.mul (p2 K l) (K.add (K.add (K.mul (K.add (K.mul S S) P) (castN K m.length)) (K.mul (castN K 2) (K.mul S (s1 K m))))
        (K.neg (K.mul (castN K 4) (p2 K m))))))
      (K.mul (p3 K l) (K.add (K.mul (castN K 2) (s1 K m)) (K.neg (K.mul (castN K 2) (K.mul S (castN K m.length))))))
  | [] => by
    show K.zero = K.add (K.add (K.add
      (K.mul (castN K l.length) (K.add (K.mul (K.add (K.mul S S) P) K.zero) (K.neg (K.mul (castN K 2) (K.mul S K.zero)))))
      (K.mul (s1 K l) (K.add (K.add (K.mul (castN K 2) K.zero) (K.mul (castN K 2) (K.mul S K.zero)))
        (K.neg (K.mul (castN K 2) (K.mul (K.add (K.mul S S) P) K.zero))))))
      (K.mul (p2 K l) (K.add (K.add (K.mul (K.add (K.mul S S) P) K.zero) (K.mul (castN K 2) (K.mul S K.zero)))
        (K.neg (K.mul (castN K 4) K.zero)))))
      (K.mul (p3 K l) (K.add (K.mul (castN K 2) K.zero) (K.neg (K.mul (castN K 2) (K.mul S K.zero)))))
    lib_ring
  | x :: m => by
    show K.add (inner K S P x l) (full K S P m l) = K.add (K.add (K.add
      (K.mul (castN K l.length) (K.add (K.mul (K.add (K.mul S S) P) (K.add (K.mul x x) (p2 K m)))
        (K.neg (K.mul (castN K 2) (K.mul S (K.add (K.mul x (K.mul x x)) (p3 K m)))))))
      (K.mul (s1 K l) (K.add (K.add (K.mul (castN K 2) (K.add (K.mul x (K.mul x x)) (p3 K m)))
          (K.mul (castN K 2) (K.mul S (K.add (K.mul x x) (p2 K m)))))
        (K.neg (K.mul (castN K 2) (K.mul (K.add (K.mul S S) P) (K.add x (s1 K m))))))))
      (K.mul (p2 K l) (K.add (K.add (K.mul (K.add (K.mul S S) P) (K.add K.one (castN K m.length)))
          (K.mul (castN K 2) (K.mul S (K.add x (s1 K m)))))
        (K.neg (K.mul (castN K 4) (K.add (K.mul x x) (p2 K m)))))))
      (K.mul (p3 K l) (K.add (K.mul (castN K 2) (K.add x (s1 K m)))
        (K.neg (K.mul (castN K 2) (K.mul S (K.add K.one (castN K m.length)))))))
    rw [inner_eq K S P x l, full_eq S P l m]; lib_ringz

theorem g_symm (S P x y : R) : g K S P y x = g K S P x y := by unfold g; lib_ring

theorem g_diag (S P x : R) : g K S P x x = K.zero := by unfold g; lib_ring

/-- Σ_{y∈m} g y x. -/
def col (S P x : R) : List R → R
  | [] => K.zero
  | y :: m => K.add (g K S P y x) (col S P x m)

theorem col_eq (S P x : R) : ∀ m : List R, col K S P x m = inner K S P x m
  | [] => rfl
  | y :: m => by
    show K.add (g K S P y x) (col K S P x m) = K.add (g K S P x y) (inner K S P x m)
    rw [g_symm, col_eq S P x m]

theorem full_cons_right (S P x : R) (l : List R) : ∀ m : List R,
    full K S P m (x :: l) = K.add (col K S P x m) (full K S P m l)
  | [] => by show K.zero = K.add K.zero K.zero; lib_ring
  | y :: m => by
    show K.add (K.add (g K S P y x) (inner K S P y l)) (full K S P m (x :: l))
      = K.add (K.add (g K S P y x) (col K S P x m)) (K.add (inner K S P y l) (full K S P m l))
    rw [full_cons_right S P x l m]; lib_ring

theorem pairs_full (S P : R) : ∀ l : List R, full K S P l l = K.add (pairs K S P l) (pairs K S P l)
  | [] => by show K.zero = K.add K.zero K.zero; lib_ring
  | x :: l => by
    show K.add (K.add (g K S P x x) (inner K S P x l)) (full K S P l (x :: l))
      = K.add (K.add (inner K S P x l) (pairs K S P l)) (K.add (inner K S P x l) (pairs K S P l))
    rw [full_cons_right, col_eq, pairs_full S P l, g_diag]; lib_ring

variable (O : ORing K)

theorem sq_nn (t : R) : O.le K.zero (K.mul t t) := by lib_o_sos K O [t] []

theorem nn_add {x y : R} (hx : O.le K.zero x) (hy : O.le K.zero y) : O.le K.zero (K.add x y) :=
  congr_le K O (show K.add K.zero K.zero = K.zero by lib_ring) rfl (O.add_le_add _ _ _ _ hx hy)

theorem p2_nonneg : ∀ l : List R, O.le K.zero (p2 K l)
  | [] => O.le_refl _
  | x :: l => nn_add K O (sq_nn K O x) (p2_nonneg l)

theorem mem_p2 {y : R} : ∀ {l : List R}, y ∈ l → O.le K.zero (sub K (p2 K l) (K.mul y y))
  | _ :: l, List.Mem.head _ =>
    congr_le K O rfl (show p2 K l = sub K (K.add (K.mul y y) (p2 K l)) (K.mul y y) by lib_ring) (p2_nonneg K O l)
  | z :: l, List.Mem.tail _ h =>
    congr_le K O rfl (show K.add (K.mul z z) (sub K (p2 K l) (K.mul y y)) = sub K (K.add (K.mul z z) (p2 K l)) (K.mul y y) by lib_ring)
      (nn_add K O (sq_nn K O z) (mem_p2 h))

theorem g_nonneg (S P x y : R) (hq : O.le K.zero (sub K (sub K P (K.mul x x)) (K.mul y y))) : O.le K.zero (g K S P x y) :=
  O.mul_nonneg _ _ (sq_nn K O _) (nn_add K O (sq_nn K O _) hq)

theorem inner_nonneg (S P x : R) : ∀ l : List R, (∀ y, y ∈ l → O.le K.zero (sub K (sub K P (K.mul x x)) (K.mul y y))) →
    O.le K.zero (inner K S P x l)
  | [], _ => O.le_refl _
  | y :: l, h => nn_add K O (g_nonneg K O S P x y (h y (List.Mem.head _))) (inner_nonneg S P x l (fun z hz => h z (List.Mem.tail _ hz)))

theorem pairs_nonneg (S P : R) : ∀ l : List R, O.le (p2 K l) P → O.le K.zero (pairs K S P l)
  | [], _ => O.le_refl _
  | x :: l, hP => by
    have hP' : O.le (K.add (K.mul x x) (p2 K l)) P := hP
    have hl : O.le (p2 K l) P :=
      O.le_trans _ _ _ (congr_le K O (show K.add K.zero (p2 K l) = p2 K l by lib_ring) rfl
        (O.add_le_add _ _ _ _ (sq_nn K O x) (O.le_refl (p2 K l)))) hP'
    refine nn_add K O (inner_nonneg K O S P x l (fun y hy => ?_)) (pairs_nonneg S P l hl)
    have h := O.add_le_add _ _ _ _ (O.add_le_add _ _ _ _ (mem_p2 K O hy) hP') (O.le_refl (K.neg (K.add (K.mul x x) (p2 K l))))
    exact congr_le K O (by lib_ring) (by lib_ring) h

include O in
theorem castN_succ_ne_zero (h10 : K.one ≠ K.zero) (n : Nat) : castN K (n + 1) ≠ K.zero :=
  add_ne_zero_nn K O K.one (castN K n) (zero_le_one K O) (castN_nonneg K O n) h10

/-- **Newton's second inequality**: for m + 2 numbers, 3(m+1) e₁ e₃ ≤ 2m e₂². -/
theorem newton_k2 (h10 : K.one ≠ K.zero) (m : Nat) (l : List R) (hl : l.length = m + 2) :
    O.le (K.mul (K.mul (castN K 3) (K.add (castN K m) K.one)) (K.mul (s1 K l) (e3 K l)))
      (K.mul (K.mul (castN K 2) (castN K m)) (K.mul (e2 K l) (e2 K l))) := by
  have hW := pairs_nonneg K O (s1 K l) (p2 K l) l (O.le_refl _)
  have hf := pairs_full K (s1 K l) (p2 K l) l
  rw [full_eq, hl, LibRingZ.castN_add'] at hf
  have h2 := sq_s1 K l
  have h3 := e3_id K l
  apply O.pos_cancel _ _ (castN K 4) (castN_nonneg K O 4) (castN_succ_ne_zero K O h10 3)
  have eq : K.mul (K.mul (K.mul (castN K 2) (castN K m)) (K.mul (e2 K l) (e2 K l))) (castN K 4)
      = K.add (K.mul (K.mul (K.mul (castN K 3) (K.add (castN K m) K.one)) (K.mul (s1 K l) (e3 K l))) (castN K 4))
          (K.add (pairs K (s1 K l) (p2 K l) l) (pairs K (s1 K l) (p2 K l) l)) := by
    lib_lcz K [h2, h3, hf.symm]
      [K.neg (K.mul (K.mul (castN K 2) (castN K m))
        (K.add (K.add (K.add (e2 K l) (e2 K l)) (K.mul (s1 K l) (s1 K l))) (K.neg (p2 K l)))),
       K.neg (K.mul (K.mul (castN K 2) (K.add (castN K m) K.one)) (s1 K l)),
       K.neg K.one]
  rw [eq]
  exact congr_le K O (by lib_ring) rfl (O.add_le_add _ _ _ _ (O.le_refl _) (nn_add K O hW hW))

end LibNewtonK2

#print axioms LibNewtonK2.e3_id
#print axioms LibNewtonK2.inner_eq
#print axioms LibNewtonK2.full_eq
#print axioms LibNewtonK2.pairs_full
#print axioms LibNewtonK2.pairs_nonneg
#print axioms LibNewtonK2.newton_k2

#print axioms LibNewtonK2.g_symm
#print axioms LibNewtonK2.g_diag
#print axioms LibNewtonK2.col_eq
#print axioms LibNewtonK2.full_cons_right
#print axioms LibNewtonK2.sq_nn
#print axioms LibNewtonK2.nn_add
#print axioms LibNewtonK2.p2_nonneg
#print axioms LibNewtonK2.mem_p2
#print axioms LibNewtonK2.g_nonneg
#print axioms LibNewtonK2.inner_nonneg
#print axioms LibNewtonK2.castN_succ_ne_zero
