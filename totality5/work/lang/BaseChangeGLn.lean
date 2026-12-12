/-
  lang/BaseChangeGLn — T43, cycle 114 (functoriality, local, every n): base change to the unramified quadratic extension.

  For Satake data l = (α_i) of GL_n, the base change at an inert prime has data (α_i²), and
      Π(1 − α_i² X²) = Π(1 − α_i X) · Π(1 + α_i X):
    il, cf_il_even, cf_il_odd    the interleaved list (α₁, −α₁, α₂, −α₂, …): its coefficients are those of (α_i²) at even
                                 degree and 0 at odd degree
    cf_swap, cf_move             the Satake coefficients do not depend on the order of the data
    cf_il_app                    cf(il l) = cf(l ++ (−l))
    base_change_gln              cf(α_i²)_k = Σ_{i + j = 2k} c_i · (−1)^j c_j    (c = cf l)
  So the base-changed Hecke eigen-system at p is determined by the GL_n eigen-system at p, for every n (BaseChangeLocal
  gives n ≤ 4 in closed form).

  Lean 4 core only, proofs by hand (lib_ring), no axioms.
-/
import lang.BaseChangeLocal
import lang.SymNLocal

namespace BaseChangeGLn

open GLnLocal SymNLocal

variable {R : Type} (K : DetChain.CRing R)

def il : List R → List R
  | [] => []
  | a :: l => a :: K.neg a :: il l

def sq : List R → List R
  | [] => []
  | a :: l => K.mul a a :: sq l

theorem cf2 (a : R) (L : List R) : ∀ m, cf K (a :: K.neg a :: L) (m + 2) = K.add (cf K L (m + 2)) (K.neg (K.mul (K.mul a a) (cf K L m)))
  | 0 => by
    show K.add (K.add (cf K L 2) (K.neg (K.mul (K.neg a) (cf K L 1)))) (K.neg (K.mul a (K.add (cf K L 1) (K.neg (K.mul (K.neg a) (cf K L 0)))))) = K.add (cf K L 2) (K.neg (K.mul (K.mul a a) (cf K L 0)))
    lib_ring
  | m + 1 => by
    show K.add (K.add (cf K L (m + 3)) (K.neg (K.mul (K.neg a) (cf K L (m + 2))))) (K.neg (K.mul a (K.add (cf K L (m + 2)) (K.neg (K.mul (K.neg a) (cf K L (m + 1))))))) = K.add (cf K L (m + 3)) (K.neg (K.mul (K.mul a a) (cf K L (m + 1))))
    lib_ring

theorem cf1 (a : R) (L : List R) : cf K (a :: K.neg a :: L) 1 = cf K L 1 := by
  show K.add (K.add (cf K L 1) (K.neg (K.mul (K.neg a) (cf K L 0)))) (K.neg (K.mul a (cf K L 0))) = cf K L 1
  lib_ring

theorem cf_il : ∀ (l : List R) (k : Nat), cf K (il K l) (2 * k) = cf K (sq K l) k ∧ cf K (il K l) (2 * k + 1) = K.zero
  | [], 0 => ⟨rfl, rfl⟩
  | [], _ + 1 => ⟨rfl, rfl⟩
  | a :: l, 0 => ⟨(cf_il l 0).1, by show cf K (a :: K.neg a :: il K l) 1 = _; rw [cf1]; exact (cf_il l 0).2⟩
  | a :: l, k + 1 => by
    constructor
    · rw [show 2 * (k + 1) = 2 * k + 2 by rfl]
      show cf K (a :: K.neg a :: il K l) (2 * k + 2) = K.add (cf K (sq K l) (k + 1)) (K.neg (K.mul (K.mul a a) (cf K (sq K l) k)))
      rw [cf2, show 2 * k + 2 = 2 * (k + 1) by rfl, (cf_il l (k + 1)).1, (cf_il l k).1]
    · rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by rfl]
      show cf K (a :: K.neg a :: il K l) ((2 * k + 1) + 2) = K.zero
      rw [cf2, show (2 * k + 1) + 2 = 2 * (k + 1) + 1 by rfl, (cf_il l (k + 1)).2, (cf_il l k).2, DetChain.mul_zero]
      lib_ring

/-- **Π(1 − α X)(1 + α X) = Π(1 − α² X²).** -/
theorem cf_il_even (l : List R) (k : Nat) : cf K (il K l) (2 * k) = cf K (sq K l) k := (cf_il K l k).1

theorem cf_ext_cons (a : R) (L1 L2 : List R) (h : ∀ k, cf K L1 k = cf K L2 k) : ∀ k, cf K (a :: L1) k = cf K (a :: L2) k
  | 0 => h 0
  | k + 1 => by
    show K.add (cf K L1 (k + 1)) (K.neg (K.mul a (cf K L1 k))) = K.add (cf K L2 (k + 1)) (K.neg (K.mul a (cf K L2 k)))
    rw [h, h]

theorem cf_swap (a b : R) (L : List R) : ∀ k, cf K (a :: b :: L) k = cf K (b :: a :: L) k
  | 0 => rfl
  | 1 => by
    show K.add (K.add (cf K L 1) (K.neg (K.mul b (cf K L 0)))) (K.neg (K.mul a (cf K L 0)))
      = K.add (K.add (cf K L 1) (K.neg (K.mul a (cf K L 0)))) (K.neg (K.mul b (cf K L 0)))
    lib_ring
  | k + 2 => by
    show K.add (K.add (cf K L (k + 2)) (K.neg (K.mul b (cf K L (k + 1))))) (K.neg (K.mul a (K.add (cf K L (k + 1)) (K.neg (K.mul b (cf K L k))))))
      = K.add (K.add (cf K L (k + 2)) (K.neg (K.mul a (cf K L (k + 1))))) (K.neg (K.mul b (K.add (cf K L (k + 1)) (K.neg (K.mul a (cf K L k))))))
    lib_ring

/-- moving one datum to the front does not change the coefficients. -/
theorem cf_move (a : R) : ∀ (l1 l2 : List R) (k : Nat), cf K (l1 ++ a :: l2) k = cf K (a :: (l1 ++ l2)) k
  | [], _, _ => rfl
  | b :: l1, l2, k => by
    show cf K (b :: (l1 ++ a :: l2)) k = cf K (a :: b :: (l1 ++ l2)) k
    rw [cf_ext_cons K b _ _ (fun k => cf_move a l1 l2 k) k, cf_swap]

theorem cf_il_app : ∀ (l : List R) (k : Nat), cf K (il K l) k = cf K (l ++ l.map K.neg) k
  | [], _ => rfl
  | a :: l, k => by
    show cf K (a :: K.neg a :: il K l) k = cf K (a :: (l ++ K.neg a :: l.map K.neg)) k
    apply cf_ext_cons
    intro k
    rw [cf_move]
    apply cf_ext_cons
    exact cf_il_app l

theorem map_neg (l : List R) : l.map K.neg = l.map (K.mul (K.neg K.one)) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    show K.neg a :: l.map K.neg = K.mul (K.neg K.one) a :: l.map (K.mul (K.neg K.one))
    rw [ih, show K.mul (K.neg K.one) a = K.neg a by lib_ring]

/-- **Local base change for GL_n**: cf(α_i²)_k = Σ_{i+j=2k} c_i (−1)^j c_j. -/
theorem base_change_gln (l : List R) (k : Nat) :
    cf K (sq K l) k = conv K (cf K l) (fun j => K.mul (pw K (K.neg K.one) j) (cf K l j)) (2 * k) := by
  rw [← cf_il_even, cf_il_app, cf_append, map_neg]
  exact conv_ext K _ _ _ (fun j => cf_scale K (K.neg K.one) l j) _

end BaseChangeGLn

#print axioms BaseChangeGLn.cf2
#print axioms BaseChangeGLn.cf1
#print axioms BaseChangeGLn.cf_il
#print axioms BaseChangeGLn.cf_il_even
#print axioms BaseChangeGLn.cf_ext_cons
#print axioms BaseChangeGLn.cf_swap
#print axioms BaseChangeGLn.cf_move
#print axioms BaseChangeGLn.cf_il_app
#print axioms BaseChangeGLn.map_neg
#print axioms BaseChangeGLn.base_change_gln
