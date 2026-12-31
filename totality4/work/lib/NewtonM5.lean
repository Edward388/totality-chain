/-
  lib/NewtonM5.lean — T46 shared library (G1030): Newton's inequality for five variables, k = 2.

  Ordered commutative ring (YMChain.ORing) with 1 ≠ 0, no sign assumptions:
    newton5_2      2 e₁ e₃ ≤ e₂²             (Newton, m = 5, k = 2: (e₂/10)² ≥ (e₁/5)(e₃/10))
  Certificate (found numerically by least squares over a symmetric ansatz, checked by lib_ringz):
    162 (e₂² − 2e₁e₃) = Σ_{i<j} [16 ((x_i−x_j) t_{ij})² + 6 Σ_{a ∉ {i,j}} ((x_i−x_j) x_a)²]
                         + 5 Σ_{disjoint {i,j}, {k,l}} ((x_i−x_j)(x_k−x_l))²,
  t_{ij} the sum of the three other variables (55 weighted squares).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.NewtonIneq3
import lib.RingZ

namespace LibNewtonM5
open DetChain LibRing LibCS LibGron YMChain LibNewtonIneq3 LibPascalLC LibLCHeat

variable {R : Type} (K : CRing R) (O : ORing K)

def e1 (a b c d f : R) : R := (K.add (K.add (K.add (K.add a b) c) d) f)
def e2 (a b c d f : R) : R := (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.mul a b) (K.mul a c)) (K.mul a d)) (K.mul a f)) (K.mul b c)) (K.mul b d)) (K.mul b f)) (K.mul c d)) (K.mul c f)) (K.mul d f))
def e3 (a b c d f : R) : R := (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.mul (K.mul a b) c) (K.mul (K.mul a b) d)) (K.mul (K.mul a b) f)) (K.mul (K.mul a c) d)) (K.mul (K.mul a c) f)) (K.mul (K.mul a d) f)) (K.mul (K.mul b c) d)) (K.mul (K.mul b c) f)) (K.mul (K.mul b d) f)) (K.mul (K.mul c d) f))

theorem nn_term (m : Nat) (q : R) : O.le K.zero (K.mul (castN K m) (K.mul q q)) :=
  O.mul_nonneg _ _ (castN_nonneg K O m) (by lib_o_sos K O [q] [])

theorem nn_add {x y : R} (hx : O.le K.zero x) (hy : O.le K.zero y) : O.le K.zero (K.add x y) :=
  congr_le K O (show K.add K.zero K.zero = K.zero by lib_ring) rfl (O.add_le_add _ _ _ _ hx hy)

include O in
theorem castN_succ_ne_zero (h10 : K.one ≠ K.zero) (n : Nat) : castN K (n + 1) ≠ K.zero :=
  add_ne_zero_nn K O K.one (castN K n) (zero_le_one K O) (castN_nonneg K O n) h10

/-- **Newton's inequality for five variables, k = 2.** -/
theorem newton5_2 (h10 : K.one ≠ K.zero) (a b c d f : R) :
    O.le (K.mul (two K) (K.mul (e1 K a b c d f) (e3 K a b c d f))) (K.mul (e2 K a b c d f) (e2 K a b c d f)) := by
  have hS : O.le K.zero (K.add (K.mul (castN K 16) (K.mul (K.mul (sub K a b) (K.add (K.add c d) f)) (K.mul (sub K a b) (K.add (K.add c d) f))))
    (K.add (K.mul (castN K 6) (K.mul (K.mul (sub K a b) c) (K.mul (sub K a b) c)))
    (K.add (K.mul (castN K 6) (K.mul (K.mul (sub K a b) d) (K.mul (sub K a b) d)))
    (K.add (K.mul (castN K 6) (K.mul (K.mul (sub K a b) f) (K.mul (sub K a b) f)))
    (K.add (K.mul (castN K 16) (K.mul (K.mul (sub K a c) (K.add (K.add b d) f)) (K.mul (sub K a c) (K.add (K.add b d) f))))
    (K.add (K.mul (castN K 6) (K.mul (K.mul (sub K a c) b) (K.mul (sub K a c) b)))
    (K.add (K.mul (castN K 6) (K.mul (K.mul (sub K a c) d) (K.mul (sub K a c) d)))
    (K.add (K.mul (castN K 6) (K.mul (K.mul (sub K a c) f) (K.mul (sub K a c) f)))
    (K.add (K.mul (castN K 16) (K.mul (K.mul (sub K a d) (K.add (K.add b c) f)) (K.mul (sub K a d) (K.add (K.add b c) f))))
    (K.add (K.mul (castN K 6) (K.mul (K.mul (sub K a d) b) (K.mul (sub K a d) b)))
    (K.add (K.mul (castN K 6) (K.mul (K.mul (sub K a d) c) (K.mul (sub K a d) c)))
    (K.add (K.mul (castN K 6) (K.mul (K.mul (sub K a d) f) (K.mul (sub K a d) f)))
    (K.add (K.mul (castN K 16) (K.mul (K.mul (sub K a f) (K.add (K.add b c) d)) (K.mul (sub K a f) (K.add (K.add b c) d))))
    (K.add (K.mul (castN K 6) (K.mul (K.mul (sub K a f) b) (K.mul (sub K a f) b)))
    (K.add (K.mul (castN K 6) (K.mul (K.mul (sub K a f) c) (K.mul (sub K a f) c)))
    (K.add (K.mul (castN K 6) (K.mul (K.mul (sub K a f) d) (K.mul (sub K a f) d)))
    (K.add (K.mul (castN K 16) (K.mul (K.mul (sub K b c) (K.add (K.add a d) f)) (K.mul (sub K b c) (K.add (K.add a d) f))))
    (K.add (K.mul (castN K 6) (K.mul (K.mul (sub K b c) a) (K.mul (sub K b c) a)))
    (K.add (K.mul (castN K 6) (K.mul (K.mul (sub K b c) d) (K.mul (sub K b c) d)))
    (K.add (K.mul (castN K 6) (K.mul (K.mul (sub K b c) f) (K.mul (sub K b c) f)))
    (K.add (K.mul (castN K 16) (K.mul (K.mul (sub K b d) (K.add (K.add a c) f)) (K.mul (sub K b d) (K.add (K.add a c) f))))
    (K.add (K.mul (castN K 6) (K.mul (K.mul (sub K b d) a) (K.mul (sub K b d) a)))
    (K.add (K.mul (castN K 6) (K.mul (K.mul (sub K b d) c) (K.mul (sub K b d) c)))
    (K.add (K.mul (castN K 6) (K.mul (K.mul (sub K b d) f) (K.mul (sub K b d) f)))
    (K.add (K.mul (castN K 16) (K.mul (K.mul (sub K b f) (K.add (K.add a c) d)) (K.mul (sub K b f) (K.add (K.add a c) d))))
    (K.add (K.mul (castN K 6) (K.mul (K.mul (sub K b f) a) (K.mul (sub K b f) a)))
    (K.add (K.mul (castN K 6) (K.mul (K.mul (sub K b f) c) (K.mul (sub K b f) c)))
    (K.add (K.mul (castN K 6) (K.mul (K.mul (sub K b f) d) (K.mul (sub K b f) d)))
    (K.add (K.mul (castN K 16) (K.mul (K.mul (sub K c d) (K.add (K.add a b) f)) (K.mul (sub K c d) (K.add (K.add a b) f))))
    (K.add (K.mul (castN K 6) (K.mul (K.mul (sub K c d) a) (K.mul (sub K c d) a)))
    (K.add (K.mul (castN K 6) (K.mul (K.mul (sub K c d) b) (K.mul (sub K c d) b)))
    (K.add (K.mul (castN K 6) (K.mul (K.mul (sub K c d) f) (K.mul (sub K c d) f)))
    (K.add (K.mul (castN K 16) (K.mul (K.mul (sub K c f) (K.add (K.add a b) d)) (K.mul (sub K c f) (K.add (K.add a b) d))))
    (K.add (K.mul (castN K 6) (K.mul (K.mul (sub K c f) a) (K.mul (sub K c f) a)))
    (K.add (K.mul (castN K 6) (K.mul (K.mul (sub K c f) b) (K.mul (sub K c f) b)))
    (K.add (K.mul (castN K 6) (K.mul (K.mul (sub K c f) d) (K.mul (sub K c f) d)))
    (K.add (K.mul (castN K 16) (K.mul (K.mul (sub K d f) (K.add (K.add a b) c)) (K.mul (sub K d f) (K.add (K.add a b) c))))
    (K.add (K.mul (castN K 6) (K.mul (K.mul (sub K d f) a) (K.mul (sub K d f) a)))
    (K.add (K.mul (castN K 6) (K.mul (K.mul (sub K d f) b) (K.mul (sub K d f) b)))
    (K.add (K.mul (castN K 6) (K.mul (K.mul (sub K d f) c) (K.mul (sub K d f) c)))
    (K.add (K.mul (castN K 5) (K.mul (K.mul (sub K a b) (sub K c d)) (K.mul (sub K a b) (sub K c d))))
    (K.add (K.mul (castN K 5) (K.mul (K.mul (sub K a b) (sub K c f)) (K.mul (sub K a b) (sub K c f))))
    (K.add (K.mul (castN K 5) (K.mul (K.mul (sub K a b) (sub K d f)) (K.mul (sub K a b) (sub K d f))))
    (K.add (K.mul (castN K 5) (K.mul (K.mul (sub K a c) (sub K b d)) (K.mul (sub K a c) (sub K b d))))
    (K.add (K.mul (castN K 5) (K.mul (K.mul (sub K a c) (sub K b f)) (K.mul (sub K a c) (sub K b f))))
    (K.add (K.mul (castN K 5) (K.mul (K.mul (sub K a c) (sub K d f)) (K.mul (sub K a c) (sub K d f))))
    (K.add (K.mul (castN K 5) (K.mul (K.mul (sub K a d) (sub K b c)) (K.mul (sub K a d) (sub K b c))))
    (K.add (K.mul (castN K 5) (K.mul (K.mul (sub K a d) (sub K b f)) (K.mul (sub K a d) (sub K b f))))
    (K.add (K.mul (castN K 5) (K.mul (K.mul (sub K a d) (sub K c f)) (K.mul (sub K a d) (sub K c f))))
    (K.add (K.mul (castN K 5) (K.mul (K.mul (sub K a f) (sub K b c)) (K.mul (sub K a f) (sub K b c))))
    (K.add (K.mul (castN K 5) (K.mul (K.mul (sub K a f) (sub K b d)) (K.mul (sub K a f) (sub K b d))))
    (K.add (K.mul (castN K 5) (K.mul (K.mul (sub K a f) (sub K c d)) (K.mul (sub K a f) (sub K c d))))
    (K.add (K.mul (castN K 5) (K.mul (K.mul (sub K b c) (sub K d f)) (K.mul (sub K b c) (sub K d f))))
    (K.add (K.mul (castN K 5) (K.mul (K.mul (sub K b d) (sub K c f)) (K.mul (sub K b d) (sub K c f))))
    (K.mul (castN K 5) (K.mul (K.mul (sub K b f) (sub K c d)) (K.mul (sub K b f) (sub K c d)))))))))))))))))))))))))))))))))))))))))))))))))))))))))) :=
    (nn_add K O (nn_term K O 16 (K.mul (sub K a b) (K.add (K.add c d) f)))
    (nn_add K O (nn_term K O 6 (K.mul (sub K a b) c))
    (nn_add K O (nn_term K O 6 (K.mul (sub K a b) d))
    (nn_add K O (nn_term K O 6 (K.mul (sub K a b) f))
    (nn_add K O (nn_term K O 16 (K.mul (sub K a c) (K.add (K.add b d) f)))
    (nn_add K O (nn_term K O 6 (K.mul (sub K a c) b))
    (nn_add K O (nn_term K O 6 (K.mul (sub K a c) d))
    (nn_add K O (nn_term K O 6 (K.mul (sub K a c) f))
    (nn_add K O (nn_term K O 16 (K.mul (sub K a d) (K.add (K.add b c) f)))
    (nn_add K O (nn_term K O 6 (K.mul (sub K a d) b))
    (nn_add K O (nn_term K O 6 (K.mul (sub K a d) c))
    (nn_add K O (nn_term K O 6 (K.mul (sub K a d) f))
    (nn_add K O (nn_term K O 16 (K.mul (sub K a f) (K.add (K.add b c) d)))
    (nn_add K O (nn_term K O 6 (K.mul (sub K a f) b))
    (nn_add K O (nn_term K O 6 (K.mul (sub K a f) c))
    (nn_add K O (nn_term K O 6 (K.mul (sub K a f) d))
    (nn_add K O (nn_term K O 16 (K.mul (sub K b c) (K.add (K.add a d) f)))
    (nn_add K O (nn_term K O 6 (K.mul (sub K b c) a))
    (nn_add K O (nn_term K O 6 (K.mul (sub K b c) d))
    (nn_add K O (nn_term K O 6 (K.mul (sub K b c) f))
    (nn_add K O (nn_term K O 16 (K.mul (sub K b d) (K.add (K.add a c) f)))
    (nn_add K O (nn_term K O 6 (K.mul (sub K b d) a))
    (nn_add K O (nn_term K O 6 (K.mul (sub K b d) c))
    (nn_add K O (nn_term K O 6 (K.mul (sub K b d) f))
    (nn_add K O (nn_term K O 16 (K.mul (sub K b f) (K.add (K.add a c) d)))
    (nn_add K O (nn_term K O 6 (K.mul (sub K b f) a))
    (nn_add K O (nn_term K O 6 (K.mul (sub K b f) c))
    (nn_add K O (nn_term K O 6 (K.mul (sub K b f) d))
    (nn_add K O (nn_term K O 16 (K.mul (sub K c d) (K.add (K.add a b) f)))
    (nn_add K O (nn_term K O 6 (K.mul (sub K c d) a))
    (nn_add K O (nn_term K O 6 (K.mul (sub K c d) b))
    (nn_add K O (nn_term K O 6 (K.mul (sub K c d) f))
    (nn_add K O (nn_term K O 16 (K.mul (sub K c f) (K.add (K.add a b) d)))
    (nn_add K O (nn_term K O 6 (K.mul (sub K c f) a))
    (nn_add K O (nn_term K O 6 (K.mul (sub K c f) b))
    (nn_add K O (nn_term K O 6 (K.mul (sub K c f) d))
    (nn_add K O (nn_term K O 16 (K.mul (sub K d f) (K.add (K.add a b) c)))
    (nn_add K O (nn_term K O 6 (K.mul (sub K d f) a))
    (nn_add K O (nn_term K O 6 (K.mul (sub K d f) b))
    (nn_add K O (nn_term K O 6 (K.mul (sub K d f) c))
    (nn_add K O (nn_term K O 5 (K.mul (sub K a b) (sub K c d)))
    (nn_add K O (nn_term K O 5 (K.mul (sub K a b) (sub K c f)))
    (nn_add K O (nn_term K O 5 (K.mul (sub K a b) (sub K d f)))
    (nn_add K O (nn_term K O 5 (K.mul (sub K a c) (sub K b d)))
    (nn_add K O (nn_term K O 5 (K.mul (sub K a c) (sub K b f)))
    (nn_add K O (nn_term K O 5 (K.mul (sub K a c) (sub K d f)))
    (nn_add K O (nn_term K O 5 (K.mul (sub K a d) (sub K b c)))
    (nn_add K O (nn_term K O 5 (K.mul (sub K a d) (sub K b f)))
    (nn_add K O (nn_term K O 5 (K.mul (sub K a d) (sub K c f)))
    (nn_add K O (nn_term K O 5 (K.mul (sub K a f) (sub K b c)))
    (nn_add K O (nn_term K O 5 (K.mul (sub K a f) (sub K b d)))
    (nn_add K O (nn_term K O 5 (K.mul (sub K a f) (sub K c d)))
    (nn_add K O (nn_term K O 5 (K.mul (sub K b c) (sub K d f)))
    (nn_add K O (nn_term K O 5 (K.mul (sub K b d) (sub K c f)))
    (nn_term K O 5 (K.mul (sub K b f) (sub K c d)))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  apply O.pos_cancel _ _ (castN K 162) (castN_nonneg K O 162) (castN_succ_ne_zero K O h10 161)
  have eq : K.mul (K.mul (e2 K a b c d f) (e2 K a b c d f)) (castN K 162)
      = K.add (K.mul (K.mul (two K) (K.mul (e1 K a b c d f) (e3 K a b c d f))) (castN K 162)) (K.add (K.mul (castN K 16) (K.mul (K.mul (sub K a b) (K.add (K.add c d) f)) (K.mul (sub K a b) (K.add (K.add c d) f))))
    (K.add (K.mul (castN K 6) (K.mul (K.mul (sub K a b) c) (K.mul (sub K a b) c)))
    (K.add (K.mul (castN K 6) (K.mul (K.mul (sub K a b) d) (K.mul (sub K a b) d)))
    (K.add (K.mul (castN K 6) (K.mul (K.mul (sub K a b) f) (K.mul (sub K a b) f)))
    (K.add (K.mul (castN K 16) (K.mul (K.mul (sub K a c) (K.add (K.add b d) f)) (K.mul (sub K a c) (K.add (K.add b d) f))))
    (K.add (K.mul (castN K 6) (K.mul (K.mul (sub K a c) b) (K.mul (sub K a c) b)))
    (K.add (K.mul (castN K 6) (K.mul (K.mul (sub K a c) d) (K.mul (sub K a c) d)))
    (K.add (K.mul (castN K 6) (K.mul (K.mul (sub K a c) f) (K.mul (sub K a c) f)))
    (K.add (K.mul (castN K 16) (K.mul (K.mul (sub K a d) (K.add (K.add b c) f)) (K.mul (sub K a d) (K.add (K.add b c) f))))
    (K.add (K.mul (castN K 6) (K.mul (K.mul (sub K a d) b) (K.mul (sub K a d) b)))
    (K.add (K.mul (castN K 6) (K.mul (K.mul (sub K a d) c) (K.mul (sub K a d) c)))
    (K.add (K.mul (castN K 6) (K.mul (K.mul (sub K a d) f) (K.mul (sub K a d) f)))
    (K.add (K.mul (castN K 16) (K.mul (K.mul (sub K a f) (K.add (K.add b c) d)) (K.mul (sub K a f) (K.add (K.add b c) d))))
    (K.add (K.mul (castN K 6) (K.mul (K.mul (sub K a f) b) (K.mul (sub K a f) b)))
    (K.add (K.mul (castN K 6) (K.mul (K.mul (sub K a f) c) (K.mul (sub K a f) c)))
    (K.add (K.mul (castN K 6) (K.mul (K.mul (sub K a f) d) (K.mul (sub K a f) d)))
    (K.add (K.mul (castN K 16) (K.mul (K.mul (sub K b c) (K.add (K.add a d) f)) (K.mul (sub K b c) (K.add (K.add a d) f))))
    (K.add (K.mul (castN K 6) (K.mul (K.mul (sub K b c) a) (K.mul (sub K b c) a)))
    (K.add (K.mul (castN K 6) (K.mul (K.mul (sub K b c) d) (K.mul (sub K b c) d)))
    (K.add (K.mul (castN K 6) (K.mul (K.mul (sub K b c) f) (K.mul (sub K b c) f)))
    (K.add (K.mul (castN K 16) (K.mul (K.mul (sub K b d) (K.add (K.add a c) f)) (K.mul (sub K b d) (K.add (K.add a c) f))))
    (K.add (K.mul (castN K 6) (K.mul (K.mul (sub K b d) a) (K.mul (sub K b d) a)))
    (K.add (K.mul (castN K 6) (K.mul (K.mul (sub K b d) c) (K.mul (sub K b d) c)))
    (K.add (K.mul (castN K 6) (K.mul (K.mul (sub K b d) f) (K.mul (sub K b d) f)))
    (K.add (K.mul (castN K 16) (K.mul (K.mul (sub K b f) (K.add (K.add a c) d)) (K.mul (sub K b f) (K.add (K.add a c) d))))
    (K.add (K.mul (castN K 6) (K.mul (K.mul (sub K b f) a) (K.mul (sub K b f) a)))
    (K.add (K.mul (castN K 6) (K.mul (K.mul (sub K b f) c) (K.mul (sub K b f) c)))
    (K.add (K.mul (castN K 6) (K.mul (K.mul (sub K b f) d) (K.mul (sub K b f) d)))
    (K.add (K.mul (castN K 16) (K.mul (K.mul (sub K c d) (K.add (K.add a b) f)) (K.mul (sub K c d) (K.add (K.add a b) f))))
    (K.add (K.mul (castN K 6) (K.mul (K.mul (sub K c d) a) (K.mul (sub K c d) a)))
    (K.add (K.mul (castN K 6) (K.mul (K.mul (sub K c d) b) (K.mul (sub K c d) b)))
    (K.add (K.mul (castN K 6) (K.mul (K.mul (sub K c d) f) (K.mul (sub K c d) f)))
    (K.add (K.mul (castN K 16) (K.mul (K.mul (sub K c f) (K.add (K.add a b) d)) (K.mul (sub K c f) (K.add (K.add a b) d))))
    (K.add (K.mul (castN K 6) (K.mul (K.mul (sub K c f) a) (K.mul (sub K c f) a)))
    (K.add (K.mul (castN K 6) (K.mul (K.mul (sub K c f) b) (K.mul (sub K c f) b)))
    (K.add (K.mul (castN K 6) (K.mul (K.mul (sub K c f) d) (K.mul (sub K c f) d)))
    (K.add (K.mul (castN K 16) (K.mul (K.mul (sub K d f) (K.add (K.add a b) c)) (K.mul (sub K d f) (K.add (K.add a b) c))))
    (K.add (K.mul (castN K 6) (K.mul (K.mul (sub K d f) a) (K.mul (sub K d f) a)))
    (K.add (K.mul (castN K 6) (K.mul (K.mul (sub K d f) b) (K.mul (sub K d f) b)))
    (K.add (K.mul (castN K 6) (K.mul (K.mul (sub K d f) c) (K.mul (sub K d f) c)))
    (K.add (K.mul (castN K 5) (K.mul (K.mul (sub K a b) (sub K c d)) (K.mul (sub K a b) (sub K c d))))
    (K.add (K.mul (castN K 5) (K.mul (K.mul (sub K a b) (sub K c f)) (K.mul (sub K a b) (sub K c f))))
    (K.add (K.mul (castN K 5) (K.mul (K.mul (sub K a b) (sub K d f)) (K.mul (sub K a b) (sub K d f))))
    (K.add (K.mul (castN K 5) (K.mul (K.mul (sub K a c) (sub K b d)) (K.mul (sub K a c) (sub K b d))))
    (K.add (K.mul (castN K 5) (K.mul (K.mul (sub K a c) (sub K b f)) (K.mul (sub K a c) (sub K b f))))
    (K.add (K.mul (castN K 5) (K.mul (K.mul (sub K a c) (sub K d f)) (K.mul (sub K a c) (sub K d f))))
    (K.add (K.mul (castN K 5) (K.mul (K.mul (sub K a d) (sub K b c)) (K.mul (sub K a d) (sub K b c))))
    (K.add (K.mul (castN K 5) (K.mul (K.mul (sub K a d) (sub K b f)) (K.mul (sub K a d) (sub K b f))))
    (K.add (K.mul (castN K 5) (K.mul (K.mul (sub K a d) (sub K c f)) (K.mul (sub K a d) (sub K c f))))
    (K.add (K.mul (castN K 5) (K.mul (K.mul (sub K a f) (sub K b c)) (K.mul (sub K a f) (sub K b c))))
    (K.add (K.mul (castN K 5) (K.mul (K.mul (sub K a f) (sub K b d)) (K.mul (sub K a f) (sub K b d))))
    (K.add (K.mul (castN K 5) (K.mul (K.mul (sub K a f) (sub K c d)) (K.mul (sub K a f) (sub K c d))))
    (K.add (K.mul (castN K 5) (K.mul (K.mul (sub K b c) (sub K d f)) (K.mul (sub K b c) (sub K d f))))
    (K.add (K.mul (castN K 5) (K.mul (K.mul (sub K b d) (sub K c f)) (K.mul (sub K b d) (sub K c f))))
    (K.mul (castN K 5) (K.mul (K.mul (sub K b f) (sub K c d)) (K.mul (sub K b f) (sub K c d)))))))))))))))))))))))))))))))))))))))))))))))))))))))))) := by
    unfold two e1 e2 e3; lib_ringz
  rw [eq]
  exact congr_le K O (show K.add (K.mul (K.mul (two K) (K.mul (e1 K a b c d f) (e3 K a b c d f))) (castN K 162)) K.zero
      = K.mul (K.mul (two K) (K.mul (e1 K a b c d f) (e3 K a b c d f))) (castN K 162) by lib_ring) rfl
    (O.add_le_add _ _ _ _ (O.le_refl _) hS)

end LibNewtonM5

#print axioms LibNewtonM5.nn_term
#print axioms LibNewtonM5.newton5_2

#print axioms LibNewtonM5.nn_add
#print axioms LibNewtonM5.castN_succ_ne_zero
