/-
  ns/CFKernel.lean — T37 cycle 37: the algebraic heart of Constantin–Fefferman (route R3).

  Lean 4 core plus NSChain (CRing, Cone, Le) and tools/RingNorm (the normaliser).

  The vortex-stretching integrand of the Biot–Savart law is (ê·ξ(x)) det(ê, ξ(x+y), ξ(x)); it vanishes
  when the directions are parallel and is bounded by the sine of their angle. In every ordered
  commutative ring:
    semi             (a·b)² + Σ_cyc[(a₂b₃)² + (a₃b₂)²] = (a·a)(b·b) + 2Σ_cyc (a₂b₃)(a₃b₂)   (normaliser)
    sq_sub           (x − y)² + 2xy = x² + y²
    lagrange3        (a·b)² + |a × b|² = (a·a)(b·b)                               (3D Lagrange identity)
    cauchy_schwarz3  (a·b)² ≤ (a·a)(b·b)
    triple_bound     ê·ê = 1, ξ·ξ = 1, w = η × ξ:  (ê·ξ)² (ê·w)² ≤ w·w = |η × ξ|²
                     — the squared stretching kernel is at most sin²∠(η, ξ) for unit η
  With the Beirão da Veiga–Berselli condition |sin∠(ξ(x+y), ξ(x))| ≤ ρ|y|^{1/2}, this is what turns the
  kernel |y|^{-3} into the integrable |y|^{-5/2} (R3; measured quotient: NS_MAP R3-meas2).
-/
import NSChain
import tools.RingNorm

namespace CFKernel
open DetChain NSChain RingNorm

def x1 := PE.var 0
def x2 := PE.var 1
def x3 := PE.var 2
def y1 := PE.var 3
def y2 := PE.var 4
def y3 := PE.var 5
def d (p q r s t w : PE) : PE := .add (.add (.mul p s) (.mul q t)) (.mul r w)
def sq (e : PE) : PE := .mul e e
def LHS : PE := .add (sq (d x1 x2 x3 y1 y2 y3))
  (.add (.add (.add (sq (.mul x2 y3)) (sq (.mul x3 y2))) (.add (sq (.mul x3 y1)) (sq (.mul x1 y3))))
    (.add (sq (.mul x1 y2)) (sq (.mul x2 y1))))
def RHS : PE := .add (.mul (d x1 x2 x3 x1 x2 x3) (d y1 y2 y3 y1 y2 y3))
  (.add (.add (.add (.mul (.mul x2 y3) (.mul x3 y2)) (.mul (.mul x2 y3) (.mul x3 y2)))
      (.add (.mul (.mul x3 y1) (.mul x1 y3)) (.mul (.mul x3 y1) (.mul x1 y3))))
    (.add (.mul (.mul x1 y2) (.mul x2 y1)) (.mul (.mul x1 y2) (.mul x2 y1))))
theorem chk : nf LHS = nf RHS := rfl

section Ring
variable {R : Type} (K : CRing R)

structure V (R : Type) where
  x : R
  y : R
  z : R

def rho (a b : V R) (i : Nat) : R :=
  match i with
  | 0 => a.x | 1 => a.y | 2 => a.z | 3 => b.x | 4 => b.y | _ => b.z

def dot (a b : V R) : R := K.add (K.add (K.mul a.x b.x) (K.mul a.y b.y)) (K.mul a.z b.z)
def sub (u v : R) : R := K.add u (K.neg v)
def cross (a b : V R) : V R :=
  ⟨sub K (K.mul a.y b.z) (K.mul a.z b.y), sub K (K.mul a.z b.x) (K.mul a.x b.z),
   sub K (K.mul a.x b.y) (K.mul a.y b.x)⟩

theorem semi (a b : V R) :
    K.add (K.mul (dot K a b) (dot K a b))
      (K.add (K.add (K.add (K.mul (K.mul a.y b.z) (K.mul a.y b.z)) (K.mul (K.mul a.z b.y) (K.mul a.z b.y)))
        (K.add (K.mul (K.mul a.z b.x) (K.mul a.z b.x)) (K.mul (K.mul a.x b.z) (K.mul a.x b.z))))
        (K.add (K.mul (K.mul a.x b.y) (K.mul a.x b.y)) (K.mul (K.mul a.y b.x) (K.mul a.y b.x))))
    = K.add (K.mul (dot K a a) (dot K b b))
      (K.add (K.add (K.add (K.mul (K.mul a.y b.z) (K.mul a.z b.y)) (K.mul (K.mul a.y b.z) (K.mul a.z b.y)))
        (K.add (K.mul (K.mul a.z b.x) (K.mul a.x b.z)) (K.mul (K.mul a.z b.x) (K.mul a.x b.z))))
        (K.add (K.mul (K.mul a.x b.y) (K.mul a.y b.x)) (K.mul (K.mul a.x b.y) (K.mul a.y b.x)))) :=
  norm_sound K (rho a b) LHS RHS chk

theorem sq_sub (u v : R) :
    K.add (K.mul (sub K u v) (sub K u v)) (K.add (K.mul u v) (K.mul u v)) = K.add (K.mul u u) (K.mul v v) := by
  unfold sub
  rw [right_distrib K, K.distrib, K.distrib, mul_neg' K, neg_mul_left K, neg_mul_left K, mul_neg' K,
    neg_neg' K, K.mul_comm v u]
  generalize K.mul u u = A
  generalize K.mul u v = B
  generalize K.mul v v = C
  -- (A + −B) + (−B + C) + (B + B) = A + C
  rw [add_mid4 K, K.add_assoc, K.add_assoc, ← K.add_assoc (K.neg B) B, add_neg' K, K.zero_add,
    K.add_comm (K.neg B) C, K.add_assoc C, add_neg' K, add_zero']

def crossSq (a b : V R) : R :=
  K.add (K.add (K.mul (cross K a b).x (cross K a b).x) (K.mul (cross K a b).y (cross K a b).y))
    (K.mul (cross K a b).z (cross K a b).z)

/-- **3D Lagrange identity.** -/
theorem lagrange3 (a b : V R) :
    K.add (K.mul (dot K a b) (dot K a b)) (crossSq K a b) = K.mul (dot K a a) (dot K b b) := by
  have h := semi K a b
  -- S = crossSq + T (componentwise sq_sub)
  have hS : K.add (K.add (K.add (K.mul (K.mul a.y b.z) (K.mul a.y b.z)) (K.mul (K.mul a.z b.y) (K.mul a.z b.y)))
        (K.add (K.mul (K.mul a.z b.x) (K.mul a.z b.x)) (K.mul (K.mul a.x b.z) (K.mul a.x b.z))))
        (K.add (K.mul (K.mul a.x b.y) (K.mul a.x b.y)) (K.mul (K.mul a.y b.x) (K.mul a.y b.x)))
      = K.add (crossSq K a b)
        (K.add (K.add (K.add (K.mul (K.mul a.y b.z) (K.mul a.z b.y)) (K.mul (K.mul a.y b.z) (K.mul a.z b.y)))
        (K.add (K.mul (K.mul a.z b.x) (K.mul a.x b.z)) (K.mul (K.mul a.z b.x) (K.mul a.x b.z))))
        (K.add (K.mul (K.mul a.x b.y) (K.mul a.y b.x)) (K.mul (K.mul a.x b.y) (K.mul a.y b.x)))) := by
    unfold crossSq cross
    show _ = K.add (K.add (K.add (K.mul (sub K (K.mul a.y b.z) (K.mul a.z b.y)) (sub K (K.mul a.y b.z) (K.mul a.z b.y)))
        (K.mul (sub K (K.mul a.z b.x) (K.mul a.x b.z)) (sub K (K.mul a.z b.x) (K.mul a.x b.z))))
        (K.mul (sub K (K.mul a.x b.y) (K.mul a.y b.x)) (sub K (K.mul a.x b.y) (K.mul a.y b.x)))) _
    rw [← sq_sub K (K.mul a.y b.z) (K.mul a.z b.y), ← sq_sub K (K.mul a.z b.x) (K.mul a.x b.z),
      ← sq_sub K (K.mul a.x b.y) (K.mul a.y b.x)]
    generalize K.mul (sub K (K.mul a.y b.z) (K.mul a.z b.y)) (sub K (K.mul a.y b.z) (K.mul a.z b.y)) = S1
    generalize K.mul (sub K (K.mul a.z b.x) (K.mul a.x b.z)) (sub K (K.mul a.z b.x) (K.mul a.x b.z)) = S2
    generalize K.mul (sub K (K.mul a.x b.y) (K.mul a.y b.x)) (sub K (K.mul a.x b.y) (K.mul a.y b.x)) = S3
    generalize K.add (K.mul (K.mul a.y b.z) (K.mul a.z b.y)) (K.mul (K.mul a.y b.z) (K.mul a.z b.y)) = T1
    generalize K.add (K.mul (K.mul a.z b.x) (K.mul a.x b.z)) (K.mul (K.mul a.z b.x) (K.mul a.x b.z)) = T2
    generalize K.add (K.mul (K.mul a.x b.y) (K.mul a.y b.x)) (K.mul (K.mul a.x b.y) (K.mul a.y b.x)) = T3
    rw [add_mid4 K (K.add S1 S2) S3 (K.add T1 T2) T3, add_mid4 K S1 S2 T1 T2]
  rw [hS, ← K.add_assoc] at h
  exact add_cancel_left K _ _ _ (by rw [K.add_comm _ (K.add _ (crossSq K a b)), h, K.add_comm])

theorem crossSq_nn (P : Cone K) (a b : V R) : P.nn (crossSq K a b) :=
  P.nn_add _ _ (P.nn_add _ _ (P.nn_sq _) (P.nn_sq _)) (P.nn_sq _)

/-- **Cauchy–Schwarz in 3D.** -/
theorem cauchy_schwarz3 (P : Cone K) (a b : V R) :
    Le K P (K.mul (dot K a b) (dot K a b)) (K.mul (dot K a a) (dot K b b)) :=
  ⟨crossSq K a b, crossSq_nn K P a b, lagrange3 K a b⟩

/-- **The stretching kernel is bounded by the angle.** For unit ê, ξ and w = η × ξ:
    (ê·ξ)² (ê·w)² ≤ w·w. -/
theorem triple_bound (P : Cone K) (e xi eta : V R) (he : dot K e e = K.one) (hxi : dot K xi xi = K.one) :
    Le K P (K.mul (K.mul (dot K e xi) (dot K e xi)) (K.mul (dot K e (cross K eta xi)) (dot K e (cross K eta xi))))
      (dot K (cross K eta xi) (cross K eta xi)) := by
  let w := cross K eta xi
  have c1 := cauchy_schwarz3 K P e xi
  rw [he, hxi, K.one_mul] at c1
  have c2 := cauchy_schwarz3 K P e w
  rw [he, K.one_mul] at c2
  -- X ≤ 1, Y ≤ Z, X ≥ 0 ⇒ X·Y ≤ X·Z ≤ Z
  cases c1 with
  | intro d1 h1 =>
    cases c2 with
    | intro d2 h2 =>
      -- X Y + (X d2 + d1 Z) = Z
      refine ⟨K.add (K.mul (K.mul (dot K e xi) (dot K e xi)) d2) (K.mul d1 (dot K w w)),
        P.nn_add _ _ (P.nn_mul _ _ (P.nn_sq _) h2.1) (P.nn_mul _ _ h1.1 (by
          show P.nn (dot K w w)
          unfold dot
          exact P.nn_add _ _ (P.nn_add _ _ (P.nn_sq _) (P.nn_sq _)) (P.nn_sq _))), ?_⟩
      rw [← K.add_assoc, ← K.distrib, h2.2, ← right_distrib K, h1.2, K.one_mul]

end Ring

end CFKernel

#print axioms CFKernel.chk
#print axioms CFKernel.semi
#print axioms CFKernel.sq_sub
#print axioms CFKernel.lagrange3
#print axioms CFKernel.crossSq_nn
#print axioms CFKernel.cauchy_schwarz3
#print axioms CFKernel.triple_bound
