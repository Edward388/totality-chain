/-
  lib/TlatAL.lean — T46 shared library: Atkin–Lehner matrices on lattice functions. For N = Q M and integers
  x, y, z, w with Q x w − y M z = 1, the matrix W_Q = [[Q x, y], [N z, Q w]] has determinant Q and normalises
  Gamma_0(N): W_Q γ = γ' W_Q with γ' = W_Q γ adj(W_Q) / Q ∈ Gamma_0(N) for γ ∈ Gamma_0(N) (the identity
  γ' W_Q − W_Q γ = W_Q γ (Q x w − y M z − 1) is a ring identity). W_Q² = Q γ'' with γ'' ∈ Gamma_0(N).
  (W_N of lib/TlatFricke is Q = N, M = 1, x = w = 0, y = −1, z = 1.)
    WQ, gq             W_Q and γ'
    al_move, al_g0     W_Q γ = γ' W_Q and γ' ∈ Gamma_0(N)
    al_G0              f Gamma_0(N)-invariant ⇒ f(W_Q ·) Gamma_0(N)-invariant
    al_sq, al_sq_g0    W_Q² = Q γ'' with γ'' ∈ Gamma_0(N)
    al_twice           f Gamma_0(N)-invariant ⇒ f(W_Q W_Q ω) = f(Q ω)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.TlatFricke

namespace LibTlatAL
open DetChain LibRing LibHamSplit LibSL2Elem LibSL2Z LibHeckeLattice LibGamma0 LibHeckePPs LibCastZ

section
variable (Q M x y z w : Int)

/-- The Atkin–Lehner matrix W_Q = [[Q x, y], [Q M z, Q w]]. -/
def WQ : M2 Int := ⟨Z.mul Q x, y, Z.mul (Z.mul Q M) z, Z.mul Q w⟩

/-- γ' = W_Q γ adj(W_Q) / Q for γ = [[a, b], [Q M c, d]]. -/
def gq (a b c d : Int) : M2 Int :=
  ⟨sub Z (sub Z (Z.add (Z.mul (Z.mul (Z.mul Q x) a) w) (Z.mul (Z.mul (Z.mul y (Z.mul Q M)) c) w))
      (Z.mul (Z.mul (Z.mul x b) (Z.mul Q M)) z)) (Z.mul (Z.mul (Z.mul y d) M) z),
   Z.add (sub Z (sub Z (Z.mul (Z.mul (Z.mul Q x) x) b) (Z.mul (Z.mul x a) y)) (Z.mul (Z.mul (Z.mul y y) M) c))
      (Z.mul (Z.mul x y) d),
   Z.mul (Z.mul Q M) (sub Z (sub Z (Z.add (Z.mul (Z.mul z a) w) (Z.mul (Z.mul (Z.mul Q w) w) c))
      (Z.mul (Z.mul (Z.mul z z) b) M)) (Z.mul (Z.mul w d) z)),
   Z.add (sub Z (Z.add (Z.mul (Z.mul (Z.mul (Z.mul Q M) z) b) x) (Z.mul (Z.mul (Z.mul Q w) d) x))
      (Z.mul (Z.mul (Z.mul M z) a) y)) (Z.neg (Z.mul (Z.mul (Z.mul w (Z.mul Q M)) c) y))⟩

theorem al_move (a b c d : Int) (h : sub Z (Z.mul (Z.mul Q x) w) (Z.mul (Z.mul y M) z) = Z.one) :
    mmul Z (WQ Q M x y z w) ⟨a, b, Z.mul (Z.mul Q M) c, d⟩ = mmul Z (gq Q M x y z w a b c d) (WQ Q M x y z w) := by
  apply m2_ext
  · show Z.add (Z.mul (Z.mul Q x) a) (Z.mul y (Z.mul (Z.mul Q M) c)) = _
    rw [show Z.add (Z.mul (Z.mul Q x) a) (Z.mul y (Z.mul (Z.mul Q M) c))
        = Z.mul (Z.add (Z.mul (Z.mul Q x) a) (Z.mul y (Z.mul (Z.mul Q M) c))) Z.one by lib_ring, ← h]
    simp only [mmul, gq, WQ]; lib_ring
  · show Z.add (Z.mul (Z.mul Q x) b) (Z.mul y d) = _
    rw [show Z.add (Z.mul (Z.mul Q x) b) (Z.mul y d) = Z.mul (Z.add (Z.mul (Z.mul Q x) b) (Z.mul y d)) Z.one by lib_ring, ← h]
    simp only [mmul, gq, WQ]; lib_ring
  · show Z.add (Z.mul (Z.mul (Z.mul Q M) z) a) (Z.mul (Z.mul Q w) (Z.mul (Z.mul Q M) c)) = _
    rw [show Z.add (Z.mul (Z.mul (Z.mul Q M) z) a) (Z.mul (Z.mul Q w) (Z.mul (Z.mul Q M) c))
        = Z.mul (Z.add (Z.mul (Z.mul (Z.mul Q M) z) a) (Z.mul (Z.mul Q w) (Z.mul (Z.mul Q M) c))) Z.one by lib_ring, ← h]
    simp only [mmul, gq, WQ]; lib_ring
  · show Z.add (Z.mul (Z.mul (Z.mul Q M) z) b) (Z.mul (Z.mul Q w) d) = _
    rw [show Z.add (Z.mul (Z.mul (Z.mul Q M) z) b) (Z.mul (Z.mul Q w) d)
        = Z.mul (Z.add (Z.mul (Z.mul (Z.mul Q M) z) b) (Z.mul (Z.mul Q w) d)) Z.one by lib_ring, ← h]
    simp only [mmul, gq, WQ]; lib_ring

theorem al_g0 (a b c d : Int) (h : sub Z (Z.mul (Z.mul Q x) w) (Z.mul (Z.mul y M) z) = Z.one)
    (hγ : G0 Z (Z.mul Q M) (⟨a, b, Z.mul (Z.mul Q M) c, d⟩ : M2 Int)) :
    G0 Z (Z.mul Q M) (gq Q M x y z w a b c d) := by
  refine ⟨?_, ⟨_, rfl⟩⟩
  have hdet : Z.add (Z.mul a d) (Z.neg (Z.mul b (Z.mul (Z.mul Q M) c))) = Z.one := hγ.1
  show Z.add (Z.mul (gq Q M x y z w a b c d).m00 (gq Q M x y z w a b c d).m11)
    (Z.neg (Z.mul (gq Q M x y z w a b c d).m01 (gq Q M x y z w a b c d).m10)) = Z.one
  calc _ = Z.mul (Z.mul (sub Z (Z.mul (Z.mul Q x) w) (Z.mul (Z.mul y M) z))
              (sub Z (Z.mul (Z.mul Q x) w) (Z.mul (Z.mul y M) z)))
            (Z.add (Z.mul a d) (Z.neg (Z.mul b (Z.mul (Z.mul Q M) c)))) := by simp only [gq]; lib_ring
    _ = Z.one := by rw [h, hdet]; lib_ring

/-- W_Q² = Q γ'' . -/
def gsq : M2 Int :=
  ⟨Z.add (Z.mul (Z.mul Q x) x) (Z.mul (Z.mul y M) z), Z.add (Z.mul x y) (Z.mul y w),
   Z.mul (Z.mul Q M) (Z.add (Z.mul z x) (Z.mul w z)), Z.add (Z.mul (Z.mul M z) y) (Z.mul (Z.mul Q w) w)⟩

theorem al_sq : mmul Z (WQ Q M x y z w) (WQ Q M x y z w)
    = ⟨Z.mul Q (gsq Q M x y z w).m00, Z.mul Q (gsq Q M x y z w).m01,
       Z.mul Q (gsq Q M x y z w).m10, Z.mul Q (gsq Q M x y z w).m11⟩ := by
  apply m2_ext <;> (simp only [mmul, gsq, WQ]; lib_ring)

theorem al_sq_g0 (h : sub Z (Z.mul (Z.mul Q x) w) (Z.mul (Z.mul y M) z) = Z.one) :
    G0 Z (Z.mul Q M) (gsq Q M x y z w) := by
  refine ⟨?_, ⟨_, rfl⟩⟩
  show Z.add (Z.mul (gsq Q M x y z w).m00 (gsq Q M x y z w).m11)
    (Z.neg (Z.mul (gsq Q M x y z w).m01 (gsq Q M x y z w).m10)) = Z.one
  calc _ = Z.mul (sub Z (Z.mul (Z.mul Q x) w) (Z.mul (Z.mul y M) z))
            (sub Z (Z.mul (Z.mul Q x) w) (Z.mul (Z.mul y M) z)) := by simp only [gsq]; lib_ring
    _ = Z.one := by rw [h]; lib_ring
end

section
variable {V : Type} (K : CRing V)

/-- **W_Q preserves Gamma_0(N)-invariance.** -/
theorem al_G0 (Q M x y z w : Int) (h : sub Z (Z.mul (Z.mul Q x) w) (Z.mul (Z.mul y M) z) = Z.one)
    (f : V × V → V) (hf : ∀ γ, G0 Z (Z.mul Q M) γ → ∀ ω, f (actC K γ ω) = f ω)
    (γ : M2 Int) (hγ : G0 Z (Z.mul Q M) γ) (ω : V × V) :
    f (actC K (WQ Q M x y z w) (actC K γ ω)) = f (actC K (WQ Q M x y z w) ω) := by
  obtain ⟨a, b, c, d⟩ := γ
  obtain ⟨k, hk⟩ := hγ.2
  have hk' : c = Z.mul (Z.mul Q M) k := hk
  subst hk'
  rw [← actC_mul, al_move Q M x y z w a b k d h, actC_mul]
  exact hf _ (al_g0 Q M x y z w a b k d h hγ) _

theorem act_scalarQ (Q : Int) (P : M2 Int) (ω : V × V) :
    actC K (⟨Z.mul Q P.m00, Z.mul Q P.m01, Z.mul Q P.m10, Z.mul Q P.m11⟩ : M2 Int) ω
      = scl K (castZ K Q) (actC K P ω) := by
  have c : ∀ u : Int, castZ K (Z.mul Q u) = K.mul (castZ K Q) (castZ K u) := fun u => castZ_mul K Q u
  refine Prod.ext ?_ ?_
  · show K.add (K.mul (castZ K (Z.mul Q P.m00)) ω.1) (K.mul (castZ K (Z.mul Q P.m01)) ω.2) = _
    rw [c, c]; simp only [scl, actC]; lib_ring
  · show K.add (K.mul (castZ K (Z.mul Q P.m10)) ω.1) (K.mul (castZ K (Z.mul Q P.m11)) ω.2) = _
    rw [c, c]; simp only [scl, actC]; lib_ring

/-- **W_Q twice**: f(W_Q W_Q ω) = f(Q ω) for Gamma_0(N)-invariant f. -/
theorem al_twice (Q M x y z w : Int) (h : sub Z (Z.mul (Z.mul Q x) w) (Z.mul (Z.mul y M) z) = Z.one)
    (f : V × V → V) (hf : ∀ γ, G0 Z (Z.mul Q M) γ → ∀ ω, f (actC K γ ω) = f ω) (ω : V × V) :
    f (actC K (WQ Q M x y z w) (actC K (WQ Q M x y z w) ω)) = f (scl K (castZ K Q) ω) := by
  rw [← actC_mul, al_sq, act_scalarQ]
  have e : ∀ u, f (scl K (castZ K Q) (actC K (gsq Q M x y z w) u)) = f (scl K (castZ K Q) u) := fun u => by
    rw [← LibTlatHomog.actC_scl]; exact hf _ (al_sq_g0 Q M x y z w h) _
  exact e ω
end

end LibTlatAL

#print axioms LibTlatAL.al_move
#print axioms LibTlatAL.al_g0
#print axioms LibTlatAL.al_sq
#print axioms LibTlatAL.al_sq_g0
#print axioms LibTlatAL.al_G0
#print axioms LibTlatAL.act_scalarQ
#print axioms LibTlatAL.al_twice
