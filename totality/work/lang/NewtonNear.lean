/-
  lang/NewtonNear — the Newton sequence stays near its start (LGL P2d-0, T4, K7c, MG9d-3c-3h: distinct root
  sequences of the layer polynomial from distinct picked conjugates, toward Tower.galois). For the Newton sequence
  of lang/HenselRootC.seqR (any commutative ring), the error term of the next state is
      e′ = −e d + Q (e (e u u)) X = e · (−d + Q (e u u) X)
  so if the starting error is a multiple of T, every error e_k is (e_mult; err_step). Since
  a_(k+1) − a_k = −(Q_k (c l))(e_k u) (HenselRootC.seqR_diff), every point a_k is the start plus a multiple of
  (c l) T (near). With c = ℓ^δ, l = ℓ and a start that is a root modulo ℓ^(2δ+1+t) (so e₀ = ℓ^t e), the sequence
  stays within ℓ^(δ+1+t) of its start.
    err_step, sub_add', e_mult, near
  Lean 4 core plus lang/HenselRootC; proofs by hand (lib_ring), no axioms.
-/
import lang.HenselRootC
import lib.RingTac

namespace NewtonNear

open DetChain LibRing LibPoly HenselPoly HenselRootC

section
variable {R : Type} (K : CRing R)

/-- the new error is the old one times a factor. -/
theorem err_step (E D Q Xv u T z : R) (hE : E = K.mul T z) :
    K.add (K.neg (K.mul E D)) (K.mul Q (K.mul (K.mul E (K.mul E (K.mul u u))) Xv))
      = K.mul T (K.add (K.neg (K.mul z D)) (K.mul Q (K.mul (K.mul z (K.mul E (K.mul u u))) Xv))) := by
  subst hE
  lib_ring

theorem sub_add' (x y w : R) (h : sub K x y = w) : x = K.add y w := by
  rw [← h]
  show x = K.add y (K.add x (K.neg y))
  lib_ring

/-- **every error is a multiple of T if the first one is.** -/
theorem e_mult (p : List R) (u c l t Q0 T : R) (st0 : R × R × R × R)
    (h0 : Exists fun e0 : R => st0.2.1 = K.mul T e0) :
    ∀ k, Exists fun z : R => (seqR K p u c l t Q0 st0 k).2.1 = K.mul T z
  | 0 => h0
  | k + 1 => by
    obtain ⟨z, hz⟩ := e_mult p u c l t Q0 T st0 h0 k
    exact ⟨_, err_step K _ _ _ _ u T z hz⟩

/-- **every point of the Newton sequence is the start plus a multiple of (c l) T.** -/
theorem near (p : List R) (u c l t Q0 T : R) (st0 : R × R × R × R)
    (h0 : Exists fun e0 : R => st0.2.1 = K.mul T e0) :
    ∀ k, Exists fun y : R => (seqR K p u c l t Q0 st0 k).1 = K.add st0.1 (K.mul (K.mul (K.mul c l) T) y)
  | 0 => ⟨K.zero, by
      show st0.1 = K.add st0.1 (K.mul (K.mul (K.mul c l) T) K.zero)
      lib_ring⟩
  | k + 1 => by
    obtain ⟨y, hy⟩ := near p u c l t Q0 T st0 h0 k
    obtain ⟨z, hz⟩ := e_mult K p u c l t Q0 T st0 h0 k
    have ha := sub_add' K _ _ _ (seqR_diff K p u c l t Q0 st0 k)
    rw [hz, hy] at ha
    refine ⟨K.add y (K.neg (K.mul (K.mul Q0 (pw K l k)) (K.mul z u))), ?_⟩
    rw [ha]
    lib_ring

end

end NewtonNear

#print axioms NewtonNear.err_step
#print axioms NewtonNear.sub_add'
#print axioms NewtonNear.e_mult
#print axioms NewtonNear.near
