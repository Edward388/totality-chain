/-
  lib/TlatEuler.lean — T46 shared library: for a lattice function f that is an eigenfunction of every T_(p^k)
  (p = q + 2 prime), invariant under the translations T^b and homogeneous, f(p ω) = c f(ω), the eigenvalues λ_k of
  T_(p^k) follow the degree-2 Euler-factor recursion of lib/Pow2.uw with t = λ_1 and d = p c (p c written Σ_{b<p} c):
    eigen_seq     λ_k f = u_k f for all k, u = (LibPow2.uw λ_1 (p c) k).1
    eigen_euler   (1 − λ_1 x + p c x²) Σ_{k<N} λ_k x^k f = (1 − u_N x^N + p c u_(N−1) x^(N+1)) f   (lib/EulerFactor2)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.HeckePPe
import lib.TlatOne
import lib.EulerFactor2

namespace LibTlatEuler
open DetChain LibRing LibSum LibSemi LibHeckeLattice LibHeckePPs LibPow2

variable {V : Type} (K : CRing V)

def pc (q : Nat) (c : V) : V := sum (toSemi K) (fun _ => c) (rng (q + 2))

section
variable (q : Nat) (hp : LibPrimePow.Prime (q + 2)) (e : Nat → Nat) (he : ∀ k, e k + 1 = (q + 2) ^ k)
  (f : V × V → V) (hfT : ∀ b ω, f (actC K (LibSL2Elem.e12 LibSL2Z.Z b) ω) = f ω)
  (c : V) (hc : ∀ ω, f (scl K (castZ K ((q + 2 : Nat) : Int)) ω) = K.mul c (f ω))
  (lam : Nat → V) (hl : ∀ k ω, Tlat K (e k) f ω = K.mul (lam k) (f ω))

theorem e_zero (he : ∀ k, e k + 1 = (q + 2) ^ k) : e 0 = 0 := Nat.succ.inj (he 0)

theorem e_one (he : ∀ k, e k + 1 = (q + 2) ^ k) : e 1 = q + 1 := Nat.succ.inj ((he 1).trans (Nat.one_mul (q + 2)))

theorem e_step (he : ∀ k, e k + 1 = (q + 2) ^ k) (k : Nat) : (q + 2) * (e k + 1) = e (k + 1) + 1 := by
  rw [he, he, Nat.pow_succ, Nat.mul_comm]

/-- **The eigenvalue sequence follows the Euler-factor recursion.** -/
theorem eigen_seq (hp : LibPrimePow.Prime (q + 2)) (he : ∀ k, e k + 1 = (q + 2) ^ k)
    (hfT : ∀ b ω, f (actC K (LibSL2Elem.e12 LibSL2Z.Z b) ω) = f ω)
    (hc : ∀ ω, f (scl K (castZ K ((q + 2 : Nat) : Int)) ω) = K.mul c (f ω))
    (hl : ∀ k ω, Tlat K (e k) f ω = K.mul (lam k) (f ω)) (ω : V × V) :
    ∀ k, K.mul (lam k) (f ω) = K.mul (uw K (lam 1) (pc K q c) k).1 (f ω) := by
  have l0 : K.mul (lam 0) (f ω) = f ω := by rw [← hl 0 ω, e_zero q e he]; exact LibTlatOne.tlat_one K f ω
  have step : ∀ k, K.mul (lam (k + 2)) (f ω)
      = K.add (K.mul (lam 1) (K.mul (lam (k + 1)) (f ω))) (K.neg (K.mul (pc K q c) (K.mul (lam k) (f ω)))) := fun k => by
    have h := LibHeckePPe.eigen_pp K q (e k) (e (k + 1)) (e (k + 2)) (e_step q e he k) (e_step q e he (k + 1))
      (LibPrimePowDiv.prime_of hp) (LibPrimePowDiv.hpp_pow hp (k + 2) (e (k + 2)) (he (k + 2)).symm) f hfT c (lam 1) (lam (k + 1))
      (lam (k + 2)) (lam k) hc (fun w => by rw [← e_one q e he]; exact hl 1 w) (hl (k + 1)) (hl (k + 2)) (hl k) ω
    have hs : sum (toSemi K) (fun _ => K.mul (K.mul c (lam k)) (f ω)) (rng (q + 2))
        = K.mul (pc K q c) (K.mul (lam k) (f ω)) := by
      unfold pc
      rw [show K.mul (sum (toSemi K) (fun _ => c) (rng (q + 2))) (K.mul (lam k) (f ω))
          = (toSemi K).mul (sum (toSemi K) (fun _ => c) (rng (q + 2))) (K.mul (lam k) (f ω)) from rfl, sum_mul]
      exact sum_ext (toSemi K) _ _ (fun _ => by show _ = K.mul c (K.mul (lam k) (f ω)); lib_ring) _
    rw [hs] at h
    calc K.mul (lam (k + 2)) (f ω)
        = K.add (K.add (K.mul (lam (k + 2)) (f ω)) (K.mul (pc K q c) (K.mul (lam k) (f ω))))
            (K.neg (K.mul (pc K q c) (K.mul (lam k) (f ω)))) := by lib_ring
      _ = _ := by rw [← h]; lib_ring
  have pair : ∀ k, K.mul (lam (k + 1)) (f ω) = K.mul (uw K (lam 1) (pc K q c) (k + 1)).1 (f ω)
      ∧ K.mul (lam k) (f ω) = K.mul (uw K (lam 1) (pc K q c) (k + 1)).2 (f ω) := fun k => by
    induction k with
    | zero =>
      refine ⟨?_, ?_⟩
      · show K.mul (lam 1) (f ω) = K.mul (K.add (K.mul (lam 1) K.one) (K.neg (K.mul (pc K q c) K.zero))) (f ω); lib_ring
      · show _ = K.mul K.one (f ω); rw [l0]; lib_ring
    | succ k ih =>
      refine ⟨?_, ih.1⟩
      rw [step k, ih.1, ih.2]
      show _ = K.mul (K.add (K.mul (lam 1) (uw K (lam 1) (pc K q c) (k + 1)).1)
        (K.neg (K.mul (pc K q c) (uw K (lam 1) (pc K q c) (k + 1)).2))) (f ω)
      lib_ring
  intro k
  cases k with
  | zero => rw [l0]; show _ = K.mul K.one (f ω); lib_ring
  | succ k => exact (pair k).1

/-- **Truncated Euler factor identity** for the Hecke eigenvalues at p. -/
theorem eigen_euler (hp : LibPrimePow.Prime (q + 2)) (he : ∀ k, e k + 1 = (q + 2) ^ k)
    (hfT : ∀ b ω, f (actC K (LibSL2Elem.e12 LibSL2Z.Z b) ω) = f ω)
    (hc : ∀ ω, f (scl K (castZ K ((q + 2 : Nat) : Int)) ω) = K.mul c (f ω))
    (hl : ∀ k ω, Tlat K (e k) f ω = K.mul (lam k) (f ω)) (ω : V × V) (x : V) (N : Nat) :
    K.mul (K.mul (LibEulerFactor2.F K (lam 1) (pc K q c) x)
        (sum (toSemi K) (fun k => K.mul (lam k) (LibRing.pw K x k)) (rng N))) (f ω)
      = K.mul (K.add (K.add K.one (K.neg (K.mul (uw K (lam 1) (pc K q c) N).1 (LibRing.pw K x N))))
          (K.mul (pc K q c) (K.mul (uw K (lam 1) (pc K q c) N).2 (LibRing.pw K x (N + 1))))) (f ω) := by
  rw [← LibEulerFactor2.gen_u K (lam 1) (pc K q c) x N]
  have hs : ∀ (g : Nat → V), K.mul (sum (toSemi K) (fun k => K.mul (g k) (LibRing.pw K x k)) (rng N)) (f ω)
      = sum (toSemi K) (fun k => K.mul (LibRing.pw K x k) (K.mul (g k) (f ω))) (rng N) := fun g => by
    rw [show K.mul (sum (toSemi K) (fun k => K.mul (g k) (LibRing.pw K x k)) (rng N)) (f ω)
        = (toSemi K).mul (sum (toSemi K) (fun k => K.mul (g k) (LibRing.pw K x k)) (rng N)) (f ω) from rfl, sum_mul]
    exact sum_ext (toSemi K) _ _ (fun k => by
      show K.mul (K.mul (g k) (LibRing.pw K x k)) (f ω) = K.mul (LibRing.pw K x k) (K.mul (g k) (f ω)); lib_ring) _
  calc K.mul (K.mul (LibEulerFactor2.F K (lam 1) (pc K q c) x)
          (sum (toSemi K) (fun k => K.mul (lam k) (LibRing.pw K x k)) (rng N))) (f ω)
      = K.mul (LibEulerFactor2.F K (lam 1) (pc K q c) x)
          (K.mul (sum (toSemi K) (fun k => K.mul (lam k) (LibRing.pw K x k)) (rng N)) (f ω)) := by lib_ring
    _ = K.mul (LibEulerFactor2.F K (lam 1) (pc K q c) x)
          (K.mul (sum (toSemi K) (fun k => K.mul (uw K (lam 1) (pc K q c) k).1 (LibRing.pw K x k)) (rng N)) (f ω)) := by
        rw [hs, hs, sum_ext (toSemi K) _ _ (fun k => by rw [eigen_seq K q e f c lam hp he hfT hc hl ω k]) _]
    _ = _ := by lib_ring
end

end LibTlatEuler

#print axioms LibTlatEuler.e_zero
#print axioms LibTlatEuler.e_one
#print axioms LibTlatEuler.e_step
#print axioms LibTlatEuler.eigen_seq
#print axioms LibTlatEuler.eigen_euler
