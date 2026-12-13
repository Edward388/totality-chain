/-
  lib/TlatClassical5.lean — T46 shared library: U_p and W_N twice on the classical function F(z) = f(z, 1) of a
  lattice function f of weight k (lib/TlatClassical), over a commutative ring with an inverse function inv
  (x ≠ 0 ⇒ x inv x = 1).
    fz_up              (U_p f)(z, 1) = Σ_{0 ≤ b < p} (inv p)^k F((z + b) inv p)        (p ≠ 0 in V)
    fz_fricke2         f(W_N W_N (z, 1)) = (inv (−N))^k F(z)                          (−N ≠ 0 in V)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.TlatClassical4
import lib.TlatUp

namespace LibTlatClassical5
open DetChain LibRing LibHamSplit LibSL2Z LibHeckeLattice LibHeckePPs LibCastZ LibAutoFactor LibTlatClassical
  LibTlatClassical3 LibHeckeSum LibHeckeAct LibSum LibSemi LibTlatUp LibTlatFricke

section
variable {V : Type} (K : CRing V) (inv : V → V) (hinv : ∀ x, x ≠ K.zero → K.mul x (inv x) = K.one)

include hinv in
/-- **U_p classically**: (U_p f)(z, 1) = Σ_{b < p} (inv p)^k F((z + b) inv p). -/
theorem fz_up (k q : Nat) (f : V × V → V) (hhom : ∀ s ω, s ≠ K.zero → K.mul (pw K s k) (f (scl K s ω)) = f ω)
    (hp : castZ K ((q + 2 : Nat) : Int) ≠ K.zero) (z : V) :
    Fz K (Up K q f) z = sum (toSemi K) (fun (b : Nat) => K.mul (pw K (inv (castZ K ((q + 2 : Nat) : Int))) k)
      (Fz K f (K.mul (K.add z (castZ K (b : Int))) (inv (castZ K ((q + 2 : Nat) : Int)))))) (rng (q + 2)) := by
  show sum (toSemi K) (fun b => f (actC K (U 1 b (q + 2)) (z, K.one))) (rng (q + 2)) = _
  apply sum_ext
  intro b
  have h := fz_ut K inv hinv k f hhom (1, b, q + 2) z hp
  have e1 : castZ K (((1, b, q + 2) : Tri).1 : Int) = K.one := castZ_one'' K
  have e2 : K.add (K.mul K.one z) (castZ K (b : Int)) = K.add z (castZ K (b : Int)) := by lib_ring
  rw [e1, e2] at h
  exact h

include hinv in
/-- **W_N twice classically**: f(W_N W_N (z, 1)) = (inv (−N))^k F(z). -/
theorem fz_fricke2 (k : Nat) (N : Int) (f : V × V → V)
    (hhom : ∀ s ω, s ≠ K.zero → K.mul (pw K s k) (f (scl K s ω)) = f ω)
    (hN : castZ K (Z.neg N) ≠ K.zero) (z : V) :
    Fz K (fun w => f (actC K (W N) (actC K (W N) w))) z = K.mul (pw K (inv (castZ K (Z.neg N))) k) (Fz K f z) := by
  show f (actC K (W N) (actC K (W N) (z, K.one))) = K.mul (pw K (inv (castZ K (Z.neg N))) k) (f (z, K.one))
  rw [fricke_twice K N f (z, K.one), f_scl_inv K inv hinv k f hhom _ _ hN]
end

end LibTlatClassical5

#print axioms LibTlatClassical5.fz_up
#print axioms LibTlatClassical5.fz_fricke2
