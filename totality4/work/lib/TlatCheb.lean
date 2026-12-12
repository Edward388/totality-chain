/-
  lib/TlatCheb.lean — T46 shared library: at a prime p = q + 2 the Hecke operators T_(p^k) on translation-invariant
  lattice functions are the Chebyshev-type polynomials in T_p and the scaling R g = g(p ·):
    Ch_0 f = f,  Ch_1 f = T_p f,  Ch_(k+2) f = T_p (Ch_(k+1) f) − p R (Ch_k f)            (p g = Σ_{b<p} g)
    cheb_eq        T_(p^k) f = Ch_k f   (pointwise; f invariant under all T^b)
    tlat_zero, tlat_neg, tlat_sumc     Tlat of 0, of − g and of p g
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.TlatEuler
import lib.TlatHomog

namespace LibTlatCheb
open DetChain LibRing LibSum LibSemi LibHeckeLattice LibHeckePPs LibTlatLin LibTlatEuler

variable {V : Type} (K : CRing V)

/-- p (q + 2) as an element of V, acting by scaling the lattice basis. -/
def sp (q : Nat) : V := castZ K ((q + 2 : Nat) : Int)

def Ch (q : Nat) (f : V × V → V) : Nat → V × V → V
  | 0 => f
  | 1 => fun ω => Tlat K (q + 1) f ω
  | k + 2 => fun ω => K.add (Tlat K (q + 1) (Ch q f (k + 1)) ω)
      (K.neg (sum (toSemi K) (fun _ => Ch q f k (scl K (sp K q) ω)) (rng (q + 2))))

theorem tlat_zero (n : Nat) (ω : V × V) : Tlat K n (fun _ => K.zero) ω = K.zero := by
  calc Tlat K n (fun _ => K.zero) ω = Tlat K n (fun w => K.mul K.zero ((fun _ => K.zero) w)) ω :=
        tlat_ext K n _ _ (fun _ => by show K.zero = K.mul K.zero K.zero; lib_ring) ω
    _ = K.mul K.zero (Tlat K n (fun _ => K.zero) ω) := tlat_smul K n K.zero (fun _ => K.zero) ω
    _ = K.zero := by lib_ring

theorem tlat_neg (n : Nat) (g : V × V → V) (ω : V × V) : Tlat K n (fun w => K.neg (g w)) ω = K.neg (Tlat K n g ω) := by
  rw [tlat_ext K n _ (fun w => K.mul (K.neg K.one) (g w)) (fun _ => by lib_ring), tlat_smul]; lib_ring

theorem tlat_sumc {A : Type} (n : Nat) (g : V × V → V) (ω : V × V) :
    ∀ l : List A, Tlat K n (fun w => sum (toSemi K) (fun _ => g w) l) ω = sum (toSemi K) (fun _ => Tlat K n g ω) l
  | [] => tlat_zero K n ω
  | _ :: l => by
    show Tlat K n (fun w => K.add (g w) (sum (toSemi K) (fun _ => g w) l)) ω = K.add (Tlat K n g ω) (sum (toSemi K) _ l)
    rw [tlat_add, tlat_sumc n g ω l]

/-- **T_(p^k) = Ch_k(T_p, p R).** -/
theorem cheb_eq (q : Nat) (hp : LibPrimePow.Prime (q + 2)) (e : Nat → Nat) (he : ∀ k, e k + 1 = (q + 2) ^ k)
    (f : V × V → V) (hfT : ∀ b ω, f (actC K (LibSL2Elem.e12 LibSL2Z.Z b) ω) = f ω) :
    ∀ k ω, Tlat K (e k) f ω = Ch K q f k ω := by
  have pair : ∀ k, (∀ ω, Tlat K (e k) f ω = Ch K q f k ω) ∧ (∀ ω, Tlat K (e (k + 1)) f ω = Ch K q f (k + 1) ω) := by
    intro k
    induction k with
    | zero =>
      refine ⟨fun ω => ?_, fun ω => ?_⟩
      · rw [e_zero q e he]; exact LibTlatOne.tlat_one K f ω
      · rw [e_one q e he]; rfl
    | succ k ih =>
      refine ⟨ih.2, fun ω => ?_⟩
      have h := hecke_pp_std K q (e k) (e (k + 1)) (e (k + 2)) (e_step q e he k) (e_step q e he (k + 1))
        (LibPrimePowDiv.prime_of hp) (LibPrimePowDiv.hpp_pow hp (k + 2) (e (k + 2)) (he (k + 2)).symm) f hfT ω
      rw [tlat_ext K (q + 1) _ _ ih.2,
        sum_ext (toSemi K) _ (fun _ => Ch K q f k (scl K (sp K q) ω))
          (fun _ => by rw [← LibTlatHomog.tlat_scl]; exact ih.1 _) _] at h
      show Tlat K (e (k + 2)) f ω = K.add (Tlat K (q + 1) (Ch K q f (k + 1)) ω)
        (K.neg (sum (toSemi K) (fun _ => Ch K q f k (scl K (sp K q) ω)) (rng (q + 2))))
      rw [h]; lib_ring
  exact fun k => (pair k).1

end LibTlatCheb

#print axioms LibTlatCheb.tlat_zero
#print axioms LibTlatCheb.tlat_neg
#print axioms LibTlatCheb.tlat_sumc
#print axioms LibTlatCheb.cheb_eq
