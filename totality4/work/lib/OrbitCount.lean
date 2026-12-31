/-
  lib/OrbitCount.lean — T46 shared library, cycle 622 (G387): counting for an action without fixed points or proper-divisor periods.

  τ^{q+1} = id, 0 < d < q+1 ⇒ τ^d x ≠ x (all x), sum invariant under τ, code injective:
    count_ring    Σ_x 1 = Σ_{i ≤ q} (Σ_x [x orbit representative])         (any commutative ring)
    count_int     over the integers: (q+1) ∣ Σ_x 1  (= list length)
  (agent1 G4·G5: congruences for #E(𝔽_p) via orbit counting.)
  Lean 4 core only, no axioms.
-/
import lib.KronC3

namespace LibOrbitCount
open DetChain LibRing LibSum LibSemi LibLegSum LibOrbitP LibOrbitGen

variable {R : Type} (K : CRing R) {A : Type} (τ : A → A) (code : A → Nat) (q : Nat)

theorem count_ring (els : List A) (hinj : ∀ u v, code u = code v → u = v) (hper : ∀ x, it τ (q + 1) x = x)
    (hfree : ∀ x d, 0 < d → d < q + 1 → it τ d x ≠ x)
    (hperm : ∀ f : A → R, sum (toSemi K) f els = sum (toSemi K) (fun x => f (τ x)) els) (dec : DecidableEq A) :
    sum (toSemi K) (fun _ => K.one) els
      = sum (toSemi K) (fun _ => sum (toSemi K) (fun x => K.mul K.one (Ls K τ code q x)) els) (rng (q + 1)) :=
  orbit_gen K τ code q els hinj hper hperm (fun _ => K.one) (fun _ => rfl)
    (fun x d h0 hd e => absurd e (hfree x d h0 hd)) dec

theorem sum_const_int : ∀ (k : Nat) (S : Int), sum (toSemi LibInt.intR) (fun _ => S) (rng k) = Int.ofNat k * S
  | 0, S => by
    show LibInt.intR.zero = LibInt.intR.mul LibInt.intR.zero S
    let K := LibInt.intR; show K.zero = K.mul K.zero S; lib_ring
  | k + 1, S => by
    rw [sum_rng_succ, sum_const_int k S]
    let K := LibInt.intR
    show K.add (K.mul (Int.ofNat k) S) S = K.mul (K.add (Int.ofNat k) K.one) S
    generalize Int.ofNat k = a; lib_ring

/-- **Integers: (q+1) ∣ Σ_x 1.** -/
theorem count_int (els : List A) (hinj : ∀ u v, code u = code v → u = v) (hper : ∀ x, it τ (q + 1) x = x)
    (hfree : ∀ x d, 0 < d → d < q + 1 → it τ d x ≠ x)
    (hperm : ∀ f : A → Int, sum (toSemi LibInt.intR) f els = sum (toSemi LibInt.intR) (fun x => f (τ x)) els) (dec : DecidableEq A) :
    ∃ c : Int, sum (toSemi LibInt.intR) (fun _ => (1 : Int)) els = Int.ofNat (q + 1) * c :=
  ⟨_, (count_ring LibInt.intR τ code q els hinj hper hfree hperm dec).trans (sum_const_int (q + 1) _)⟩

end LibOrbitCount

#print axioms LibOrbitCount.count_ring
#print axioms LibOrbitCount.count_int

#print axioms LibOrbitCount.sum_const_int
