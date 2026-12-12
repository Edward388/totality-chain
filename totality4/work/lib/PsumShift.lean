/-
  lib/PsumShift.lean — T46 shared library: power sums of a translated list (any commutative ring).

    psum_shift   p_k(x + c) = Σ_{i ≤ k} C(k,i) · p_i(x) · c^(k−i)
  Sums are LibSum.sum (toSemi K) … (rng (k+1)) as in lib/Binom.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.Binom
import lib.Newton

namespace LibPsumShift
open DetChain LibRing LibSum LibBinom LibNewton

variable {R : Type} (K : CRing R)

def G (c : R) (l : List R) (k i : Nat) : R :=
  K.mul (castN K (C k i)) (K.mul (psum K l i) (pw K c (k - i)))

theorem psum_shift (c : R) (k : Nat) : ∀ l : List R,
    psum K (l.map (fun x => K.add x c)) k = sum (toSemi K) (G K c l k) (rng (k + 1))
  | [] => by
    have h := sum_ext (toSemi K) (fun _ => K.zero) (G K c [] k)
      (fun i => by show K.zero = K.mul (castN K (C k i)) (K.mul K.zero (pw K c (k - i))); lib_ring) (rng (k + 1))
    rw [← h]
    exact (sum_zero (toSemi K) (rng (k + 1))).symm
  | a :: l => by
    show K.add (pw K (K.add a c) k) (psum K (l.map (fun x => K.add x c)) k) = sum (toSemi K) (G K c (a :: l) k) (rng (k + 1))
    rw [binom K a c k, psum_shift c k l]
    have h := sum_add (toSemi K) (T K a c k) (G K c l k) (rng (k + 1))
    have h2 := sum_ext (toSemi K) (fun i => (toSemi K).add (T K a c k i) (G K c l k i)) (G K c (a :: l) k)
      (fun i => by
        show K.add (K.mul (castN K (C k i)) (K.mul (pw K a i) (pw K c (k - i))))
            (K.mul (castN K (C k i)) (K.mul (psum K l i) (pw K c (k - i)))) =
          K.mul (castN K (C k i)) (K.mul (K.add (pw K a i) (psum K l i)) (pw K c (k - i)))
        lib_ring) (rng (k + 1))
    rw [← h2, h]; rfl

end LibPsumShift

#print axioms LibPsumShift.psum_shift
