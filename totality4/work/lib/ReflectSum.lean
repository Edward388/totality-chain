/-
  lib/ReflectSum.lean — T46 shared library (G1050a): sums that vanish by reflection (pairing step of the quintuple product).

  Commutative ring, f : Nat → R, ssum from LibA0Telescope; no Nat subtraction:
    T f i n          Σ_{t<n} f (i + t)
    T_peel           T f i (n + 2) = f i + T f (i+1) n + f (i + n + 1)
    refl_zero        f i + f j = 0 whenever i + j = c  ⇒  T f i (2n) = 0 whenever 2i + 2n = c + 1
                     (the interval [i, i+2n) is symmetric about c/2; its ends pair off)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.A0Square
import lib.Semi

namespace LibReflectSum
open DetChain LibRing LibA0Telescope LibA0Square

variable {R : Type} (K : CRing R) (f : Nat → R)

def T (i n : Nat) : R := ssum K (fun t => f (i + t)) n

theorem T_peel (i n : Nat) : T K f i (n + 2) = K.add (K.add (f i) (T K f (i + 1) n)) (f (i + n + 1)) := by
  unfold T
  rw [show n + 2 = (n + 1) + 1 from rfl, ssum_succ_left]
  show K.add (f (i + 0)) (ssum K (fun t => f (i + (t + 1))) (n + 1)) = _
  rw [ssum_ext K (fun t => f (i + (t + 1))) (fun t => f (i + 1 + t)) (fun t => by rw [Nat.add_assoc, Nat.add_comm t 1]) (n + 1)]
  show K.add (f i) (K.add (ssum K (fun t => f (i + 1 + t)) n) (f (i + 1 + n))) = _
  rw [show i + 1 + n = i + n + 1 by rw [Nat.add_right_comm]]
  generalize ssum K (fun t => f (i + 1 + t)) n = s; lib_ring

/-- **Reflection**: if f i = −f j whenever i + j = c, the symmetric interval sums vanish. -/
theorem refl_zero (c : Nat) (h : ∀ i j, i + j = c → K.add (f i) (f j) = K.zero) :
    ∀ n i, i + i + (n + n) = c + 1 → T K f i (n + n) = K.zero
  | 0, _, _ => rfl
  | n + 1, i, hi => by
    rw [show n + 1 + (n + 1) = (n + n) + 2 by lib_nat]
    rw [T_peel]
    have h1 : i + 1 + (i + 1) + (n + n) = c + 1 := by
      rw [show i + 1 + (i + 1) + (n + n) = i + i + (n + 1 + (n + 1)) by lib_nat]; exact hi
    have hc : i + (i + (n + n) + 1) = c := by
      apply Nat.succ.inj
      show i + (i + (n + n) + 1) + 1 = c + 1
      rw [show i + (i + (n + n) + 1) + 1 = i + i + (n + 1 + (n + 1)) by lib_nat]; exact hi
    rw [refl_zero c h n (i + 1) h1]
    have e := h i (i + (n + n) + 1) hc
    rw [show K.add (K.add (f i) K.zero) (f (i + (n + n) + 1)) = K.add (f i) (f (i + (n + n) + 1)) by lib_ring, e]

end LibReflectSum

#print axioms LibReflectSum.T_peel
#print axioms LibReflectSum.refl_zero
