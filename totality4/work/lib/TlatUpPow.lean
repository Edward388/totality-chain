/-
  lib/TlatUpPow.lean — T46 shared library: the operators U_{p^k} (lib/TlatUp2.Uq) on lattice functions.
    uq_one        U_1 f = f
    uq_ext        U_n respects pointwise equality
    uq_smul       U_n (s f) = s U_n f
    upIter        U_p applied k times
    iter_pow      U_p^k f = U_{p^k} f                       (lib/TlatUpMul.uq_mul)
    pw, iter_eig  U_p f = λ f ⇒ U_{p^k} f = λ^k f
    pow_add'      p^(j+k) = p^j p^k (by hand)
    uq_pow_add    U_{p^j} U_{p^k} = U_{p^(j+k)}
    tn_uq         (n + 1, m) = 1, m = q + 2, f Gamma_0(M)-invariant ⇒ T_n U_m f = U_m T_n f   (lib/TlatUpTn5.up_tn)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.TlatUpMul
import lib.TlatUpTn5

namespace LibTlatUpPow
open DetChain LibRing LibHamSplit LibSL2Z LibSum LibSemi LibHeckeLattice LibHeckeAct LibGamma0 LibTlatUp LibTlatUp2
  LibTlatUpMul LibTlatUpTn5 LibCRTList

theorem pow_add' (p j : Nat) : ∀ k, p ^ (j + k) = p ^ j * p ^ k
  | 0 => (Nat.mul_one _).symm
  | k + 1 => by
    show p ^ (j + k) * p = p ^ j * (p ^ k * p)
    rw [pow_add' p j k]; lib_nat

section
variable {V : Type} (K : CRing V)

theorem uq_one (f : V × V → V) (ω : V × V) : Uq K 1 f ω = f ω := by
  show K.add (f (actC K (U 1 0 1) ω)) K.zero = f ω
  have e : actC K (U 1 0 1) ω = ω := by
    refine Prod.ext ?_ ?_
    · show K.add (K.mul (K.add K.one K.zero) ω.1) (K.mul K.zero ω.2) = ω.1; lib_ring
    · show K.add (K.mul K.zero ω.1) (K.mul (K.add K.one K.zero) ω.2) = ω.2; lib_ring
  rw [e]; lib_ring

theorem uq_ext (n : Nat) (f g : V × V → V) (h : ∀ w, f w = g w) (ω : V × V) : Uq K n f ω = Uq K n g ω :=
  sum_ext (toSemi K) _ _ (fun _ => h _) _

theorem uq_smul (n : Nat) (s : V) (f : V × V → V) (ω : V × V) : Uq K n (fun w => K.mul s (f w)) ω = K.mul s (Uq K n f ω) :=
  (mul_sum (toSemi K) s _ (rng n)).symm

/-- U_p applied k times. -/
def upIter (p : Nat) : Nat → (V × V → V) → V × V → V
  | 0, f => f
  | k + 1, f => Uq K p (upIter p k f)

theorem iter_pow (p : Nat) (f : V × V → V) : ∀ k ω, upIter K p k f ω = Uq K (p ^ k) f ω
  | 0, ω => (uq_one K f ω).symm
  | k + 1, ω => by
    show Uq K p (upIter K p k f) ω = Uq K (p ^ k * p) f ω
    rw [uq_ext K p _ _ (iter_pow p f k), uq_mul, Nat.mul_comm]

/-- λ^k. -/
def pw (l : V) : Nat → V
  | 0 => K.one
  | k + 1 => K.mul (pw l k) l

theorem iter_eig (p : Nat) (f : V × V → V) (l : V) (hl : ∀ w, Uq K p f w = K.mul l (f w)) :
    ∀ k ω, Uq K (p ^ k) f ω = K.mul (pw K l k) (f ω)
  | 0, ω => by rw [Nat.pow_zero, uq_one]; show f ω = K.mul K.one (f ω); lib_ring
  | k + 1, ω => by
    rw [← iter_pow]
    show Uq K p (upIter K p k f) ω = _
    rw [uq_ext K p _ (fun w => K.mul (pw K l k) (f w)) (fun w => (iter_pow K p f k w).trans (iter_eig p f l hl k w)),
      uq_smul, hl]
    show _ = K.mul (K.mul (pw K l k) l) (f ω); lib_ring

theorem uq_pow_add (p j k : Nat) (f : V × V → V) (ω : V × V) :
    Uq K (p ^ j) (Uq K (p ^ k) f) ω = Uq K (p ^ (j + k)) f ω := by
  rw [uq_mul, pow_add']

theorem tn_uq (q n : Nat) (hc : cop (n + 1) (q + 2)) (M : Int) (f : V × V → V)
    (hf : ∀ γ, G0 Z M γ → ∀ ω, f (actC K γ ω) = f ω) (ω : V × V) :
    Uq K (q + 2) (Tlat K n f) ω = Tlat K n (Uq K (q + 2) f) ω :=
  up_tn K q n hc M f hf ω
end

end LibTlatUpPow

#print axioms LibTlatUpPow.pow_add'
#print axioms LibTlatUpPow.uq_one
#print axioms LibTlatUpPow.iter_pow
#print axioms LibTlatUpPow.iter_eig
#print axioms LibTlatUpPow.uq_pow_add
#print axioms LibTlatUpPow.tn_uq
#print axioms LibTlatUpPow.uq_ext
#print axioms LibTlatUpPow.uq_smul
