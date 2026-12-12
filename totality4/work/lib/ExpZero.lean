/-
  lib/ExpZero.lean — T46 shared library: the exponential at 0 (ordered field).
    et_zero                 0^k/k! = 0 for k ≥ 1
    es_zero                 Σ_{k<n+1} 0^k/k! = 1
    exp_zero                a limit g₀ of the partial sums at 0 satisfies |g₀ − 1| ≤ e for every e > 0
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ExpCauchy
import lib.SConvSubseq

namespace LibExpZero
open DetChain LibRing LibCS LibGron LibCauchy LibMetricTop LibSeqCont LibExpCauchy LibSConvSubseq

variable {R : Type} (K : CRing R) (P : Pos K) (F : LibOF.OF K P)

theorem et_zero (k : Nat) : et K P F K.zero (k + 1) = K.zero := by
  show K.mul (K.mul (et K P F K.zero k) K.zero) (F.inv (castN K (k + 1))) = K.zero
  lib_ring

theorem es_zero : ∀ n, es K P F K.zero (n + 1) = K.one
  | 0 => by
    show K.add K.zero K.one = K.one
    lib_ring
  | n + 1 => by
    show K.add (es K P F K.zero (n + 1)) (et K P F K.zero (n + 1)) = K.one
    rw [es_zero n, et_zero K P F n]; lib_ring

include F in
/-- **exp(0) = 1** (up to closeness e for every e > 0). -/
theorem exp_zero {g0 : R} (hp : SConv K P (kSp K P) (fun n => es K P F K.zero n) g0) :
    ∀ e, PosE K P e → Close K P e g0 K.one := by
  have h1 : SConv K P (kSp K P) (fun n => es K P F K.zero (n + 1)) g0 := sconv_shift K P (kSp K P) 1 hp
  have h2 : SConv K P (kSp K P) (fun n => es K P F K.zero (n + 1)) K.one := fun e he =>
    ⟨0, fun n _ => by
      show Close K P e (es K P F K.zero (n + 1)) K.one
      rw [es_zero K P F n]; exact close_refl K P he.1 K.one⟩
  exact sconv_unique K P F (kSp K P) h1 h2

end LibExpZero

#print axioms LibExpZero.et_zero
#print axioms LibExpZero.es_zero
#print axioms LibExpZero.exp_zero
