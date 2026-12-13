/-
  lib/TlatUpRec.lean — T46 shared library: the Hecke recurrence of U_{p^k} on functions annihilated by the Hecke
  polynomial X² − a X + p c of U_p, its instances on the p-oldforms g, B_p g (lib/TlatHeckePoly), and the closed
  form of U_{p^k} g through g and B_p g.
    uq_zero        U_n 0 = 0
    uq_rec         U_p² f − a U_p f + pc f = 0 ⇒ U_{p^(k+2)} f = a U_{p^(k+1)} f − pc U_{p^k} f
    uq_rec_g       the recurrence on g
    uq_rec_bg      the recurrence on B_p g
    uq_pow_g_closed  (α − β) U_{p^k} g = (α^(k+1) − β^(k+1)) g − (α^k − β^k) B_p g
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.TlatUpPowOld

namespace LibTlatUpRec
open DetChain LibRing LibHamSplit LibSL2Z LibSum LibSemi LibHeckeLattice LibGamma0 LibHeckeAct LibCastZ LibHeckePPs
  LibTlatBd LibTlatUp LibTlatUp2 LibTlatStab LibTlatUpMul LibTlatUpPow LibTlatHeckePoly LibTlatUpPowOld

section
variable {V : Type} (K : CRing V)

theorem uq_zero (n : Nat) (ω : V × V) : Uq K n (fun _ => K.zero) ω = K.zero :=
  sum_zero (toSemi K) (rng n)

/-- **Hecke recurrence of U_{p^k}.** -/
theorem uq_rec (p : Nat) (f : V × V → V) (a pc : V)
    (h : ∀ w, K.add (K.add (Uq K p (Uq K p f) w) (K.neg (K.mul a (Uq K p f w)))) (K.mul pc (f w)) = K.zero)
    (k : Nat) (ω : V × V) :
    Uq K (p ^ (k + 2)) f ω = K.add (K.mul a (Uq K (p ^ (k + 1)) f ω)) (K.neg (K.mul pc (Uq K (p ^ k) f ω))) := by
  have h0 : Uq K (p ^ k) (fun w => K.add (K.add (Uq K p (Uq K p f) w) (K.neg (K.mul a (Uq K p f w))))
      (K.mul pc (f w))) ω = K.zero :=
    (LibTlatUpPow.uq_ext K _ _ _ h ω).trans (uq_zero K _ ω)
  rw [uq_add K (p ^ k) (fun w => K.add (Uq K p (Uq K p f) w) (K.neg (K.mul a (Uq K p f w)))) (fun w => K.mul pc (f w)),
    uq_sub K (p ^ k) (Uq K p (Uq K p f)) (fun w => K.mul a (Uq K p f w)), LibTlatUpPow.uq_smul, LibTlatUpPow.uq_smul,
    uq_mul, uq_mul, uq_mul] at h0
  show Uq K (p ^ k * p * p) f ω = K.add (K.mul a (Uq K (p ^ k * p) f ω)) (K.neg (K.mul pc (Uq K (p ^ k) f ω)))
  have e : Uq K (p ^ k * p * p) f ω
      = K.add (K.add (K.add (Uq K (p ^ k * p * p) f ω) (K.neg (K.mul a (Uq K (p ^ k * p) f ω))))
          (K.mul pc (Uq K (p ^ k) f ω)))
        (K.add (K.mul a (Uq K (p ^ k * p) f ω)) (K.neg (K.mul pc (Uq K (p ^ k) f ω)))) := by
    lib_ring
  rw [e, h0]; lib_ring

/-- **The recurrence on g.** -/
theorem uq_rec_g (q : Nat) (hP : ∀ d, d ∣ q + 2 → d = 1 ∨ d = q + 2) (N : Int) (g : V × V → V)
    (hg : ∀ γ, G0 Z N γ → ∀ ω, g (actC K γ ω) = g ω)
    (c a : V) (hc : ∀ ω, g (scl K (castZ K ((q + 2 : Nat) : Int)) ω) = K.mul c (g ω))
    (hT : ∀ ω, Tlat K (q + 1) g ω = K.mul a (g ω)) (k : Nat) (ω : V × V) :
    Uq K ((q + 2) ^ (k + 2)) g ω = K.add (K.mul a (Uq K ((q + 2) ^ (k + 1)) g ω))
      (K.neg (K.mul (K.mul (castZ K ((q + 2 : Nat) : Int)) c) (Uq K ((q + 2) ^ k) g ω))) :=
  uq_rec K (q + 2) g a _ (fun w => up_poly_g K q hP N g hg c a hc hT w) k ω

/-- **The recurrence on B_p g.** -/
theorem uq_rec_bg (q : Nat) (hP : ∀ d, d ∣ q + 2 → d = 1 ∨ d = q + 2) (N : Int) (g : V × V → V)
    (hg : ∀ γ, G0 Z N γ → ∀ ω, g (actC K γ ω) = g ω)
    (c a : V) (hc : ∀ ω, g (scl K (castZ K ((q + 2 : Nat) : Int)) ω) = K.mul c (g ω))
    (hT : ∀ ω, Tlat K (q + 1) g ω = K.mul a (g ω)) (k : Nat) (ω : V × V) :
    Uq K ((q + 2) ^ (k + 2)) (Bd K (q + 2) g) ω = K.add (K.mul a (Uq K ((q + 2) ^ (k + 1)) (Bd K (q + 2) g) ω))
      (K.neg (K.mul (K.mul (castZ K ((q + 2 : Nat) : Int)) c) (Uq K ((q + 2) ^ k) (Bd K (q + 2) g) ω))) :=
  uq_rec K (q + 2) (Bd K (q + 2) g) a _ (fun w => up_poly_bg K q hP N g hg c a hc hT w) k ω

/-- **Closed form of U_{p^k} g.** -/
theorem uq_pow_g_closed (q : Nat) (hP : ∀ d, d ∣ q + 2 → d = 1 ∨ d = q + 2) (N : Int) (g : V × V → V)
    (hg : ∀ γ, G0 Z N γ → ∀ ω, g (actC K γ ω) = g ω)
    (c a α β : V) (hc : ∀ ω, g (scl K (castZ K ((q + 2 : Nat) : Int)) ω) = K.mul c (g ω))
    (hT : ∀ ω, Tlat K (q + 1) g ω = K.mul a (g ω))
    (hα : K.add (K.add (K.mul α α) (K.neg (K.mul a α))) (K.mul (castZ K ((q + 2 : Nat) : Int)) c) = K.zero)
    (hβ : K.add (K.add (K.mul β β) (K.neg (K.mul a β))) (K.mul (castZ K ((q + 2 : Nat) : Int)) c) = K.zero)
    (k : Nat) (ω : V × V) :
    K.mul (K.add α (K.neg β)) (Uq K ((q + 2) ^ k) g ω)
      = K.add (K.mul (K.add (LibTlatUpPow.pw K α (k + 1)) (K.neg (LibTlatUpPow.pw K β (k + 1)))) (g ω))
          (K.neg (K.mul (K.add (LibTlatUpPow.pw K α k) (K.neg (LibTlatUpPow.pw K β k))) (Bd K (q + 2) g ω))) := by
  rw [uq_pow_g K q hP N g hg c a α β hc hT hα hβ k ω]
  show _ = K.add (K.mul (K.add (K.mul (LibTlatUpPow.pw K α k) α) (K.neg (K.mul (LibTlatUpPow.pw K β k) β))) (g ω)) _
  unfold stab; lib_ring
end

end LibTlatUpRec

#print axioms LibTlatUpRec.uq_zero
#print axioms LibTlatUpRec.uq_rec
#print axioms LibTlatUpRec.uq_rec_g
#print axioms LibTlatUpRec.uq_rec_bg
#print axioms LibTlatUpRec.uq_pow_g_closed
