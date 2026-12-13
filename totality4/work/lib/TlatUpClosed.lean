/-
  lib/TlatUpClosed.lean — T46 shared library: the division-free closed form of U_{p^k} on the p-oldforms g, B_p g
  of a T_p-eigenfunction g, through the sequence t_0 = 0, t_1 = 1, t_{k+2} = a t_{k+1} − pc t_k.
    tseq            the sequence t
    uq_closed       U_p f = a f − h, U_p h = pc f ⇒ U_{p^k} f = t_{k+1} f − t_k h
    uq_closed_g     U_{p^k} g = t_{k+1} g − t_k B_p g
    uq_closed_bg    U_{p^(k+1)} B_p g = pc (t_{k+1} g − t_k B_p g)
    tseq_vieta      α + β = a, αβ = pc ⇒ (α − β) t_k = α^k − β^k
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.TlatUpRec

namespace LibTlatUpClosed
open DetChain LibRing LibHamSplit LibSL2Z LibSum LibSemi LibHeckeLattice LibGamma0 LibHeckeAct LibCastZ LibHeckePPs
  LibTlatBd LibTlatUp LibTlatUp2 LibTlatStab LibTlatUpMul LibTlatUpPow LibTlatOldUp2 LibTlatUpPowOld LibTlatUpRec

section
variable {V : Type} (K : CRing V)

/-- t_0 = 0, t_1 = 1, t_{k+2} = a t_{k+1} − pc t_k. -/
def tseq (a pc : V) : Nat → V
  | 0 => K.zero
  | 1 => K.one
  | k + 2 => K.add (K.mul a (tseq a pc (k + 1))) (K.neg (K.mul pc (tseq a pc k)))

/-- **Closed form of U_{p^k} f.** -/
theorem uq_closed (p : Nat) (f h : V × V → V) (a pc : V)
    (h1 : ∀ w, Uq K p f w = K.add (K.mul a (f w)) (K.neg (h w))) (h2 : ∀ w, Uq K p h w = K.mul pc (f w)) :
    ∀ k ω, Uq K (p ^ k) f ω = K.add (K.mul (tseq K a pc (k + 1)) (f ω)) (K.neg (K.mul (tseq K a pc k) (h ω))) := by
  have hrec : ∀ w, K.add (K.add (Uq K p (Uq K p f) w) (K.neg (K.mul a (Uq K p f w)))) (K.mul pc (f w)) = K.zero := by
    intro w
    rw [LibTlatUpPow.uq_ext K p _ _ h1, uq_sub, LibTlatUpPow.uq_smul, h2, h1]
    lib_ring
  have P : ∀ k ω, (Uq K (p ^ k) f ω = K.add (K.mul (tseq K a pc (k + 1)) (f ω)) (K.neg (K.mul (tseq K a pc k) (h ω))))
      ∧ (Uq K (p ^ (k + 1)) f ω
          = K.add (K.mul (tseq K a pc (k + 2)) (f ω)) (K.neg (K.mul (tseq K a pc (k + 1)) (h ω)))) := by
    intro k
    induction k with
    | zero =>
      intro ω
      refine ⟨?_, ?_⟩
      · show Uq K 1 f ω = K.add (K.mul K.one (f ω)) (K.neg (K.mul K.zero (h ω)))
        rw [LibTlatUpPow.uq_one]; lib_ring
      · rw [← iter_pow]
        show Uq K p f ω = K.add (K.mul (K.add (K.mul a K.one) (K.neg (K.mul pc K.zero))) (f ω)) (K.neg (K.mul K.one (h ω)))
        rw [h1]; lib_ring
    | succ k ih =>
      intro ω
      refine ⟨(ih ω).2, ?_⟩
      rw [uq_rec K p f a pc hrec k ω, (ih ω).2, (ih ω).1]
      show _ = K.add (K.mul (K.add (K.mul a (tseq K a pc (k + 2))) (K.neg (K.mul pc (tseq K a pc (k + 1))))) (f ω))
        (K.neg (K.mul (K.add (K.mul a (tseq K a pc (k + 1))) (K.neg (K.mul pc (tseq K a pc k)))) (h ω)))
      lib_ring
  intro k ω; exact (P k ω).1

/-- **Closed form of U_{p^k} g.** -/
theorem uq_closed_g (q : Nat) (hP : ∀ d, d ∣ q + 2 → d = 1 ∨ d = q + 2) (N : Int) (g : V × V → V)
    (hg : ∀ γ, G0 Z N γ → ∀ ω, g (actC K γ ω) = g ω)
    (c a : V) (hc : ∀ ω, g (scl K (castZ K ((q + 2 : Nat) : Int)) ω) = K.mul c (g ω))
    (hT : ∀ ω, Tlat K (q + 1) g ω = K.mul a (g ω)) (k : Nat) (ω : V × V) :
    Uq K ((q + 2) ^ k) g ω
      = K.add (K.mul (tseq K a (K.mul (castZ K ((q + 2 : Nat) : Int)) c) (k + 1)) (g ω))
          (K.neg (K.mul (tseq K a (K.mul (castZ K ((q + 2 : Nat) : Int)) c) k) (Bd K (q + 2) g ω))) :=
  uq_closed K (q + 2) g (Bd K (q + 2) g) a _
    (fun w => by rw [← up_eq, up_g K q hP g w, hT])
    (fun w => by rw [← up_eq, up_bp K q N g hg c hc w]; lib_ring) k ω

/-- **Closed form of U_{p^(k+1)} B_p g.** -/
theorem uq_closed_bg (q : Nat) (hP : ∀ d, d ∣ q + 2 → d = 1 ∨ d = q + 2) (N : Int) (g : V × V → V)
    (hg : ∀ γ, G0 Z N γ → ∀ ω, g (actC K γ ω) = g ω)
    (c a : V) (hc : ∀ ω, g (scl K (castZ K ((q + 2 : Nat) : Int)) ω) = K.mul c (g ω))
    (hT : ∀ ω, Tlat K (q + 1) g ω = K.mul a (g ω)) (k : Nat) (ω : V × V) :
    Uq K ((q + 2) ^ (k + 1)) (Bd K (q + 2) g) ω
      = K.mul (K.mul (castZ K ((q + 2 : Nat) : Int)) c)
          (K.add (K.mul (tseq K a (K.mul (castZ K ((q + 2 : Nat) : Int)) c) (k + 1)) (g ω))
            (K.neg (K.mul (tseq K a (K.mul (castZ K ((q + 2 : Nat) : Int)) c) k) (Bd K (q + 2) g ω)))) := by
  show Uq K ((q + 2) ^ k * (q + 2)) (Bd K (q + 2) g) ω = _
  rw [← uq_mul, LibTlatUpPow.uq_ext K _ _ (fun w => K.mul (K.mul (castZ K ((q + 2 : Nat) : Int)) c) (g w))
      (fun w => by rw [← up_eq, up_bp K q N g hg c hc w]; lib_ring),
    LibTlatUpPow.uq_smul, uq_closed_g K q hP N g hg c a hc hT k ω]

/-- **Vieta form of t.** -/
theorem tseq_vieta (α β : V) : ∀ k,
    K.mul (K.add α (K.neg β)) (tseq K (K.add α β) (K.mul α β) k)
      = K.add (LibTlatUpPow.pw K α k) (K.neg (LibTlatUpPow.pw K β k))
  | 0 => by show K.mul (K.add α (K.neg β)) K.zero = K.add K.one (K.neg K.one); lib_ring
  | 1 => by
    show K.mul (K.add α (K.neg β)) K.one = K.add (K.mul K.one α) (K.neg (K.mul K.one β)); lib_ring
  | k + 2 => by
    have e : K.mul (K.add α (K.neg β)) (tseq K (K.add α β) (K.mul α β) (k + 2))
        = K.add (K.mul (K.add α β) (K.mul (K.add α (K.neg β)) (tseq K (K.add α β) (K.mul α β) (k + 1))))
            (K.neg (K.mul (K.mul α β) (K.mul (K.add α (K.neg β)) (tseq K (K.add α β) (K.mul α β) k)))) := by
      show K.mul (K.add α (K.neg β)) (K.add (K.mul (K.add α β) (tseq K (K.add α β) (K.mul α β) (k + 1)))
        (K.neg (K.mul (K.mul α β) (tseq K (K.add α β) (K.mul α β) k)))) = _
      lib_ring
    rw [e, tseq_vieta α β (k + 1), tseq_vieta α β k]
    show K.add (K.mul (K.add α β) (K.add (K.mul (LibTlatUpPow.pw K α k) α) (K.neg (K.mul (LibTlatUpPow.pw K β k) β))))
        (K.neg (K.mul (K.mul α β) (K.add (LibTlatUpPow.pw K α k) (K.neg (LibTlatUpPow.pw K β k)))))
      = K.add (K.mul (K.mul (LibTlatUpPow.pw K α k) α) α) (K.neg (K.mul (K.mul (LibTlatUpPow.pw K β k) β) β))
    lib_ring
end

end LibTlatUpClosed

#print axioms LibTlatUpClosed.uq_closed
#print axioms LibTlatUpClosed.uq_closed_g
#print axioms LibTlatUpClosed.uq_closed_bg
#print axioms LibTlatUpClosed.tseq_vieta
