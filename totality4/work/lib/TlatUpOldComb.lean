/-
  lib/TlatUpOldComb.lean — T46 shared library: identities of the sequence t (t_0 = 0, t_1 = 1,
  t_{k+2} = a t_{k+1} − pc t_k, lib/TlatUpClosed) and U_{p^k} on a general p-oldform s g + u B_p g.
    pw_tseq         α + β = a, αβ = pc ⇒ α^k = t_{k+1} − β t_k
    tseq_add        t_{m+n+1} = t_{m+1} t_{n+1} − pc t_m t_n
    tseq_cassini    t_{k+1}² − t_{k+2} t_k = pc^k
    uq_closed_comb  U_{p^(k+1)} (s g + u B_p g) = (s t_{k+2} + u pc t_{k+1}) g − (s t_{k+1} + u pc t_k) B_p g
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.TlatUpClosed

namespace LibTlatUpOldComb
open DetChain LibRing LibHamSplit LibSL2Z LibSum LibSemi LibHeckeLattice LibGamma0 LibHeckeAct LibCastZ LibHeckePPs
  LibTlatBd LibTlatUp LibTlatUp2 LibTlatUpPowOld LibTlatUpClosed

section
variable {V : Type} (K : CRing V)

/-- **Powers of a root through t.** -/
theorem pw_tseq (α β : V) : ∀ k,
    LibTlatUpPow.pw K α k = K.add (tseq K (K.add α β) (K.mul α β) (k + 1)) (K.neg (K.mul β (tseq K (K.add α β) (K.mul α β) k)))
  | 0 => by show K.one = K.add K.one (K.neg (K.mul β K.zero)); lib_ring
  | k + 1 => by
    show K.mul (LibTlatUpPow.pw K α k) α
      = K.add (K.add (K.mul (K.add α β) (tseq K (K.add α β) (K.mul α β) (k + 1)))
          (K.neg (K.mul (K.mul α β) (tseq K (K.add α β) (K.mul α β) k))))
          (K.neg (K.mul β (tseq K (K.add α β) (K.mul α β) (k + 1))))
    rw [pw_tseq α β k]; lib_ring

/-- **Addition formula.** -/
theorem tseq_add (a pc : V) (m : Nat) : ∀ n,
    tseq K a pc (m + n + 1) = K.add (K.mul (tseq K a pc (m + 1)) (tseq K a pc (n + 1)))
      (K.neg (K.mul pc (K.mul (tseq K a pc m) (tseq K a pc n))))
  | 0 => by show tseq K a pc (m + 1) = K.add (K.mul (tseq K a pc (m + 1)) K.one) (K.neg (K.mul pc (K.mul (tseq K a pc m) K.zero))); lib_ring
  | 1 => by
    show K.add (K.mul a (tseq K a pc (m + 1))) (K.neg (K.mul pc (tseq K a pc m)))
      = K.add (K.mul (tseq K a pc (m + 1)) (K.add (K.mul a K.one) (K.neg (K.mul pc K.zero))))
          (K.neg (K.mul pc (K.mul (tseq K a pc m) K.one)))
    lib_ring
  | n + 2 => by
    have h1 := tseq_add a pc m (n + 1)
    have h0 := tseq_add a pc m n
    show K.add (K.mul a (tseq K a pc (m + n + 2))) (K.neg (K.mul pc (tseq K a pc (m + n + 1))))
      = K.add (K.mul (tseq K a pc (m + 1)) (K.add (K.mul a (tseq K a pc (n + 2))) (K.neg (K.mul pc (tseq K a pc (n + 1))))))
          (K.neg (K.mul pc (K.mul (tseq K a pc m) (tseq K a pc (n + 2)))))
    rw [show m + n + 2 = m + (n + 1) + 1 from rfl, h1, h0]
    show K.add (K.mul a (K.add (K.mul (tseq K a pc (m + 1)) (tseq K a pc (n + 2)))
        (K.neg (K.mul pc (K.mul (tseq K a pc m) (tseq K a pc (n + 1)))))))
      (K.neg (K.mul pc (K.add (K.mul (tseq K a pc (m + 1)) (tseq K a pc (n + 1)))
        (K.neg (K.mul pc (K.mul (tseq K a pc m) (tseq K a pc n)))))))
      = K.add (K.mul (tseq K a pc (m + 1)) (K.add (K.mul a (tseq K a pc (n + 2))) (K.neg (K.mul pc (tseq K a pc (n + 1))))))
          (K.neg (K.mul pc (K.mul (tseq K a pc m) (K.add (K.mul a (tseq K a pc (n + 1))) (K.neg (K.mul pc (tseq K a pc n)))))))
    lib_ring

/-- **Cassini identity.** -/
theorem tseq_cassini (a pc : V) : ∀ k,
    K.add (K.mul (tseq K a pc (k + 1)) (tseq K a pc (k + 1))) (K.neg (K.mul (tseq K a pc (k + 2)) (tseq K a pc k)))
      = LibTlatUpPow.pw K pc k
  | 0 => by
    show K.add (K.mul K.one K.one) (K.neg (K.mul (K.add (K.mul a K.one) (K.neg (K.mul pc K.zero))) K.zero)) = K.one
    lib_ring
  | k + 1 => by
    have ih := tseq_cassini a pc k
    show K.add (K.mul (tseq K a pc (k + 2)) (tseq K a pc (k + 2)))
        (K.neg (K.mul (K.add (K.mul a (tseq K a pc (k + 2))) (K.neg (K.mul pc (tseq K a pc (k + 1))))) (tseq K a pc (k + 1))))
      = K.mul (LibTlatUpPow.pw K pc k) pc
    rw [← ih]
    show _ = K.mul (K.add (K.mul (tseq K a pc (k + 1)) (tseq K a pc (k + 1)))
      (K.neg (K.mul (K.add (K.mul a (tseq K a pc (k + 1))) (K.neg (K.mul pc (tseq K a pc k)))) (tseq K a pc k)))) pc
    have e : tseq K a pc (k + 2) = K.add (K.mul a (tseq K a pc (k + 1))) (K.neg (K.mul pc (tseq K a pc k))) := rfl
    rw [e]; lib_ring

/-- **U_{p^(k+1)} on a general p-oldform s g + u B_p g.** -/
theorem uq_closed_comb (q : Nat) (hP : ∀ d, d ∣ q + 2 → d = 1 ∨ d = q + 2) (N : Int) (g : V × V → V)
    (hg : ∀ γ, G0 Z N γ → ∀ ω, g (actC K γ ω) = g ω)
    (c a s u : V) (hc : ∀ ω, g (scl K (castZ K ((q + 2 : Nat) : Int)) ω) = K.mul c (g ω))
    (hT : ∀ ω, Tlat K (q + 1) g ω = K.mul a (g ω)) (k : Nat) (ω : V × V) :
    Uq K ((q + 2) ^ (k + 1)) (fun w => K.add (K.mul s (g w)) (K.mul u (Bd K (q + 2) g w))) ω
      = K.add (K.mul (K.add (K.mul s (tseq K a (K.mul (castZ K ((q + 2 : Nat) : Int)) c) (k + 1 + 1)))
              (K.mul u (K.mul (K.mul (castZ K ((q + 2 : Nat) : Int)) c) (tseq K a (K.mul (castZ K ((q + 2 : Nat) : Int)) c) (k + 1)))))
            (g ω))
          (K.neg (K.mul (K.add (K.mul s (tseq K a (K.mul (castZ K ((q + 2 : Nat) : Int)) c) (k + 1)))
              (K.mul u (K.mul (K.mul (castZ K ((q + 2 : Nat) : Int)) c) (tseq K a (K.mul (castZ K ((q + 2 : Nat) : Int)) c) k))))
            (Bd K (q + 2) g ω))) := by
  rw [uq_add K _ (fun w => K.mul s (g w)) (fun w => K.mul u (Bd K (q + 2) g w)), LibTlatUpPow.uq_smul,
    LibTlatUpPow.uq_smul, uq_closed_g K q hP N g hg c a hc hT (k + 1) ω, uq_closed_bg K q hP N g hg c a hc hT k ω]
  lib_ring
end

end LibTlatUpOldComb

#print axioms LibTlatUpOldComb.pw_tseq
#print axioms LibTlatUpOldComb.tseq_add
#print axioms LibTlatUpOldComb.tseq_cassini
#print axioms LibTlatUpOldComb.uq_closed_comb
