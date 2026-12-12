/-
  lang/StickInst — T49 (O3'): **element-level Stickelberger with the ring hypotheses discharged**.
  ℓ = ms + 4 ≥ 5 and p = j + 3 primes, p − 1 = ℓ(t + 1), M + 1 = p^(ℓ−2), z = ψ_(t+1)(g) the Teichmüller point:
    pw_mk        (a mod M+1)^n = a^n mod M+1
    P_vanish     p^(ℓ−2) = 0 in ℤ/(M + 1)
    cast_pw      (a : ℤ)^n = (a^n : ℕ)
    lt_M         p < M + 1
    mul_lt_left  r < L ⇒ (t + 1) r < (t + 1) L
    z_ord        red z = g^(t+1) has order ℓ in 𝔽_p^×
    stick_inst   N(α) = p, α ∈ P_1 ⇒ A ≡ ±σ^j B (mod N)     (StickABFull with all ring hypotheses proved)
  Lean 4 core only, proofs by hand (lib_nat), no axioms.
-/
import lang.StickABFull
import lang.ValA1
import lang.CycExact

namespace StickInst

open FTAChain ZMod YMChain FiniteRecChain DetChain Frobenius GroupRing GroupRingFrob

theorem pw_mk (M a : Nat) : ∀ n, pw (ring M) (mk M a) n = mk M (a ^ n)
  | 0 => rfl
  | n + 1 => Subtype.ext (by
    show md M ((pw (ring M) (mk M a) n).val * (mk M a).val) = md M (a ^ n * a)
    rw [pw_mk M a n]
    exact (md_mul2 M _ _).symm)

theorem P_vanish (j M e : Nat) (hM : M + 1 = (j + 1 + 1 + 1) ^ e) :
    pw (ring M) (nsm (ring M) (j + 1 + 1 + 1) (ring M).one) e = (ring M).zero := by
  rw [CycUnit.nsm_mk M (j + 1 + 1 + 1), pw_mk, ← hM]
  exact Subtype.ext ((md_self M).trans (md_small M 0 (Nat.zero_lt_succ M)).symm)

theorem cast_pw (a : Nat) : ∀ n, LibRing.pw LibInt.intR (Int.ofNat a) n = Int.ofNat (a ^ n)
  | 0 => rfl
  | n + 1 => by
    show LibInt.intR.mul (LibRing.pw LibInt.intR (Int.ofNat a) n) (Int.ofNat a) = Int.ofNat (a ^ n * a)
    rw [cast_pw a n]
    rfl

theorem pow_pos1 (p : Nat) : ∀ n, 1 ≤ (p + 1) ^ n
  | 0 => Nat.le_refl 1
  | n + 1 => by
    show 1 ≤ (p + 1) ^ n * (p + 1)
    have e : (p + 1) ^ n * (p + 1) = (p + 1) ^ n + (p + 1) ^ n * p := by
      generalize (p + 1) ^ n = Q; lib_nat
    rw [e]
    exact Nat.le_trans (pow_pos1 p n) (Nat.le_add_right _ _)

theorem lt_M (j M ms : Nat) (hM : M + 1 = (j + 1 + 1 + 1) ^ (ms + 1 + 1)) : j + 1 + 1 + 1 < M + 1 := by
  rw [hM]
  show j + 1 + 1 + 1 < (j + 1 + 1 + 1) ^ ms * (j + 1 + 1 + 1) * (j + 1 + 1 + 1)
  obtain ⟨Q, hQ⟩ := SymProdZ.le_ex (pow_pos1 (j + 1 + 1) ms)
  rw [← hQ]
  have e : (1 + Q) * (j + 1 + 1 + 1) * (j + 1 + 1 + 1)
      = (j + 1 + 1 + 1) + ((j * j + 5 * j + 5 + Q * (j + 1 + 1 + 1) * (j + 1 + 1 + 1)) + 1) := by lib_nat
  rw [e]
  exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le _)) _)

theorem mul_lt_left (r L : Nat) (h : r < L) : ∀ t, (t + 1) * r < (t + 1) * L
  | 0 => by
    rw [show (0 + 1) * r = r by lib_nat, show (0 + 1) * L = L by lib_nat]
    exact h
  | t + 1 => by
    rw [show (t + 1 + 1) * r = (t + 1) * r + r by lib_nat, show (t + 1 + 1) * L = (t + 1) * L + L by lib_nat]
    exact Nat.add_lt_add (mul_lt_left r L h t) h

theorem z_ord (j ms t : Nat) (g : Zp (j + 1 + 1)) (hg : OrdMul.Ord (ring (j + 1 + 1)) g (j + 1 + 1))
    (hN : j + 1 + 1 = (ms + 1 + 1 + 1 + 1) * (t + 1)) :
    OrdMul.Ord (ring (j + 1 + 1)) (pw (ring (j + 1 + 1)) g (t + 1)) (ms + 1 + 1 + 1 + 1) := by
  apply OrdMul.ord_of_min (ring (j + 1 + 1)) _ (ms + 1 + 1 + 1)
  · rw [SymProdZ.pw_pw, show (t + 1) * (ms + 1 + 1 + 1 + 1) = j + 1 + 1 by rw [hN]; lib_nat]
    exact hg.1
  · intro r hr0 hrl
    rw [SymProdZ.pw_pw]
    apply CycExact.small_ne_one j g hg ((t + 1) * r)
    · rw [show (t + 1) * r = r + t * r by lib_nat]
      exact Nat.lt_of_lt_of_le hr0 (Nat.le_add_right r (t * r))
    · have h1 := mul_lt_left r (ms + 1 + 1 + 1 + 1) hrl t
      rw [show (t + 1) * (ms + 1 + 1 + 1 + 1) = j + 1 + 1 by rw [hN]; lib_nat] at h1
      exact h1

/-- **element-level Stickelberger**: for ℓ ≥ 5, p ≡ 1 (mod ℓ), α ∈ ℤ[C_ℓ] of norm p lying in P_1,
A ≡ ε σ^j B (mod N) with ε = ±1. -/
theorem stick_inst (j M ms t h' : Nat) (hM : M + 1 = (j + 1 + 1 + 1) ^ (ms + 1 + 1))
    (hpr : ∀ d, Dv d (j + 1 + 1 + 1) → d = 1 ∨ d = j + 1 + 1 + 1)
    (g : Zp (j + 1 + 1)) (hg : OrdMul.Ord (ring (j + 1 + 1)) g (j + 1 + 1))
    (hℓ : ∀ d, Dv d (ms + 1 + 1 + 1 + 1) → d = 1 ∨ d = ms + 1 + 1 + 1 + 1)
    (hN : j + 1 + 1 = (ms + 1 + 1 + 1 + 1) * (t + 1)) (hh : ms + 1 + 1 + 1 = (h' + 1) + (h' + 1))
    (α : V Int (ms + 1 + 1 + 1 + 1)) (iv : Zp (ms + 1 + 1 + 1) → Zp (ms + 1 + 1 + 1))
    (hNα : ModN.ModN (ms + 1 + 1 + 1) (NormEval.nrm (ms + 1 + 1 + 1) α
        (BbarVal.nlist (ms + 1 + 1 + 1) iv (StickQs.qsL (ms + 1 + 1) 0 (ms + 1 + 1) (h' + 1))))
      (nsm (gring LibInt.intR (ms + 1 + 1 + 1)) (j + 1 + 1 + 1) (gring LibInt.intR (ms + 1 + 1 + 1)).one))
    (h0 : RedP2.red (j + 1) M (ConjUnit.Y M (ms + 1 + 1 + 1) (TeichN.psiN (j + 1) M (ms + 1) (t + 1) g) α
        (ring (ms + 1 + 1 + 1)).one) = (ring (j + 1 + 1)).zero) :
    ∃ jj ε, (ε = 1 ∨ ε = -1) ∧ ModN.ModN (ms + 1 + 1 + 1) (StickElem.A j g (ms + 1))
      (gmul LibInt.intR (ms + 1 + 1 + 1) (mono LibInt.intR (ms + 1 + 1 + 1) jj ε) (StickElem.B (ms + 1) h' α)) := by
  have hk : M + 1 = (j + 1 + 1 + 1) * (j + 1 + 1 + 1) ^ (ms + 1) :=
    hM.trans (Nat.mul_comm ((j + 1 + 1 + 1) ^ (ms + 1)) (j + 1 + 1 + 1))
  have hk₂ : M + 1 = (j * j + 6 * j + 7 + 1 + 1) * (j + 1 + 1 + 1) ^ ms := by
    rw [hM]
    show (j + 1 + 1 + 1) ^ ms * (j + 1 + 1 + 1) * (j + 1 + 1 + 1) = _
    generalize (j + 1 + 1 + 1) ^ ms = Q
    lib_nat
  have hM₂ : j * j + 6 * j + 7 + 1 + 1 = (j + 1 + 1 + 1) * (j + 1 + 1 + 1) := by lib_nat
  have hP0 := P_vanish j M (ms + 1 + 1) hM
  have hMk : LibRing.pw LibInt.intR (Int.ofNat (j + 1 + 1 + 1)) (ms + 1 + 1) = Int.ofNat (M + 1) :=
    (cast_pw (j + 1 + 1 + 1) (ms + 1 + 1)).trans (congrArg Int.ofNat hM.symm)
  have hzl := ValA1.z_ellN j M _ (ms + 1) hk hP0 g hg (ms + 1 + 1) (t + 1) t hN rfl
  have hzo : OrdMul.Ord (ring (j + 1 + 1)) (RedP2.red (j + 1) M (TeichN.psiN (j + 1) M (ms + 1) (t + 1) g))
      (ms + 1 + 1 + 1 + 1) := by
    rw [TeichN.red_psiN (j + 1) M _ hk hpr (ms + 1) (t + 1) g]
    exact z_ord j ms t g hg hN
  exact StickABFull.stick_ab_full j M _ (j * j + 6 * j + 7) _ ms hk hk₂ hM₂ hP0 hpr g hg (ms + 1) t h' hℓ hN hh hP0
    (lt_M j M ms hM) hzl α iv hNα h0 hMk hzo

end StickInst

#print axioms StickInst.pw_mk
#print axioms StickInst.P_vanish
#print axioms StickInst.cast_pw
#print axioms StickInst.pow_pos1
#print axioms StickInst.lt_M
#print axioms StickInst.mul_lt_left
#print axioms StickInst.z_ord
#print axioms StickInst.stick_inst
