/-
  lang/EisRecV — T49 (every odd prime ℓ = m + 3, symbol form): **Eisenstein's reciprocity for A with the
  Stickelberger valuations in one statement**.
    subN, subN_add     truncated subtraction by structural recursion; (b + d) − b = d
    vS_spec            v_c := ℓ − 1 − c satisfies v_c + c + 1 = ℓ (1 ≤ c ≤ ℓ − 1)
    eis_recip_val      (1) ι_(N,c)(A) = P^(v_c)·U, U a unit mod p, for every 1 ≤ c ≤ ℓ − 1   (lang/ValC5)
                       (2) φ_u(A)^M = u^(Σ_c k_c v_c) = Π_c (u^(k_c))^(v_c)              (lang/EisRecA)
  i.e. (A) = Π_c P_c^(v_c) at every P_c above p, and (A/𝔮)_ℓ = (q^(−e)/A)_ℓ with the same exponents v_c.
  Lean 4 core only, proofs by hand (lib_nat), no axioms.
-/
import lang.EisRecA
import lang.ValC5

namespace EisRecV

open FTAChain ZMod YMChain FiniteRecChain DetChain Frobenius GroupRing GroupRingFrob CharSumGen

def subN : Nat → Nat → Nat
  | a, 0 => a
  | 0, _ + 1 => 0
  | a + 1, b + 1 => subN a b

theorem subN_zero : ∀ a, subN a 0 = a
  | 0 => rfl
  | _ + 1 => rfl

theorem subN_add : ∀ b d, subN (b + d) b = d
  | 0, d => by
    have e : 0 + d = d := by lib_nat
    rw [e, subN_zero]
  | b + 1, d => by
    have e : b + 1 + d = (b + d) + 1 := by lib_nat
    rw [e]
    exact subN_add b d

theorem add_rc (a b : Nat) : ∀ c, a + c = b + c → a = b
  | 0, h => h
  | c + 1, h => add_rc a b c (Nat.succ.inj h)

/-- v_c := ℓ − 1 − c (ℓ = kk + 2). -/
def vS (kk c : Nat) : Nat := subN (kk + 1) c

/-- the Stickelberger exponent below ℓ − 1: c' + d = kk ⇒ v_(c'+1) = d. -/
theorem vS_eq (kk c' d : Nat) (h : c' + d = kk) : vS kk (c' + 1) = d := by
  show subN kk c' = d
  rw [← h]; exact subN_add c' d

theorem vS_spec (kk : Nat) : ∀ c, 1 ≤ c → c < kk + 1 + 1 → vS kk c + c + 1 = kk + 1 + 1
  | 0, h1, _ => nomatch h1
  | c' + 1, _, h2 => by
    obtain ⟨d, hd⟩ := SymProdZ.le_ex (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ h2))
    rw [vS_eq kk c' d hd, ← hd]
    lib_nat

/-- **Eisenstein's reciprocity for A with its valuations**: (1) v_(P_c)(A) = ℓ − 1 − c for every c, and
  (2) φ_u(A)^Me = u^(Σ_c k_c (ℓ − 1 − c)). -/
theorem eis_recip_val (j Mp kp J₂ k₂ N'' : Nat) (hk : Mp + 1 = (j + 1 + 1 + 1) * kp) (hk₂ : Mp + 1 = (J₂ + 1 + 1) * k₂)
    (hM₂ : J₂ + 1 + 1 = (j + 1 + 1 + 1) * (j + 1 + 1 + 1))
    (hN0 : pw (ring Mp) (nsm (ring Mp) (j + 1 + 1 + 1) (ring Mp).one) (N'' + 1 + 1) = (ring Mp).zero)
    (hpr : ∀ d, Dv d (j + 1 + 1 + 1) → d = 1 ∨ d = j + 1 + 1 + 1)
    (g : Zp (j + 1 + 1)) (hg : OrdMul.Ord (ring (j + 1 + 1)) g (j + 1 + 1))
    (m t : Nat) (hℓ : ∀ d, Dv d (m + 1 + 1 + 1) → d = 1 ∨ d = m + 1 + 1 + 1)
    (hN : j + 1 + 1 = (m + 1 + 1 + 1) * (t + 1))
    (k' : Nat) (hq : ∀ d, Dv d (k' + 1 + 1) → d = 1 ∨ d = k' + 1 + 1) (e : Nat)
    (hQ : nsm (ring (j + 1 + 1)) ((k' + 1 + 1) ^ e) (ring (j + 1 + 1)).one ≠ (ring (j + 1 + 1)).zero)
    (Me : Nat) (hqn : (k' + 1 + 1) ^ e = (m + 1 + 1 + 1) * Me + 1)
    (hp : nsm (ring (k' + 1)) (j + 1 + 1 + 1) (ring (k' + 1)).one ≠ (ring (k' + 1)).zero) (s : Nat) (hs : Me = (k' + 1) * s)
    (k : Nat → Nat)
    (hkc : ∀ c, 1 ≤ c → c < m + 1 + 1 + 1 →
      pw (ring (j + 1 + 1)) (pw (ring (j + 1 + 1)) (pw (ring (j + 1 + 1)) g (t + 1)) c) (k c)
        = pw (ring (j + 1 + 1))
            (pw (ring (j + 1 + 1)) (nsm (ring (j + 1 + 1)) ((k' + 1 + 1) ^ e) (ring (j + 1 + 1)).one) (j + 1)) (t + 1)) :
    (∀ c' f, f + 1 = (t + 1) * (c' + 1) → c' + 1 + 1 ≤ m + 1 + 1 + 1 →
      ∃ U, CycEis.phz (ring Mp) (m + 1 + 1) (TeichN.psiN (j + 1) Mp (N'' + 1) (f + 1) g)
          (EisBridge.AA (gring LibInt.intR (m + 1 + 1)) j (CycPrim.chi (m + 1 + 1) j g) (m + 1)) =
          (ring Mp).mul (pw (ring Mp) (nsm (ring Mp) (j + 1 + 1 + 1) (ring Mp).one) (vS (m + 1) (c' + 1))) U ∧
        RedP2.red (j + 1) Mp U ≠ (ring (j + 1 + 1)).zero) ∧
    pw (CycRing.cyc (ring (k' + 1)) (m + 1 + 1))
        (CycEis.phz (CycRing.cyc (ring (k' + 1)) (m + 1 + 1)) (m + 1 + 1) (CycUnit.u (ring (k' + 1)) (m + 1 + 1))
          (EisBridge.AA (gring LibInt.intR (m + 1 + 1)) j (CycPrim.chi (m + 1 + 1) j g) (m + 1))) Me
      = pw (CycRing.cyc (ring (k' + 1)) (m + 1 + 1)) (CycUnit.u (ring (k' + 1)) (m + 1 + 1))
          (SymProdW.T k (vS (m + 1)) (m + 1 + 1)) := by
  refine ⟨fun c' f hf hcl => ?_, EisRecA.eis_recip_A j g hpr hg m t hℓ hN k' hq e hQ Me hqn hp s hs k (vS (m + 1)) hkc
    (vS_spec (m + 1))⟩
  obtain ⟨v, U, hv, hU, hU0⟩ := ValC5.A_val_all j Mp kp J₂ k₂ N'' hk hk₂ hM₂ hN0 hpr g hg (m + 1) t c' f hN hf hcl hℓ
  obtain ⟨d, hd⟩ := SymProdZ.le_ex (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ hcl))
  have hvd : v = d := add_rc v d c' (by rw [hv, ← hd]; lib_nat)
  refine ⟨U, ?_, hU0⟩
  rw [vS_eq (m + 1) c' d hd, ← hvd]
  exact hU

end EisRecV

#print axioms EisRecV.subN_zero
#print axioms EisRecV.subN_add
#print axioms EisRecV.add_rc
#print axioms EisRecV.vS_eq
#print axioms EisRecV.vS_spec
#print axioms EisRecV.eis_recip_val
