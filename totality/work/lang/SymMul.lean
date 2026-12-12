/-
  lang/SymMul — T49 (general ℓ, symbol form): **the symbol (x/A)_ℓ is multiplicative in x** (composite
  moduli). ℓ = m + 3, p − 1 = ℓ(t + 1), u^ℓ = 1, v_c + c + 1 = ℓ.
    T_add      Σ_c (k_c + k'_c) v_c = Σ_c k_c v_c + Σ_c k'_c v_c
    u_p1       u^(p−1) = 1
    sym_mul    ψ_u(xy) = u^(Σ_c k_c v_c)·u^(Σ_c k'_c v_c) = u^(Σ_c (k_c + k'_c) v_c)
               when (z^c)^(k_c) = x^((p−1)/ℓ) and (z^c)^(k'_c) = y^((p−1)/ℓ)
  so (xy/A)_ℓ = (x/A)_ℓ (y/A)_ℓ, and Eisenstein's reciprocity for A (lang/EisRecA) extends to products of primes.
  Lean 4 core only, proofs by hand (lib_nat), no axioms.
-/
import lang.SymPsi

namespace SymMul

open FTAChain ZMod YMChain FiniteRecChain

theorem T_add (k k' v : Nat → Nat) : ∀ n,
    SymProdW.T (fun c => k c + k' c) v n = SymProdW.T k v n + SymProdW.T k' v n
  | 0 => rfl
  | n + 1 => by
    show SymProdW.T (fun c => k c + k' c) v n + (k (n + 1) + k' (n + 1)) * v (n + 1)
      = SymProdW.T k v n + k (n + 1) * v (n + 1) + (SymProdW.T k' v n + k' (n + 1) * v (n + 1))
    rw [T_add k k' v n]
    generalize SymProdW.T k v n = a
    generalize SymProdW.T k' v n = b
    generalize k (n + 1) = x
    generalize k' (n + 1) = y
    generalize v (n + 1) = w
    lib_nat

theorem u_p1 (J m t : Nat) (hN : J + 1 = (m + 1 + 1 + 1) * (t + 1))
    {S : Type} (E : DetChain.CRing S) (u : S) (hu : Frobenius.pw E u (m + 1 + 1 + 1) = E.one) :
    Frobenius.pw E u (J + 1) = E.one := by
  have e : J + 1 = (t + 1) * (m + 1 + 1 + 1) := by rw [hN]; lib_nat
  rw [e]; exact SymProdW.pw_mulE E u _ hu (t + 1)

/-- **(xy/A)_ℓ = (x/A)_ℓ·(y/A)_ℓ** through ψ_u. -/
theorem sym_mul (J m t : Nat) (g : Zp (J + 1)) (hg : OrdMul.Ord (ring (J + 1)) g (J + 1))
    (hN : J + 1 = (m + 1 + 1 + 1) * (t + 1))
    (hpr : ∀ d, Dv d (J + 1 + 1) → d = 1 ∨ d = J + 1 + 1)
    (hℓ : ∀ d, Dv d (m + 1 + 1 + 1) → d = 1 ∨ d = m + 1 + 1 + 1)
    {S : Type} (E : DetChain.CRing S) (u : S) (hu : Frobenius.pw E u (m + 1 + 1 + 1) = E.one)
    (x y : Zp (J + 1)) (hx : x ≠ (ring (J + 1)).zero) (hy : y ≠ (ring (J + 1)).zero) (k k' v : Nat → Nat)
    (hk : ∀ c, 1 ≤ c → c < m + 1 + 1 + 1 →
      Frobenius.pw (ring (J + 1)) (Frobenius.pw (ring (J + 1)) (Frobenius.pw (ring (J + 1)) g (t + 1)) c) (k c)
        = Frobenius.pw (ring (J + 1)) x (t + 1))
    (hk' : ∀ c, 1 ≤ c → c < m + 1 + 1 + 1 →
      Frobenius.pw (ring (J + 1)) (Frobenius.pw (ring (J + 1)) (Frobenius.pw (ring (J + 1)) g (t + 1)) c) (k' c)
        = Frobenius.pw (ring (J + 1)) y (t + 1))
    (hv : ∀ c, 1 ≤ c → c < m + 1 + 1 + 1 → v c + c + 1 = m + 1 + 1 + 1) :
    CycChar.psi J g E u ((ring (J + 1)).mul x y)
      = Frobenius.pw E u (SymProdW.T (fun c => k c + k' c) v (m + 1 + 1)) := by
  rw [CycChar.psi_mul J g E hpr hg u (u_p1 J m t hN E u hu) x y,
    SymPsi.psi_stick J m t g hg hN hpr hℓ E u hu x hx k v hk hv,
    SymPsi.psi_stick J m t g hg hN hpr hℓ E u hu y hy k' v hk' hv, T_add, SymProdW.pw_add]

end SymMul

#print axioms SymMul.T_add
#print axioms SymMul.u_p1
#print axioms SymMul.sym_mul
