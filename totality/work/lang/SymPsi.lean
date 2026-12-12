/-
  lang/SymPsi — T49 (general ℓ, symbol form): **ψ_u(q) is the Stickelberger-weighted product of the P_c symbols**.
  p = J + 2 prime, g of order p − 1 = ℓ(t + 1), ℓ = m + 3 prime, z = g^(t+1) (order ℓ), u^ℓ = 1 in any ring E.
    z_ord       z has exact order ℓ
    psi_sym     x^((p−1)/ℓ) = z^j ⇒ ψ_u(x) = u^j                      (the P_1 symbol read through ψ_u)
    psi_stick   (z^c)^(k_c) = x^((p−1)/ℓ) for 1 ≤ c ≤ ℓ − 1 and v_c + c + 1 = ℓ
                ⇒ ψ_u(x) = u^(Σ_c k_c v_c) = Π_c (u^(k_c))^(v_c)
  With v_c = v_(P_c)(A) (lang/ValC5) the right side is (x/A)_ℓ := Π_c (x/P_c)^(v_(P_c)(A)), and the left side
  is the character of lang/CycFq.cyc_eis_fq (ψ_u(q^(−e)) = φ_u(A)^M): Eisenstein's reciprocity for A.
  Lean 4 core only, proofs by hand (lib_nat), no axioms.
-/
import lang.SymProdZ
import lang.CycChar

namespace SymPsi

open FTAChain ZMod YMChain FiniteRecChain
open FiniteRecChain (ite_neg')

variable (J m t : Nat) (g : Zp (J + 1)) (hg : OrdMul.Ord (ring (J + 1)) g (J + 1))
  (hN : J + 1 = (m + 1 + 1 + 1) * (t + 1))

include hg hN in
/-- **z = g^((p−1)/ℓ) has exact order ℓ**. -/
theorem z_ord : OrdMul.Ord (ring (J + 1)) (Frobenius.pw (ring (J + 1)) g (t + 1)) (m + 1 + 1 + 1) := by
  refine ⟨?_, fun r hr => ?_⟩
  · have e : (t + 1) * (m + 1 + 1 + 1) = J + 1 := by rw [hN]; lib_nat
    rw [SymProdZ.pw_pw, e]; exact hg.1
  · rw [SymProdZ.pw_pw] at hr
    obtain ⟨c, hc⟩ := hg.2 _ hr
    have e : (t + 1) * r = (t + 1) * ((m + 1 + 1 + 1) * c) := by rw [hc, hN]; lib_nat
    exact ⟨c, Nat.eq_of_mul_eq_mul_left (Nat.succ_pos t) e⟩

include hg hN in
/-- **the P_1 symbol through ψ_u**: x^((p−1)/ℓ) = z^j ⇒ ψ_u(x) = u^j. -/
theorem psi_sym (hpr : ∀ d, Dv d (J + 1 + 1) → d = 1 ∨ d = J + 1 + 1)
    {S : Type} (E : DetChain.CRing S) (u : S) (hu : Frobenius.pw E u (m + 1 + 1 + 1) = E.one)
    (x : Zp (J + 1)) (hx : x ≠ (ring (J + 1)).zero) (j : Nat)
    (hj : Frobenius.pw (ring (J + 1)) x (t + 1) = Frobenius.pw (ring (J + 1)) (Frobenius.pw (ring (J + 1)) g (t + 1)) j) :
    CycChar.psi J g E u x = Frobenius.pw E u j := by
  have hd := (DLogF.dlog_spec J hpr g hg x hx).1
  have h1 : Frobenius.pw (ring (J + 1)) (Frobenius.pw (ring (J + 1)) g (t + 1)) (DLogF.dlog J g x)
      = Frobenius.pw (ring (J + 1)) (Frobenius.pw (ring (J + 1)) g (t + 1)) j := by
    have e : (t + 1) * DLogF.dlog J g x = DLogF.dlog J g x * (t + 1) := by lib_nat
    rw [SymProdZ.pw_pw, e, ← SymProdZ.pw_pw, hd]
    exact hj
  have h2 := SymProdZ.exp_eq m (ring (J + 1)) _ (z_ord J m t g hg hN) _ _ h1
  show (if x = (ring (J + 1)).zero then E.zero else Frobenius.pw E u (DLogF.dlog J g x)) = Frobenius.pw E u j
  rw [ite_neg' _ _ hx, SymProdW.pw_md m E u hu (DLogF.dlog J g x), h2, ← SymProdW.pw_md m E u hu j]

include hg hN in
/-- **ψ_u(x) = Π_c (u^(k_c))^(v_c)**: the character of Eisenstein's relation is the Stickelberger-weighted
  product of the P_c symbols (z^c)^(k_c) = x^((p−1)/ℓ). -/
theorem psi_stick (hpr : ∀ d, Dv d (J + 1 + 1) → d = 1 ∨ d = J + 1 + 1)
    (hℓ : ∀ d, Dv d (m + 1 + 1 + 1) → d = 1 ∨ d = m + 1 + 1 + 1)
    {S : Type} (E : DetChain.CRing S) (u : S) (hu : Frobenius.pw E u (m + 1 + 1 + 1) = E.one)
    (x : Zp (J + 1)) (hx : x ≠ (ring (J + 1)).zero) (k v : Nat → Nat)
    (hk : ∀ c, 1 ≤ c → c < m + 1 + 1 + 1 →
      Frobenius.pw (ring (J + 1)) (Frobenius.pw (ring (J + 1)) (Frobenius.pw (ring (J + 1)) g (t + 1)) c) (k c)
        = Frobenius.pw (ring (J + 1)) x (t + 1))
    (hv : ∀ c, 1 ≤ c → c < m + 1 + 1 + 1 → v c + c + 1 = m + 1 + 1 + 1) :
    CycChar.psi J g E u x = Frobenius.pw E u (SymProdW.T k v (m + 1 + 1)) := by
  have hk1 := hk 1 (Nat.le_refl 1) (Nat.succ_lt_succ (Nat.succ_pos _))
  have hj : Frobenius.pw (ring (J + 1)) x (t + 1)
      = Frobenius.pw (ring (J + 1)) (Frobenius.pw (ring (J + 1)) g (t + 1)) (1 * k 1) := by
    rw [← SymProdZ.pw_pw]; exact hk1.symm
  rw [psi_sym J m t g hg hN hpr E u hu x hx (1 * k 1) hj]
  exact (SymProdZ.sym_prod_z m hℓ (ring (J + 1)) _ _ (z_ord J m t g hg hN) (1 * k 1) hj.symm k v hk hv E u hu).symm

end SymPsi

#print axioms SymPsi.z_ord
#print axioms SymPsi.psi_sym
#print axioms SymPsi.psi_stick
