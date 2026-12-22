/-
  lib/acc/AccSig3ModP.lean — T46 shared library, P vs NP cell 5' (round 449, window 5 request 2026-12-21 10:55):
  Sigma_3-SAT versus formulas with prime-power moduli.
  Joins Smolensky's bound for moduli p^j (AccTPpLow.smol_lowerPp, AccTPpSize.smol_lowerPpw) with the parity
  projection onto Sigma_3-SAT (window 5 found/Pnp2464.par_sig3): substitution keeps ModPpw (mpp_sub, mpp_par),
  the two parity functions agree (parL_eq), the depth condition is monotone (hd_mono), and so
  sig3_not_modp / sig3_not_modpw bound the size of any formula deciding Sig3Lang.
    mpp_sub, mppL_sub, mpp_tbit, mpp_par, parL_eq, hd_mono, sig3_not_modp, sig3_not_modpw
  Lean 4 core only, proofs by hand, no axioms.
-/
import found.Pnp2464
import lib.acc.AccTPpSize
namespace LibAccSig3ModP
set_option autoImplicit false
open Found.Pnp815 (AF AFL evA dpA szA)
open LibAccCompose (substA substL)
open LibAccEwAF2 (asgB)
open LibAccSig3Bin (Sig3Lang)

mutual
/-- Substituting formulas with prime-power moduli keeps ModPpw. -/
theorem mpp_sub (k J : Nat) (σ : Nat → AF) (hM : ∀ i, LibAccTPp.ModPpw k J (σ i)) :
    ∀ f : AF, LibAccTPp.ModPpw k J f → LibAccTPp.ModPpw k J (substA σ f)
  | .var i, _ => hM i
  | .neg f, h => mpp_sub k J σ hM f h
  | .andG l, h => mppL_sub k J σ hM l h
  | .orG l, h => mppL_sub k J σ hM l h
  | .modG _ l, h => ⟨h.1, mppL_sub k J σ hM l h.2⟩
theorem mppL_sub (k J : Nat) (σ : Nat → AF) (hM : ∀ i, LibAccTPp.ModPpw k J (σ i)) :
    ∀ l : AFL, LibAccTPp.ModPpwL k J l → LibAccTPp.ModPpwL k J (substL σ l)
  | .nil, _ => True.intro
  | .cons f l, h => ⟨mpp_sub k J σ hM f h.1, mppL_sub k J σ hM l h.2⟩
end

theorem mpp_tbit (k J : Nat) : ∀ s : Sum Bool Nat, LibAccTPp.ModPpw k J (LibAccSatLb.tbit s)
  | Sum.inl true => True.intro
  | Sum.inl false => True.intro
  | Sum.inr _ => True.intro

/-- The parity projection keeps prime-power moduli. -/
theorem mpp_par (k J m W : Nat) (g : AF) (h : LibAccTPp.ModPpw k J g) :
    LibAccTPp.ModPpw k J (substA (Found.Pnp2464.sigS m W) g) :=
  mpp_sub k J _ (fun _ => mpp_tbit k J _) g h

/-- The two parity functions agree. -/
theorem parL_eq : ∀ y : List Bool, Found.Pnp2464.parL y = LibAccF3Par.parX y
  | [] => rfl
  | b :: u => by
    show xor b (Found.Pnp2464.parL u) = xor b (LibAccF3Par.parX u)
    rw [parL_eq u]

/-- The depth condition for g gives the one for the projected formula. -/
theorem hd_mono (k t J d e m : Nat) (htk : 1 ≤ t * k) (hde : d ≤ e)
    (hD : 16 * (((t * k) ^ (((k + 1) ^ J + 3) * e) + 1) * ((t * k) ^ (((k + 1) ^ J + 3) * e) + 1)) ≤ 3 * m + 1) :
    16 * (((t * k) ^ (((k + 1) ^ J + 3) * d) + 1) * ((t * k) ^ (((k + 1) ^ J + 3) * d) + 1)) ≤ 3 * m + 1 := by
  have h1 : (t * k) ^ (((k + 1) ^ J + 3) * d) ≤ (t * k) ^ (((k + 1) ^ J + 3) * e) :=
    LibAccEwParam.pow_le_exp htk (Nat.mul_le_mul_left _ hde)
  have h2 := Nat.add_le_add_right h1 1
  exact Nat.le_trans (Nat.mul_le_mul_left 16 (Nat.mul_le_mul h2 h2)) hD

/-- **Sigma_3-SAT is not decided by small formulas with prime-power moduli p^j (p = k + 1 odd prime).**
  If g decides Sig3Lang on inputs of length NS (m + m) W, then the projected formula computes parity of
  m + m bits, so Smolensky's bound applies to it. -/
theorem sig3_not_modp (k : Nat) (hk : 1 ≤ k) (hq : LibZp.Prime1 k) (hO : Int) (hh : ((k + 1 : Nat) : Int) = 2 * hO - 1)
    (m W K t J : Nat) (hJ : J ≤ K) (hK2 : 2 ≤ K) (ht : 1 ≤ t)
    (L : List Bool → Bool) (hL : ∀ y, (L y = true → Sig3Lang y) ∧ (Sig3Lang y → L y = true))
    (hW : m + m + 4 ≤ 2 ^ W) (g : AF) (hm : LibAccTPp.ModPpw k J g) (hK : LibAccEwAF3.FanK K g)
    (hg : ∀ y : List Bool, y.length = Found.Pnp2464.NS (m + m) W → evA (asgB y) g = L y)
    (hD : 16 * (((t * k) ^ (((k + 1) ^ J + 3) * (dpA g + 1)) + 1) * ((t * k) ^ (((k + 1) ^ J + 3) * (dpA g + 1)) + 1)) ≤ 3 * m + 1) :
    (k + 1) ^ t ≤ 4 * szA (LibAccTPp.tPp k J (substA (Found.Pnp2464.sigS (m + m) W) g)) :=
  LibAccTPpLow.smol_lowerPp k hk hq hO hh m K t J hJ hK2 ht _ (mpp_par k J (m + m) W g hm)
    (Found.Pnp2464.fan_par (m + m) W K g hK)
    (fun y hy => by rw [Found.Pnp2464.par_sig3 L hL (m + m) W hW g hg y hy, parL_eq])
    (hd_mono k t J _ _ m (Nat.mul_le_mul ht hk) (Found.Pnp2464.dp_par (m + m) W g) hD)

/-- The same bound in the size measure wz of the projected formula. -/
theorem sig3_not_modpw (k : Nat) (hk : 1 ≤ k) (hq : LibZp.Prime1 k) (hO : Int) (hh : ((k + 1 : Nat) : Int) = 2 * hO - 1)
    (m W K t J : Nat) (hJ : J ≤ K) (hK2 : 2 ≤ K) (ht : 1 ≤ t)
    (L : List Bool → Bool) (hL : ∀ y, (L y = true → Sig3Lang y) ∧ (Sig3Lang y → L y = true))
    (hW : m + m + 4 ≤ 2 ^ W) (g : AF) (hm : LibAccTPp.ModPpw k J g) (hK : LibAccEwAF3.FanK K g)
    (hg : ∀ y : List Bool, y.length = Found.Pnp2464.NS (m + m) W → evA (asgB y) g = L y)
    (hD : 16 * (((t * k) ^ (((k + 1) ^ J + 3) * (dpA g + 1)) + 1) * ((t * k) ^ (((k + 1) ^ J + 3) * (dpA g + 1)) + 1)) ≤ 3 * m + 1) :
    (k + 1) ^ t ≤ 4 * (3 * LibAccT9Size.wz (substA (Found.Pnp2464.sigS (m + m) W) g)) ^
      (LibAccTPpSize.GJp k J ^ dpA (substA (Found.Pnp2464.sigS (m + m) W) g)) :=
  LibAccTPpSize.smol_lowerPpw k hk hq hO hh m K t J hJ hK2 ht _ (mpp_par k J (m + m) W g hm)
    (Found.Pnp2464.fan_par (m + m) W K g hK)
    (fun y hy => by rw [Found.Pnp2464.par_sig3 L hL (m + m) W hW g hg y hy, parL_eq])
    (hd_mono k t J _ _ m (Nat.mul_le_mul ht hk) (Found.Pnp2464.dp_par (m + m) W g) hD)

end LibAccSig3ModP

#print axioms LibAccSig3ModP.mpp_sub
#print axioms LibAccSig3ModP.mppL_sub
#print axioms LibAccSig3ModP.mpp_tbit
#print axioms LibAccSig3ModP.mpp_par
#print axioms LibAccSig3ModP.parL_eq
#print axioms LibAccSig3ModP.hd_mono
#print axioms LibAccSig3ModP.sig3_not_modp
#print axioms LibAccSig3ModP.sig3_not_modpw
