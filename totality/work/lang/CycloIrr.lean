/-
  lang/CycloIrr — the cyclotomic polynomial Φ_p = 1 + y + … + y^(p−1) is irreducible over ℚ for every prime p, and
  ℚ(ζ_p) = ℚ[y]/(Φ_p) is a number field (P1a). Φ_p(y + 1) = Σ_k C(p, k + 1) y^k (hockey stick, Pascal's rule),
  p | C(p, k + 1) for k + 1 < p (Frobenius.dv_choose), C(p, 1) = p, so Eisenstein (EisenCrit) applies to
  Φ_p(y + 1), and CompY1.irr_of_sh brings it back to Φ_p.
    rep, len_rep, cf_rep_lo, van_rep    Φ_p as a list of ones, its length and coefficients
    c0, c1                              C(n, 0) = 1, C(n, 1) = n
    hockey                              the coefficients of Φ_n(y + 1)
    phi_monic, phi_deg                  Φ_p is monic of degree p − 1
    phi_irr                             Φ_p is irreducible over ℚ
    nfCyc                               ℚ(ζ_p) as an NF
  Lean 4 core plus lang/EisenCrit, lang/CompY1, lang/Frobenius; proofs by hand (concrete values by rfl), no axioms.
-/
import lang.EisenCrit
import lang.CompY1
import lang.Frobenius

namespace CycloIrr

open NumField ZPDeg ZPDeg2 ZPRed2 CompY1 Frobenius

/-- Φ_n = 1 + y + … + y^(n−1). -/
def rep (n : Nat) : ZP := List.replicate n 1

theorem len_rep : ∀ n, (rep n).length = n
  | 0 => rfl
  | n + 1 => congrArg Nat.succ (len_rep n)

theorem cf_rep_lo : ∀ q i, i ≤ q → cf (rep (q + 1)) i = 1
  | _, 0, _ => rfl
  | 0, i + 1, h => absurd h (Nat.not_succ_le_zero i)
  | q + 1, i + 1, h => cf_rep_lo q i (Nat.le_of_succ_le_succ h)

theorem van_rep (q : Nat) : VanAbove (rep (q + 1)) q := fun i => by
  have e := cf_len (rep (q + 1)) i
  rw [len_rep] at e
  exact e

theorem c0 : ∀ n, C n 0 = 1
  | 0 => rfl
  | _ + 1 => rfl

theorem c1 : ∀ n, C n 1 = n
  | 0 => rfl
  | n + 1 => by
    show C n 0 + C n 1 = n + 1
    rw [c0, c1 n]
    lib_nat

/-- **the coefficients of Φ_n(y + 1)**: C(n, k + 1). -/
theorem hockey : ∀ n k, cf (sh1 (rep n)) k = Int.ofNat (C n (k + 1))
  | 0, _ => rfl
  | n + 1, 0 => by
    show cf (sh1 (1 :: rep n)) 0 = Int.ofNat (C n 0 + C n 1)
    rw [cf_sh, c0]
    show (1 : Int) + (cf (sh1 (rep n)) 0 + 0) = 1 + Int.ofNat (C n (0 + 1))
    rw [hockey n 0]
    lib_int
  | n + 1, k + 1 => by
    show cf (sh1 (1 :: rep n)) (k + 1) = Int.ofNat (C n (k + 1) + C n (k + 1 + 1))
    rw [cf_sh]
    show cf [] k + (cf (sh1 (rep n)) (k + 1) + cf (sh1 (rep n)) k) = Int.ofNat (C n (k + 1)) + Int.ofNat (C n (k + 1 + 1))
    rw [cf_nil, hockey n (k + 1), hockey n k]
    lib_int

theorem top_rep (q : Nat) : cf (rep (q + 1)) q = 1 := cf_rep_lo q q (Nat.le_refl q)

theorem one_ne_zero' : (1 : Int) ≠ 0 := fun e => ZPDeg2.zero_ne_one' e.symm

theorem phi_monic (q : Nat) : Monic (rep (q + 1)) := monic_of_top _ q (van_rep q) (top_rep q)

theorem phi_deg (q : Nat) : degZ (rep (q + 1)) = q :=
  deg_of_top _ q (van_rep q) (by rw [top_rep]; exact one_ne_zero')

/-- **Φ_p is irreducible over ℚ**, p = j + 2 prime. -/
theorem phi_irr (j : Nat) (hp : PrimeN (j + 1 + 1)) : IrrQ (rep (j + 1 + 1)) := by
  have st := sh_top (rep (j + 1 + 1)) (j + 1) (van_rep (j + 1))
  rw [top_rep] at st
  have hmon : Monic (sh1 (rep (j + 1 + 1))) := monic_of_top _ _ st.1 st.2
  have hdeg : degZ (sh1 (rep (j + 1 + 1))) = j + 1 :=
    deg_of_top _ _ st.1 (by rw [st.2]; exact one_ne_zero')
  have hpr := SplitI.hpr_of _ hp
  apply irr_of_sh
  apply EisenCrit.eisenstein j hpr _ hmon (j + 1) hdeg
  · intro i hi
    rw [hockey]
    match le_ex hi with
    | ⟨d, hd⟩ =>
      match dv_choose j i hpr ⟨d, by rw [hd]; lib_nat⟩ with
      | ⟨q, hq⟩ => exact ⟨Int.ofNat q, by
          rw [hq]
          show Int.ofNat q * Int.ofNat (j + 1 + 1) = Int.ofNat (j + 1 + 1) * Int.ofNat q
          lib_int⟩
  · intro ⟨u, hu⟩
    rw [hockey] at hu
    have hu2 : Int.ofNat (j + 1 + 1) = Int.ofNat (j + 1 + 1) * Int.ofNat (j + 1 + 1) * u :=
      (congrArg Int.ofNat (c1 (j + 1 + 1))).symm.trans hu
    have e : Int.ofNat (j + 1 + 1) * (1 - Int.ofNat (j + 1 + 1) * u) = 0 := by
      rw [(by lib_int : Int.ofNat (j + 1 + 1) * (1 - Int.ofNat (j + 1 + 1) * u)
        = Int.ofNat (j + 1 + 1) - Int.ofNat (j + 1 + 1) * Int.ofNat (j + 1 + 1) * u)]
      rw [← hu2]
      lib_int
    match AutI.mul_zero_or _ _ e with
    | Or.inl e0 => exact Nat.noConfusion (Int.ofNat.inj e0)
    | Or.inr e1 =>
      exact SplitI.int_ndvd_one (j + 1 + 1) hp.1 u (by
        rw [(by lib_int : (1 : Int) - 0 = (1 - Int.ofNat (j + 1 + 1) * u) + Int.ofNat (j + 1 + 1) * u), e1]
        lib_int)

/-- **ℚ(ζ_p)**, p = j + 2 prime. -/
def nfCyc (j : Nat) (hp : PrimeN (j + 1 + 1)) : NF where
  f := rep (j + 1 + 1)
  monic := phi_monic (j + 1)
  pos := by rw [phi_deg]; exact Nat.succ_le_succ (Nat.zero_le j)
  irr := phi_irr j hp

end CycloIrr

#print axioms CycloIrr.rep
#print axioms CycloIrr.len_rep
#print axioms CycloIrr.cf_rep_lo
#print axioms CycloIrr.van_rep
#print axioms CycloIrr.c0
#print axioms CycloIrr.c1
#print axioms CycloIrr.hockey
#print axioms CycloIrr.top_rep
#print axioms CycloIrr.one_ne_zero'
#print axioms CycloIrr.phi_monic
#print axioms CycloIrr.phi_deg
#print axioms CycloIrr.phi_irr
#print axioms CycloIrr.nfCyc
