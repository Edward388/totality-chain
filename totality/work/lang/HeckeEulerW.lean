/-
  lang/HeckeEulerW — T50, cycle 597: **the Euler product for every Hecke character of ℚ(i)** (multiplicative weight W, W(1) = 1):
    c_W(1) = 1,   c_W(mn) = c_W(m) c_W(n) (coprime odd),   c_W(n₁⋯n_r) = c_W(n₁)⋯c_W(n_r) (pairwise coprime odd).
  With HeckePrimeW/HeckeInertW this determines c_W at every odd n from W(π) at the split primes and W(−q) at the inert ones.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lang.HeckeInertW
import lang.HeckeEuler

namespace HeckeEuler

open FTAChain DetChain LibInt GaussEuclid GaussInt GaussFactor GaussUnique HeckeMult YMChain FiniteRecChain LibGcd

theorem cw_one (W : Int × Int → Int × Int) (hW1 : W (Cyclo4.cyc4 LibInt.intR).one = (Cyclo4.cyc4 LibInt.intR).one) :
    cw W 1 = (Cyclo4.cyc4 LibInt.intR).one := by
  have hI : ∀ z, I 1 z = delta (Cyclo4.cyc4 LibInt.intR) z (Cyclo4.cyc4 LibInt.intR).one := fun z => by
    by_cases hz : PD 1 z
    · rw [I_pos _ _ hz]
      have hu : IsUnit (toGI z) := norm_one _ hz.1
      have h1 := GaussCube.unit_primary (toGI z) gone hu GaussCube.prim_one (by rw [HeckeInert.gone_right]; exact hz.2)
      unfold delta; rw [ite_pos' _ _ (toGI_inj z (Cyclo4.cyc4 LibInt.intR).one h1)]
    · rw [I_neg _ _ hz]
      unfold delta; rw [ite_neg' _ _ (fun e => hz (by rw [e]; exact ⟨rfl, GaussCube.prim_one⟩))]
  unfold cw
  rw [sumK_ext (Cyclo4.cyc4 LibInt.intR) _ _ (fun z => by rw [hI z])]
  rw [pick_box (Cyclo4.cyc4 LibInt.intR) (fun z => W z) (Cyclo4.cyc4 LibInt.intR).one 1 (Nat.le_refl 1) (Nat.zero_le 1)]
  exact hW1

theorem mult2_w (W : Int × Int → Int × Int) (hW : ∀ α β, W ((Cyclo4.cyc4 LibInt.intR).mul α β) = (Cyclo4.cyc4 LibInt.intR).mul (W α) (W β))
    (m n : Nat) (hmo : Odd' m) (hno : Odd' n) (hc : Cop m n) : cw W (m * n) = (Cyclo4.cyc4 LibInt.intR).mul (cw W m) (cw W n) := by
  match m, n, hmo, hno with
  | 0, _, ⟨k, hk⟩, _ => exact absurd (show (0 : Int) = 2 * k + 1 from hk) (fun e => GaussInt.int_odd_ne_even k 0 (e.symm.trans rfl))
  | _, 0, _, ⟨k, hk⟩ => exact absurd (show (0 : Int) = 2 * k + 1 from hk) (fun e => GaussInt.int_odd_ne_even k 0 (e.symm.trans rfl))
  | m' + 1, n' + 1, ⟨km, hm⟩, ⟨kn, hn⟩ =>
    match coprime_bezout hc with
    | ⟨s, t, hst⟩ => exact hecke_mult_w W hW m' n' s t km kn hst hm hn

/-- **The Euler product for c_W.** -/
theorem euler_w (W : Int × Int → Int × Int) (hW : ∀ α β, W ((Cyclo4.cyc4 LibInt.intR).mul α β) = (Cyclo4.cyc4 LibInt.intR).mul (W α) (W β))
    (hW1 : W (Cyclo4.cyc4 LibInt.intR).one = (Cyclo4.cyc4 LibInt.intR).one) : ∀ ns : List Nat, Good ns → cw W (prodN ns) = prodE (ns.map (cw W))
  | [], _ => cw_one W hW1
  | n :: ns, ⟨hn, hc, hg⟩ => by
    show cw W (n * prodN ns) = (Cyclo4.cyc4 LibInt.intR).mul (cw W n) (prodE (ns.map (cw W)))
    rw [mult2_w W hW n _ hn (good_odd ns hg) hc, euler_w W hW hW1 ns hg]

end HeckeEuler

#print axioms HeckeEuler.cw_one
#print axioms HeckeEuler.mult2_w
#print axioms HeckeEuler.euler_w
