/-
  lib/PhiDomain.lean — T46 shared library (G1653): ℤ[ζ_ℓ] is an integral domain (ℓ = n + 2 prime, n ≥ 1).
  Route: (1 − ζ)-adic valuation. ε : ℤ[ζ] → 𝔽_ℓ has kernel (1 − ζ), 𝔽_ℓ has no zero divisors, (1 − ζ) cancels,
  and (1 − ζ)^(ℓr) ∈ ℓ^r ℤ[ζ]; no irreducibility of Φ_ℓ is used.

    ell_field      a finite field of characteristic ℓ (LibFpData.fpData)
    pi_cancel      (1 − ζ)·X = 0 ⇒ X = 0
    pi_pow_cancel  (1 − ζ)^i·X = 0 ⇒ X = 0
    split_val      AB = 0 ⇒ for every m, A = π^i C, B = π^j D with i + j = m
    int_small      |x| < N, x ∈ N ℤ ⇒ x = 0
    coeff_dvd      A = π^(ℓr + d)·C ⇒ every coordinate of A lies in ℓ^r ℤ
    two_cases      i + j = a + a ⇒ a ≤ i ∨ a ≤ j
    phi_domain     AB = 0, A ≠ 0 ⇒ B = 0
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ValOneMinus
import lib.EpsHom
import lib.CycUnit
import lib.FpData
import lib.ChebPow

namespace LibPhiDomain
open DetChain LibRing LibSum LibSemi LibTPoly LibKumFrob LibMonicQuot LibPhiRed

variable (n : Nat)

theorem ell_field (hn : 1 ≤ n) (hl : LibPrimePow.Prime (n + 2)) :
    ∃ T : Type, ∃ G : LibKumTower.FFData T, G.p1 + 1 = n + 2 := by
  obtain ⟨j, hj⟩ := LibFrobEll.prime_odd n hn hl
  have e : n + 1 = 2 * j := Nat.succ.inj hj
  have hp1 : LibZp.Prime1 (n + 1) := LibPrimeB.prime1_of_prime hl
  cases j with
  | zero => exact Nat.noConfusion e
  | succ m =>
    have e' : n + 1 = LibEulerCrit.k m := e
    have hp : LibZp.Prime1 (LibEulerCrit.k m) := e' ▸ hp1
    exact ⟨_, LibFpData.fpData m hp, show LibEulerCrit.k m + 1 = n + 2 by rw [← e']⟩

def pi : TP Int n := LibNormOneMinus.oneSubT n

theorem pi_cancel (hn : 1 ≤ n) (X : TP Int n) (h : (phiR n).mul (pi n) X = (phiR n).zero) : X = (phiR n).zero := by
  refine LibCycUnit.phi_cancel n hn X ?_
  have e : (phiR n).mul (sub (phiR n) (tt LibInt.intR n) (phiR n).one) X = (phiR n).neg ((phiR n).mul (pi n) X) := by
    show _ = (phiR n).neg ((phiR n).mul ((phiR n).add (phiR n).one ((phiR n).neg (tt LibInt.intR n))) X)
    unfold sub; generalize tt LibInt.intR n = t; lib_ring
  rw [e, h]; lib_ring

theorem pi_pow_cancel (hn : 1 ≤ n) : ∀ i (X : TP Int n), (phiR n).mul (pw (phiR n) (pi n) i) X = (phiR n).zero → X = (phiR n).zero
  | 0, X, h => by
    have e : X = (phiR n).mul (pw (phiR n) (pi n) 0) X := by show X = (phiR n).mul (phiR n).one X; lib_ring
    rw [e]; exact h
  | i + 1, X, h => by
    refine pi_cancel n hn X (pi_pow_cancel hn i _ ?_)
    rw [← h]; show _ = (phiR n).mul ((phiR n).mul (pw (phiR n) (pi n) i) (pi n)) X
    generalize pw (phiR n) (pi n) i = u; generalize pi n = p; lib_ring

theorem split_val (hn : 1 ≤ n) {T : Type} (G : LibKumTower.FFData T) (hpG : G.p1 + 1 = n + 2) (A B : TP Int n)
    (hAB : (phiR n).mul A B = (phiR n).zero) : ∀ m, ∃ i j, i + j = m ∧
      (∃ C, A = (phiR n).mul (pw (phiR n) (pi n) i) C) ∧ (∃ D, B = (phiR n).mul (pw (phiR n) (pi n) j) D)
  | 0 => ⟨0, 0, rfl, ⟨A, by show A = (phiR n).mul (phiR n).one A; lib_ring⟩, ⟨B, by show B = (phiR n).mul (phiR n).one B; lib_ring⟩⟩
  | m + 1 => by
    obtain ⟨i, j, hij, ⟨C, hC⟩, ⟨D, hD⟩⟩ := split_val hn G hpG A B hAB m
    have hCD : (phiR n).mul C D = (phiR n).zero := by
      refine pi_pow_cancel n hn (i + j) _ ?_
      rw [← hAB, hC, hD, LibChebPow.pw_add (phiR n)]
      generalize pw (phiR n) (pi n) i = u; generalize pw (phiR n) (pi n) j = v; lib_ring
    have hh := LibEpsHom.eps_hom G.K n (hpG ▸ G.hch)
    have he : G.K.mul (LibEpsHom.eps G.K n C) (LibEpsHom.eps G.K n D) = G.K.zero := by
      rw [← hh.2.2.2, hCD]; exact hh.1
    cases G.nozd _ _ he with
    | inl hc =>
      obtain ⟨C', hC'⟩ := LibEpsHom.eps_ker n hn G hpG C hc
      refine ⟨i + 1, j, ?_, ⟨C', ?_⟩, ⟨D, hD⟩⟩
      · rw [← hij]; show i + 1 + j = i + j + 1; lib_nat
      · rw [hC, hC']; show _ = (phiR n).mul ((phiR n).mul (pw (phiR n) (pi n) i) (pi n)) C'
        generalize pw (phiR n) (pi n) i = u; show (phiR n).mul u ((phiR n).mul (pi n) C') = _
        generalize pi n = p; lib_ring
    | inr hd =>
      obtain ⟨D', hD'⟩ := LibEpsHom.eps_ker n hn G hpG D hd
      refine ⟨i, j + 1, ?_, ⟨C, hC⟩, ⟨D', ?_⟩⟩
      · rw [← hij]; rfl
      · rw [hD, hD']; show _ = (phiR n).mul ((phiR n).mul (pw (phiR n) (pi n) j) (pi n)) D'
        generalize pw (phiR n) (pi n) j = u; show (phiR n).mul u ((phiR n).mul (pi n) D') = _
        generalize pi n = p; lib_ring

theorem int_small (x : Int) (N : Nat) (hlt : x.natAbs < N) (h : ∃ q : Int, x = LibInt.intR.mul q (Int.ofNat N)) : x = 0 := by
  obtain ⟨q, hq⟩ := h
  revert hlt hq
  cases N with
  | zero => intro hlt; exact absurd hlt (Nat.not_lt_zero _)
  | succ p' => intro hlt hq; exact LibIntZeroAllP.small_mul p' x q hlt hq

theorem coeff_dvd (hn : 1 ≤ n) (hl : LibPrimePow.Prime (n + 2)) (r d : Nat) (A C : TP Int n)
    (h : A = (phiR n).mul (pw (phiR n) (pi n) ((n + 2) * r + d)) C) (k : Nat) :
    ∃ q : Int, coeff LibInt.intR n A k = LibInt.intR.mul q (Int.ofNat ((n + 2) ^ r)) := by
  obtain ⟨W, hW⟩ := LibValOneMinus.one_sub_pow_ell n hn hl r
  refine ⟨coeff LibInt.intR n ((phiR n).mul W ((phiR n).mul (pw (phiR n) (pi n) d) C)) k, ?_⟩
  rw [h, LibChebPow.pw_add (phiR n)]
  show coeff LibInt.intR n ((phiR n).mul ((phiR n).mul (pw (phiR n) (LibNormOneMinus.oneSubT n) ((n + 2) * r)) _) C) k = _
  rw [hW, LibValOneMinus.castN_phi]
  have e : (phiR n).mul ((phiR n).mul ((phiR n).mul (mono LibInt.intR n 0 (Int.ofNat ((n + 2) ^ r))) W) (pw (phiR n) (pi n) d)) C
      = (phiR n).mul (mono LibInt.intR n 0 (Int.ofNat ((n + 2) ^ r))) ((phiR n).mul W ((phiR n).mul (pw (phiR n) (pi n) d) C)) := by
    generalize mono LibInt.intR n 0 (Int.ofNat ((n + 2) ^ r)) = c; generalize pw (phiR n) (pi n) d = u; lib_ring
  rw [e]
  show coeff LibInt.intR n ((qR LibInt.intR n (phig n) (phig_supp n)).mul (mono LibInt.intR n 0 (Int.ofNat ((n + 2) ^ r))) _) k = _
  rw [LibQNorm.coeff_cmul]
  exact LibInt.intR.mul_comm _ _

theorem two_cases (i j a : Nat) (h : i + j = a + a) : a ≤ i ∨ a ≤ j := by
  cases Nat.lt_or_ge i a with
  | inr hi => exact Or.inl hi
  | inl hi =>
    cases Nat.lt_or_ge j a with
    | inr hj => exact Or.inr hj
    | inl hj => exact absurd (h ▸ Nat.add_lt_add hi hj) (Nat.lt_irrefl _)

/-- **ℤ[ζ_ℓ] has no zero divisors.** -/
theorem phi_domain (hn : 1 ≤ n) (hl : LibPrimePow.Prime (n + 2)) (A B : TP Int n)
    (hAB : (phiR n).mul A B = (phiR n).zero) (hA : A ≠ (phiR n).zero) : B = (phiR n).zero := by
  obtain ⟨T, G, hpG⟩ := ell_field n hn hl
  refine tp_ext LibInt.intR n _ _ (fun k hk => ?_)
  rw [show coeff LibInt.intR n (phiR n).zero k = 0 from coeff_build LibInt.intR n _ k hk]
  by_cases hb : coeff LibInt.intR n B k = 0
  · exact hb
  · refine absurd (tp_ext LibInt.intR n _ _ (fun i hi => ?_)) hA
    rw [show coeff LibInt.intR n (phiR n).zero i = 0 from coeff_build LibInt.intR n _ i hi]
    by_cases ha : coeff LibInt.intR n A i = 0
    · exact ha
    · exfalso
      have hl2 : 2 ≤ n + 2 := Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le n))
      let r := (coeff LibInt.intR n A i).natAbs + (coeff LibInt.intR n B k).natAbs
      have hr : r < (n + 2) ^ r := LibValOneMinus.nat_lt_pow (n + 2) hl2 r
      obtain ⟨i', j', hij, ⟨C, hC⟩, ⟨D, hD⟩⟩ := split_val n hn G hpG A B hAB ((n + 2) * r + (n + 2) * r)
      cases two_cases i' j' ((n + 2) * r) hij with
      | inl h1 =>
        obtain ⟨d, hd⟩ := Nat.le.dest h1
        rw [← hd] at hC
        exact ha (int_small _ _ (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hr) (coeff_dvd n hn hl r d A C hC i))
      | inr h2 =>
        obtain ⟨d, hd⟩ := Nat.le.dest h2
        rw [← hd] at hD
        exact hb (int_small _ _ (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hr) (coeff_dvd n hn hl r d B D hD k))

end LibPhiDomain

#print axioms LibPhiDomain.ell_field
#print axioms LibPhiDomain.pi_cancel
#print axioms LibPhiDomain.pi_pow_cancel
#print axioms LibPhiDomain.split_val
#print axioms LibPhiDomain.int_small
#print axioms LibPhiDomain.coeff_dvd
#print axioms LibPhiDomain.two_cases
#print axioms LibPhiDomain.phi_domain
