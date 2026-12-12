/-
  lang/PhiS — T43, cycle 476: toward p ≡ 1 (mod N) for every N without cyclotomic polynomials (R8, general modulus).

  Step L1 of the plan (LANGLANDS_LOG, cycle 475): for distinct primes q₁, q₂ with q₁ | y, the geometric sums
  gN(y, q₁) = 1 + y + … + y^(q₁−1) and gN(y, q₂) have no common prime factor.
    geo_one      geo(1, n) = n in any commutative ring
    pw_of_geo    geo(z, n) = 0 ⇒ z^n = 1
    gN_coprime   r ≥ 2 (no primality needed), r | gN(y, q₁), r | gN(y, q₂), q₁ ≠ q₂ primes, q₁ | y ⇒ False
                 (in 𝔽_r: z = y has z^q₁ = z^q₂ = 1, so its order is 1, z = 1, then geo(1, q₁) = q₁ = 0 forces r = q₁ | y, z = 0)
    phi2         L2: gN(y^q₂, q₁) = gN(y, q₁)·Φ and gN(y^q₁, q₂) = gN(y, q₂)·Φ for one Φ (TwoPrime.copr_div + gN_coprime)
  Lean 4 core only, proofs by hand (lib_ring, lib_nat), no axioms.
-/
import lang.TwoPrimeInf
import lang.Order

namespace PhiS

open FTAChain ZMod Cheb TwoPrime

theorem geo_one {R : Type} (K : DetChain.CRing R) : ∀ n, geo K K.one n = emb K n
  | 0 => rfl
  | n + 1 => by
    show K.add (geo K K.one n) (Frobenius.pw K K.one n) = K.add (emb K n) K.one
    rw [geo_one K n]
    have h1 : ∀ k, Frobenius.pw K K.one k = K.one := fun k => by
      induction k with
      | zero => rfl
      | succ k ih => show K.mul (Frobenius.pw K K.one k) K.one = K.one; rw [ih]; lib_ring
    rw [h1]

theorem pw_of_geo {R : Type} (K : DetChain.CRing R) (z : R) (n : Nat) (h : geo K z n = K.zero) :
    Frobenius.pw K z n = K.one := by
  have e := geo_shift K z n
  rw [h] at e
  calc Frobenius.pw K z n = K.add K.zero (Frobenius.pw K z n) := by lib_ring
    _ = K.add (K.mul z K.zero) K.one := e.symm
    _ = K.one := by lib_ring

theorem gN_coprime (j1 j2 l y : Nat) (hq1 : ∀ k, Dv k (j1 + 1 + 1) → k = 1 ∨ k = j1 + 1 + 1)
    (hq2 : ∀ k, Dv k (j2 + 1 + 1) → k = 1 ∨ k = j2 + 1 + 1) (hne : j1 ≠ j2)
    (hy : Dv (j1 + 1 + 1) y)
    (h1 : Dv (l + 1 + 1) (gN y (j1 + 1 + 1))) (h2 : Dv (l + 1 + 1) (gN y (j2 + 1 + 1))) : False := by
  have g1 := emb_dv (l + 1) _ h1
  have g2 := emb_dv (l + 1) _ h2
  rw [emb_gN] at g1 g2
  have p1 := pw_of_geo (ring (l + 1)) _ _ g1
  have p2 := pw_of_geo (ring (l + 1)) _ _ g2
  obtain ⟨d, hd, hmin⟩ := Order.ord_exists (ring (l + 1)) _ (j1 + 1) p1
  have d1 := Order.ord_dvd (ring (l + 1)) _ d hd hmin _ p1
  have d2 := Order.ord_dvd (ring (l + 1)) _ d hd hmin _ p2
  have hd0 : d = 0 := by
    rcases hq1 _ d1 with e | e
    · exact Nat.succ.inj e
    · rcases hq2 _ d2 with e' | e'
      · exact Nat.succ.inj e'
      · exact absurd (Nat.succ.inj (Nat.succ.inj (e.symm.trans e'))) hne
  rw [hd0] at hd
  have hz : emb (ring (l + 1)) y = (ring (l + 1)).one := by
    calc emb (ring (l + 1)) y = (ring (l + 1)).mul (ring (l + 1)).one (emb (ring (l + 1)) y) := by lib_ring
      _ = _ := hd
  rw [hz, geo_one] at g1
  have hlq := dv_of_emb (l + 1) _ g1
  rcases hq1 _ hlq with e | e
  · exact Nat.noConfusion (Nat.succ.inj e)
  · rw [← e] at hy
    have hz0 := emb_dv (l + 1) y hy
    rw [hz] at hz0
    apply dv_one_absurd l
    apply dv_of_emb (l + 1) 1
    show (ring (l + 1)).add (ring (l + 1)).zero (ring (l + 1)).one = _
    rw [hz0]; lib_ring

theorem gN_pos (w : Nat) (j : Nat) : 1 ≤ gN w (j + 1) := by
  rw [show j + 1 = 1 + j by lib_nat, gN_one]; exact Nat.le_add_right 1 _

/-- **L2**: for distinct primes q₁, q₂ with q₁ | y there is Φ with gN(y^q₂, q₁) = gN(y, q₁)·Φ and gN(y^q₁, q₂) = gN(y, q₂)·Φ
    (Φ = Φ_{q₁q₂}(y)). -/
theorem phi2 (j1 j2 y : Nat) (hq1 : ∀ k, Dv k (j1 + 1 + 1) → k = 1 ∨ k = j1 + 1 + 1)
    (hq2 : ∀ k, Dv k (j2 + 1 + 1) → k = 1 ∨ k = j2 + 1 + 1) (hne : j1 ≠ j2) (hy : Dv (j1 + 1 + 1) y) :
    ∃ F, gN (y ^ (j2 + 1 + 1)) (j1 + 1 + 1) = gN y (j1 + 1 + 1) * F ∧
      gN (y ^ (j1 + 1 + 1)) (j2 + 1 + 1) = gN y (j2 + 1 + 1) * F := by
  have hEq : gN y (j1 + 1 + 1) * gN (y ^ (j1 + 1 + 1)) (j2 + 1 + 1) = gN (y ^ (j2 + 1 + 1)) (j1 + 1 + 1) * gN y (j2 + 1 + 1) := by
    calc _ = gN y ((j1 + 1 + 1) * (j2 + 1 + 1)) := (gN_split y _ _).symm
      _ = gN y ((j2 + 1 + 1) * (j1 + 1 + 1)) := by rw [Nat.mul_comm (j1 + 1 + 1) (j2 + 1 + 1)]
      _ = gN y (j2 + 1 + 1) * gN (y ^ (j2 + 1 + 1)) (j1 + 1 + 1) := gN_split y _ _
      _ = _ := Nat.mul_comm _ _
  have hdv := copr_div (gN y (j2 + 1 + 1)) (gN (y ^ (j1 + 1 + 1)) (j2 + 1 + 1)) (gN y (j1 + 1 + 1)) (gN y (j1 + 1 + 1))
    (gN (y ^ (j2 + 1 + 1)) (j1 + 1 + 1)) (Nat.le_refl _) (gN_pos y (j1 + 1)) (gN_pos _ (j1 + 1))
    (fun l _ h1 h2 => gN_coprime j1 j2 l y hq1 hq2 hne hy h1 h2) hEq
  obtain ⟨F, hF⟩ := hdv
  refine ⟨F, hF.trans (Nat.mul_comm _ _), ?_⟩
  obtain ⟨D', hD'⟩ := le_dest2 1 (gN y (j1 + 1 + 1)) (gN_pos y (j1 + 1))
  apply mul_cancel D'
  calc (D' + 1) * gN (y ^ (j1 + 1 + 1)) (j2 + 1 + 1) = gN y (j1 + 1 + 1) * gN (y ^ (j1 + 1 + 1)) (j2 + 1 + 1) := by rw [← hD']
    _ = gN (y ^ (j2 + 1 + 1)) (j1 + 1 + 1) * gN y (j2 + 1 + 1) := hEq
    _ = F * gN y (j1 + 1 + 1) * gN y (j2 + 1 + 1) := by rw [hF]
    _ = _ := by rw [← hD']; generalize gN y (j2 + 1 + 1) = U; lib_nat

end PhiS

#print axioms PhiS.geo_one
#print axioms PhiS.pw_of_geo
#print axioms PhiS.gN_coprime
#print axioms PhiS.gN_pos
#print axioms PhiS.phi2
