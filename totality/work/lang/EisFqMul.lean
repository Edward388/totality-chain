/-
  lang/EisFqMul — T49 (general ℓ): **the computed symbols add under products**, so Eisenstein's reciprocity at the
  primes of degree one above q (lang/EisFq) passes from primary primes of norm p to their products.
    rho_sum_mul   ρ(u)^(Σ s(Y Y')) = ρ(u)^(Σ s(Y) + Σ s(Y'))           (Y^ℓ = Y'^ℓ = 1)
    rho_sum_one   ρ(u)^(Σ s(1)) = 1
    prodY         Π of a list in K[C_ℓ]/(N)
    prodY_ell     Y_i^ℓ = 1 for all i ⇒ (Π Y_i)^ℓ = 1
    rho_sum_list  ρ(u)^(Σ s(Y_i)) = ρ(u)^(c_i) for all i ⇒ ρ(u)^(Σ s(Π Y_i)) = ρ(u)^(Σ c_i)
    phz_prodV     φ_u(Π α_i)^M = Π φ_u(α_i)^M
    eis_fq_mul    z^(Σ s(φ_u(α_i)^M)) = z^(c_i) for all i ⇒ z^(Σ s(φ_u(Π α_i)^M)) = z^(Σ c_i)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lang.EisFq
import lang.EisAlphaMul

namespace EisFqMul

open FTAChain ZMod YMChain FiniteRecChain DetChain Frobenius GroupRing GroupRingFrob

section Gen

variable {R : Type} (K : CRing R) (n : Nat) (g : Zp (n + 1)) (hg : pw (ring (n + 1)) g (n + 1) = (ring (n + 1)).one)
  {T : Type} (F : CRing T) (ρ : CycRing.C K (n + 1) → T)
  (hmul : ∀ x y, ρ ((CycRing.cyc K (n + 1)).mul x y) = F.mul (ρ x) (ρ y)) (hone : ρ (CycRing.cyc K (n + 1)).one = F.one)
  (hK : NoZD F) (h10 : F.one ≠ F.zero) (dec : DecidableEq T)
  (hpr : ∀ d, Dv d (n + 1 + 1) → d = 1 ∨ d = n + 1 + 1) (hu1 : ρ (CycUnit.u K (n + 1)) ≠ F.one)

include hg hmul hone hK h10 hpr hu1 in
/-- **ρ(u)^(Σ s(Y Y')) = ρ(u)^(Σ s(Y) + Σ s(Y'))**. -/
theorem rho_sum_mul (Y Y' : CycRing.C K (n + 1))
    (hY : pw (CycRing.cyc K (n + 1)) Y (n + 1 + 1) = (CycRing.cyc K (n + 1)).one)
    (hY' : pw (CycRing.cyc K (n + 1)) Y' (n + 1 + 1) = (CycRing.cyc K (n + 1)).one) :
    pw F (ρ (CycUnit.u K (n + 1))) (SymRho.sumN (EisRhoF.syF K n g F ρ dec ((CycRing.cyc K (n + 1)).mul Y Y')) (n + 1))
      = pw F (ρ (CycUnit.u K (n + 1)))
          (SymRho.sumN (EisRhoF.syF K n g F ρ dec Y) (n + 1) + SymRho.sumN (EisRhoF.syF K n g F ρ dec Y') (n + 1)) := by
  have hYY : pw (CycRing.cyc K (n + 1)) ((CycRing.cyc K (n + 1)).mul Y Y') (n + 1 + 1) = (CycRing.cyc K (n + 1)).one := by
    rw [Frobenius.pw_mul, hY, hY']
    exact (CycRing.cyc K (n + 1)).one_mul _
  rw [← EisRhoF.rho_G_field K n g hg F ρ hmul hone hK h10 dec hpr hu1 _ hYY, SymG.G_mul K n g hg, hmul,
    EisRhoF.rho_G_field K n g hg F ρ hmul hone hK h10 dec hpr hu1 _ hY,
    EisRhoF.rho_G_field K n g hg F ρ hmul hone hK h10 dec hpr hu1 _ hY']
  exact (SymG.pw_add F _ _ _).symm

include hg hmul hone hK h10 hpr hu1 in
/-- **ρ(u)^(Σ s(1)) = 1**. -/
theorem rho_sum_one :
    pw F (ρ (CycUnit.u K (n + 1))) (SymRho.sumN (EisRhoF.syF K n g F ρ dec (CycRing.cyc K (n + 1)).one) (n + 1)) = F.one := by
  rw [← EisRhoF.rho_G_field K n g hg F ρ hmul hone hK h10 dec hpr hu1 _ (TwoPower.pwone _ _)]
  have h := SymG.G_u K n g hg 0
  have h1 : SymG.G K n g (CycRing.cyc K (n + 1)).one = pw (CycRing.cyc K (n + 1)) (CycRing.cyc K (n + 1)).one (n + 1) := h
  rw [h1, TwoPower.pwone, hone]

/-- Π of a list in K[C_ℓ]/(N). -/
def prodY : List (CycRing.C K (n + 1)) → CycRing.C K (n + 1)
  | [] => (CycRing.cyc K (n + 1)).one
  | a :: as => (CycRing.cyc K (n + 1)).mul a (prodY as)

/-- **Y_i^ℓ = 1 for all i ⇒ (Π Y_i)^ℓ = 1**. -/
theorem prodY_ell {ι : Type} (f : ι → CycRing.C K (n + 1)) : ∀ xs : List ι,
    (∀ x, x ∈ xs → pw (CycRing.cyc K (n + 1)) (f x) (n + 1 + 1) = (CycRing.cyc K (n + 1)).one) →
    pw (CycRing.cyc K (n + 1)) (prodY K n (xs.map f)) (n + 1 + 1) = (CycRing.cyc K (n + 1)).one
  | [], _ => TwoPower.pwone _ _
  | a :: as, h => by
    show pw (CycRing.cyc K (n + 1)) ((CycRing.cyc K (n + 1)).mul (f a) (prodY K n (as.map f))) (n + 1 + 1) = _
    rw [Frobenius.pw_mul, h a (List.Mem.head as), prodY_ell f as (fun x hx => h x (List.Mem.tail a hx))]
    exact (CycRing.cyc K (n + 1)).one_mul _

include hg hmul hone hK h10 hpr hu1 in
/-- **ρ(u)^(Σ s(Y_i)) = ρ(u)^(c_i) for all i ⇒ ρ(u)^(Σ s(Π Y_i)) = ρ(u)^(Σ c_i)**. -/
theorem rho_sum_list {ι : Type} (f : ι → CycRing.C K (n + 1)) (c : ι → Nat) : ∀ xs : List ι,
    (∀ x, x ∈ xs → pw (CycRing.cyc K (n + 1)) (f x) (n + 1 + 1) = (CycRing.cyc K (n + 1)).one) →
    (∀ x, x ∈ xs → pw F (ρ (CycUnit.u K (n + 1))) (SymRho.sumN (EisRhoF.syF K n g F ρ dec (f x)) (n + 1))
      = pw F (ρ (CycUnit.u K (n + 1))) (c x)) →
    pw F (ρ (CycUnit.u K (n + 1))) (SymRho.sumN (EisRhoF.syF K n g F ρ dec (prodY K n (xs.map f))) (n + 1))
      = pw F (ρ (CycUnit.u K (n + 1))) ((xs.map c).foldr (· + ·) 0)
  | [], _, _ => rho_sum_one K n g hg F ρ hmul hone hK h10 dec hpr hu1
  | a :: as, h1, h2 => by
    show pw F _ (SymRho.sumN (EisRhoF.syF K n g F ρ dec ((CycRing.cyc K (n + 1)).mul (f a) (prodY K n (as.map f)))) (n + 1))
      = pw F _ (c a + (as.map c).foldr (· + ·) 0)
    rw [rho_sum_mul K n g hg F ρ hmul hone hK h10 dec hpr hu1 _ _ (h1 a (List.Mem.head as)) (prodY_ell K n f as (fun x hx => h1 x (List.Mem.tail a hx))),
      SymG.pw_add F, SymG.pw_add F, h2 a (List.Mem.head as),
      rho_sum_list f c as (fun x hx => h1 x (List.Mem.tail a hx)) (fun x hx => h2 x (List.Mem.tail a hx))]

/-- **φ_u(Π α_i)^M = Π φ_u(α_i)^M**. -/
theorem phz_prodV (M : Nat) : ∀ αs : List (V Int (n + 1 + 1)),
    pw (CycRing.cyc K (n + 1))
        (CycEis.phz (CycRing.cyc K (n + 1)) (n + 1) (CycUnit.u K (n + 1)) (EisAlphaMul.prodV n αs)) M
      = prodY K n (αs.map (fun a => pw (CycRing.cyc K (n + 1))
          (CycEis.phz (CycRing.cyc K (n + 1)) (n + 1) (CycUnit.u K (n + 1)) a) M))
  | [] => by
    show pw (CycRing.cyc K (n + 1))
        (CycEis.phz (CycRing.cyc K (n + 1)) (n + 1) (CycUnit.u K (n + 1)) (gring LibInt.intR (n + 1)).one) M
      = (CycRing.cyc K (n + 1)).one
    rw [CycEis.phz_one]
    exact TwoPower.pwone _ _
  | a :: as => by
    show pw (CycRing.cyc K (n + 1)) (CycEis.phz (CycRing.cyc K (n + 1)) (n + 1) (CycUnit.u K (n + 1))
        ((gring LibInt.intR (n + 1)).mul a (EisAlphaMul.prodV n as))) M
      = (CycRing.cyc K (n + 1)).mul _ (prodY K n (as.map _))
    rw [CycEis.phz_mul (CycRing.cyc K (n + 1)) (n + 1) _ (CycUnit.u_ell K (n + 1)), Frobenius.pw_mul, phz_prodV M as]

end Gen

/-- **Eisenstein's reciprocity at the primes of degree one above q, for products**: if each factor α_i satisfies
    z^(Σ s(φ_u(α_i)^M)) = z^(c_i) (lang/EisFq gives this with c_i = k_1(α_i)(ℓ−1) for primary primes of norm p),
    then z^(Σ s(φ_u(Π α_i)^M)) = z^(Σ c_i). -/
theorem eis_fq_mul (k' : Nat) (hq : ∀ d, Dv d (k' + 1 + 1) → d = 1 ∨ d = k' + 1 + 1) (ms : Nat)
    (hℓ : ∀ d, Dv d (ms + 1 + 1 + 1 + 1) → d = 1 ∨ d = ms + 1 + 1 + 1 + 1)
    (gl : Zp (ms + 1 + 1 + 1)) (hgl : OrdMul.Ord (ring (ms + 1 + 1 + 1)) gl (ms + 1 + 1 + 1))
    (z : Zp (k' + 1)) (hz : pw (ring (k' + 1)) z (ms + 1 + 1 + 1 + 1) = (ring (k' + 1)).one) (hz1 : z ≠ (ring (k' + 1)).one)
    (M : Nat) (c : V Int (ms + 1 + 1 + 1 + 1) → Nat) (αs : List (V Int (ms + 1 + 1 + 1 + 1)))
    (hY : ∀ a, a ∈ αs → pw (CycRing.cyc (ring (k' + 1)) (ms + 1 + 1 + 1))
        (pw (CycRing.cyc (ring (k' + 1)) (ms + 1 + 1 + 1))
          (CycEis.phz (CycRing.cyc (ring (k' + 1)) (ms + 1 + 1 + 1)) (ms + 1 + 1 + 1) (CycUnit.u (ring (k' + 1)) (ms + 1 + 1 + 1)) a) M)
        (ms + 1 + 1 + 1 + 1) = (CycRing.cyc (ring (k' + 1)) (ms + 1 + 1 + 1)).one)
    (hrec : ∀ a, a ∈ αs → pw (ring (k' + 1)) z
        (SymRho.sumN (EisRhoF.syF (ring (k' + 1)) (ms + 1 + 1) gl (ring (k' + 1)) (CycEvalK.evK (ring (k' + 1)) (ms + 1 + 1 + 1) z)
          (EisFq.decZ (k' + 1))
          (pw (CycRing.cyc (ring (k' + 1)) (ms + 1 + 1 + 1))
            (CycEis.phz (CycRing.cyc (ring (k' + 1)) (ms + 1 + 1 + 1)) (ms + 1 + 1 + 1) (CycUnit.u (ring (k' + 1)) (ms + 1 + 1 + 1)) a) M))
          (ms + 1 + 1 + 1))
        = pw (ring (k' + 1)) z (c a)) :
    pw (ring (k' + 1)) z
        (SymRho.sumN (EisRhoF.syF (ring (k' + 1)) (ms + 1 + 1) gl (ring (k' + 1)) (CycEvalK.evK (ring (k' + 1)) (ms + 1 + 1 + 1) z)
          (EisFq.decZ (k' + 1))
          (pw (CycRing.cyc (ring (k' + 1)) (ms + 1 + 1 + 1))
            (CycEis.phz (CycRing.cyc (ring (k' + 1)) (ms + 1 + 1 + 1)) (ms + 1 + 1 + 1) (CycUnit.u (ring (k' + 1)) (ms + 1 + 1 + 1))
              (EisAlphaMul.prodV (ms + 1 + 1) αs)) M))
          (ms + 1 + 1 + 1))
      = pw (ring (k' + 1)) z ((αs.map c).foldr (· + ·) 0) := by
  have hs := EisFq.gs_z k' hq (ms + 1 + 1 + 1) z hz hz1
  have hu := CycEvalK.evK_u (ring (k' + 1)) (ms + 1 + 1 + 1) z hz hs
  have hu1 : CycEvalK.evK (ring (k' + 1)) (ms + 1 + 1 + 1) z (CycUnit.u (ring (k' + 1)) (ms + 1 + 1 + 1)) ≠ (ring (k' + 1)).one := by
    rw [hu]
    exact hz1
  rw [phz_prodV (ring (k' + 1)) (ms + 1 + 1) M αs]
  have h := rho_sum_list (ring (k' + 1)) (ms + 1 + 1) gl hgl.1 (ring (k' + 1)) (CycEvalK.evK (ring (k' + 1)) (ms + 1 + 1 + 1) z)
    (CycEvalK.evK_mul (ring (k' + 1)) (ms + 1 + 1 + 1) z hz hs) (CycEvalK.evK_one (ring (k' + 1)) (ms + 1 + 1 + 1) z hz hs)
    (nozd k' hq) (EisFq.one_ne k') (EisFq.decZ (k' + 1)) hℓ hu1
    (fun a => pw (CycRing.cyc (ring (k' + 1)) (ms + 1 + 1 + 1))
      (CycEis.phz (CycRing.cyc (ring (k' + 1)) (ms + 1 + 1 + 1)) (ms + 1 + 1 + 1) (CycUnit.u (ring (k' + 1)) (ms + 1 + 1 + 1)) a) M)
    c αs hY (fun a ha => by rw [hu]; exact hrec a ha)
  rw [hu] at h
  exact h

end EisFqMul

#print axioms EisFqMul.rho_sum_mul
#print axioms EisFqMul.rho_sum_one
#print axioms EisFqMul.prodY_ell
#print axioms EisFqMul.rho_sum_list
#print axioms EisFqMul.phz_prodV
#print axioms EisFqMul.eis_fq_mul
