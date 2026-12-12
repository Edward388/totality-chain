/-
  lang/SymRho — T49 (general ℓ): **the global symbol read in a residue field**. For any ring map ρ : E → F
  (E = R[C_ℓ]/(N); for F the residue field of a prime 𝔮 above q, ρ∘τ(g^i) runs over the conjugate primes),
  if the symbol of Y at ρ∘τ(g^i) is s_i, i.e. ρ(τ(g^i) Y) = ρ(τ(g^i) u)^(s_i), then
    ρ(G(Y)) = ρ(u)^(Σ_(i<ℓ−1) s_i):
  G multiplies the symbols at all the conjugate primes with equal weight.
    hom_prodL     f(Π F(i)) = Π f(F(i))
    sumN, prodL_pw_sum    Π_i x^(s_i) = x^(Σ s_i)
    rho_tau_u     ρ(τ(d) u)^(s·d) = ρ(u)^s        (c·d = 1, ρ(u)^ℓ = 1)
    rho_G         ρ(G(Y)) = ρ(u)^(Σ_i s_i)
  Lean 4 core only, proofs by hand (lib_ring, lib_nat), no axioms.
-/
import lang.SymG
import lib.RingTac
import lib.Semi

namespace SymRho

open FTAChain ZMod YMChain FiniteRecChain DetChain Frobenius GroupRing GroupRingFrob

section Hom

variable {S T : Type} (E : CRing S) (F : CRing T) (f : S → T)
  (hmul : ∀ x y, f (E.mul x y) = F.mul (f x) (f y)) (hone : f E.one = F.one)

include hmul hone in
theorem hom_prodL (H : Nat → S) : ∀ n, f (SymG.prodL E H n) = SymG.prodL F (fun i => f (H i)) n
  | 0 => hone
  | n + 1 => by
    show f (E.mul (SymG.prodL E H n) (H n)) = F.mul (SymG.prodL F (fun i => f (H i)) n) (f (H n))
    rw [hmul, hom_prodL H n]

end Hom

/-- Σ_(i<n) s(i). -/
def sumN (s : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sumN s n + s n

theorem prodL_pw_sum {T : Type} (F : CRing T) (x : T) (s : Nat → Nat) :
    ∀ n, SymG.prodL F (fun i => pw F x (s i)) n = pw F x (sumN s n)
  | 0 => rfl
  | n + 1 => by
    show F.mul (SymG.prodL F (fun i => pw F x (s i)) n) (pw F x (s n)) = pw F x (sumN s n + s n)
    rw [prodL_pw_sum F x s n, SymG.pw_add]

variable {R : Type} (K : CRing R) (n : Nat) (g : Zp (n + 1)) (hg : pw (ring (n + 1)) g (n + 1) = (ring (n + 1)).one)
  {T : Type} (F : CRing T) (ρ : CycRing.C K (n + 1) → T)
  (hmul : ∀ x y, ρ ((CycRing.cyc K (n + 1)).mul x y) = F.mul (ρ x) (ρ y)) (hone : ρ (CycRing.cyc K (n + 1)).one = F.one)

include hmul hone in
/-- **ρ(τ(d) u)^(s·d) = ρ(u)^s** for c·d = 1 in 𝔽_ℓ. -/
theorem rho_tau_u (c d : Zp (n + 1)) (hcd : (ring (n + 1)).mul c d = (ring (n + 1)).one) (s : Nat) :
    pw F (pw F (ρ (CycTau.tau K (n + 1) d (CycUnit.u K (n + 1)))) s) d.val = pw F (ρ (CycUnit.u K (n + 1))) s := by
  rw [CycTau.tau_u K (n + 1) c d hcd, CycTau.hom_pw (CycRing.cyc K (n + 1)) F ρ hmul hone]
  rw [SymG.pw3]
  have hu : pw F (ρ (CycUnit.u K (n + 1))) (n + 1 + 1) = F.one := by
    rw [← CycTau.hom_pw (CycRing.cyc K (n + 1)) F ρ hmul hone, CycUnit.u_ell K (n + 1)]
    exact hone
  rw [← GEval.pw_md F (n + 1) _ hu (c.val * d.val)]
  have e1 : md (n + 1) (c.val * d.val) = 1 :=
    (congrArg Subtype.val hcd).trans (md_small (n + 1) 1 (Nat.succ_lt_succ (Nat.zero_lt_succ n)))
  rw [e1]
  show pw F (F.mul F.one (ρ (CycUnit.u K (n + 1)))) s = _
  rw [F.one_mul]

include hg hmul hone in
/-- **ρ(G(Y)) = ρ(u)^(Σ_i s_i)** when the symbol of Y at ρ∘τ(g^i) is s_i. -/
theorem rho_G (Y : CycRing.C K (n + 1)) (s : Nat → Nat)
    (hs : ∀ i, ρ (CycTau.tau K (n + 1) (SymG.dI n g i) Y)
      = pw F (ρ (CycTau.tau K (n + 1) (SymG.dI n g i) (CycUnit.u K (n + 1)))) (s i)) :
    ρ (SymG.G K n g Y) = pw F (ρ (CycUnit.u K (n + 1))) (sumN s (n + 1)) := by
  unfold SymG.G
  rw [hom_prodL (CycRing.cyc K (n + 1)) F ρ hmul hone, ← prodL_pw_sum]
  exact SymG.prodL_ext F _ _ (fun i => by
    show ρ (pw (CycRing.cyc K (n + 1)) (CycTau.tau K (n + 1) (SymG.dI n g i) Y) (SymG.dI n g i).val) = _
    rw [CycTau.hom_pw (CycRing.cyc K (n + 1)) F ρ hmul hone, hs i]
    exact rho_tau_u K n F ρ hmul hone (SymG.cI n g i) (SymG.dI n g i) (SymG.cd_one n g hg i) (s i)) _

end SymRho

#print axioms SymRho.hom_prodL
#print axioms SymRho.prodL_pw_sum
#print axioms SymRho.rho_tau_u
#print axioms SymRho.rho_G
