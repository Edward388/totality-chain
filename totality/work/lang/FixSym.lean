/-
  lang/FixSym — T49 (ℓ odd prime, symbols): **a Galois-fixed (up to a symbol-one factor) root of unity has global
  symbol 1**. E = R[C_ℓ]/(N), ℓ = n + 2 prime, g a generator of 𝔽_ℓ^×, G the operator of lang/SymG.
  If X^ℓ = 1 and X^c = X for some c ≢ 1 (mod ℓ), then X = 1 (c − 1 is invertible mod ℓ). With
  G(τ(d) Y) = G(Y)^(d^(ℓ−2)) (lang/SymB1.G_tau_ne): if τ(d) Y = Y·W, G(W) = 1 and d ≢ 1, then G(Y) = 1.
  For Y = φ_u(v)^M with φ_u(σ(d) v) = φ_u(v)·φ_u(w) and w real (lang/RealSym), the computed symbols of v add up to 0.
  This is the tool for primes of residue degree f > 1 (σ_p π = π·ε with ε a primary unit).
    pw_pw, fix_one, G_fix, G_fix_v, rho_fix
  Lean 4 core only, proofs by hand (lib_ring), no axioms.
-/
import lang.RealSym
import lib.RingTac
import lib.Semi

namespace FixSym

open FTAChain ZMod YMChain FiniteRecChain DetChain Frobenius GroupRing GroupRingFrob

theorem pw_pw {S : Type} (E : CRing S) (x : S) (a : Nat) : ∀ b, pw E (pw E x a) b = pw E x (a * b)
  | 0 => rfl
  | b + 1 => by
    show E.mul (pw E (pw E x a) b) (pw E x a) = pw E x (a * b + a)
    rw [pw_pw E x a b, SymG.pw_add E x (a * b) a]

/-- **X^ℓ = 1 and X^c = X with c ≠ 1 in 𝔽_ℓ ⇒ X = 1.** -/
theorem fix_one {S : Type} (E : CRing S) (n : Nat) (hℓ : ∀ d, Dv d (n + 1 + 1) → d = 1 ∨ d = n + 1 + 1)
    (X : S) (hX : pw E X (n + 1 + 1) = E.one) (c : Zp (n + 1)) (hc : c ≠ (ring (n + 1)).one)
    (hfix : pw E X c.val = X) : X = E.one := by
  have h1 : md (n + 1) 1 = 1 := md_small (n + 1) 1 (Nat.succ_lt_succ (Nat.zero_lt_succ n))
  generalize ha : (ring (n + 1)).add c ((ring (n + 1)).neg (ring (n + 1)).one) = a
  have hca : c = (ring (n + 1)).add a (ring (n + 1)).one := by
    rw [← ha]; lib_ring
  have ha0 : a ≠ (ring (n + 1)).zero := fun e => hc (by
    rw [hca, e]; lib_ring)
  have hcv : c.val = md (n + 1) (a.val + md (n + 1) 1) := congrArg Subtype.val hca
  rw [h1] at hcv
  have hAX : X = E.mul (pw E X a.val) X := calc
    X = pw E X c.val := hfix.symm
    _ = pw E X (md (n + 1) (a.val + 1)) := by rw [hcv]
    _ = pw E X (a.val + 1) := GEval.pw_md E (n + 1) X hX _
    _ = E.mul (pw E X a.val) X := rfl
  have hA : pw E X a.val = E.one := calc
    pw E X a.val = E.mul (pw E X a.val) (pw E X (n + 1 + 1)) := by rw [hX]; lib_ring
    _ = E.mul (E.mul (pw E X a.val) X) (pw E X (n + 1)) := by
      show _ = E.mul (E.mul (pw E X a.val) X) (pw E X (n + 1))
      rw [show pw E X (n + 1 + 1) = E.mul (pw E X (n + 1)) X from rfl]; lib_ring
    _ = E.mul X (pw E X (n + 1)) := by rw [← hAX]
    _ = E.one := by
      rw [show E.mul X (pw E X (n + 1)) = pw E X (n + 1 + 1) by
        show _ = E.mul (pw E X (n + 1)) X
        lib_ring, hX]
  have hab : (ring (n + 1)).mul a (pw (ring (n + 1)) a n) = (ring (n + 1)).one := by
    rw [show (ring (n + 1)).mul a (pw (ring (n + 1)) a n) = (ring (n + 1)).mul (pw (ring (n + 1)) a n) a by lib_ring]
    exact NthEis.fermat_unit n hℓ a ha0
  calc X = E.mul E.one X := by lib_ring
    _ = pw E X 1 := rfl
    _ = pw E X (md (n + 1) 1) := by rw [h1]
    _ = pw E X ((ring (n + 1)).one).val := rfl
    _ = pw E X ((ring (n + 1)).mul a (pw (ring (n + 1)) a n)).val := by rw [hab]
    _ = pw E X (md (n + 1) (a.val * (pw (ring (n + 1)) a n).val)) := rfl
    _ = pw E X (a.val * (pw (ring (n + 1)) a n).val) := GEval.pw_md E (n + 1) X hX _
    _ = pw E (pw E X a.val) (pw (ring (n + 1)) a n).val := (pw_pw E X _ _).symm
    _ = pw E E.one (pw (ring (n + 1)) a n).val := by rw [hA]
    _ = E.one := SymG.one_pw E _

variable {R : Type} (K : CRing R) (n : Nat) (g : Zp (n + 1)) (hg : OrdMul.Ord (ring (n + 1)) g (n + 1))
  (hℓ : ∀ d, Dv d (n + 1 + 1) → d = 1 ∨ d = n + 1 + 1)

include hg hℓ in
/-- **τ(d) Y = Y·W, G(W) = 1, d^(ℓ−2) ≠ 1 ⇒ G(Y) = 1.** -/
theorem G_fix (d : Zp (n + 1)) (hd : d ≠ (ring (n + 1)).zero) (hd1 : pw (ring (n + 1)) d n ≠ (ring (n + 1)).one)
    (Y W : CycRing.C K (n + 1))
    (hY : pw (CycRing.cyc K (n + 1)) Y (n + 1 + 1) = (CycRing.cyc K (n + 1)).one)
    (hGW : SymG.G K n g W = (CycRing.cyc K (n + 1)).one)
    (hτ : CycTau.tau K (n + 1) d Y = (CycRing.cyc K (n + 1)).mul Y W) :
    SymG.G K n g Y = (CycRing.cyc K (n + 1)).one := by
  have hX : pw (CycRing.cyc K (n + 1)) (SymG.G K n g Y) (n + 1 + 1) = (CycRing.cyc K (n + 1)).one := by
    rw [← SymB1.G_pw K n g hg Y (n + 1 + 1), hY]
    exact SymB1.G_one K n g hg
  have ht := SymB1.G_tau_ne K n g hg hℓ d hd Y hY
  rw [hτ, SymG.G_mul K n g hg.1, hGW] at ht
  refine fix_one (CycRing.cyc K (n + 1)) n hℓ _ hX _ hd1 ?_
  rw [← ht]
  lib_ring

include hg hℓ in
/-- **φ_u(σ(d) v) = φ_u(v)·φ_u(w), w real, d ≢ 1 ⇒ G(φ_u(v)^M) = 1.** -/
theorem G_fix_v (h : Nat) (hn : n = h + h + 1) (d : Zp (n + 1)) (hd : d ≠ (ring (n + 1)).zero)
    (hd1 : pw (ring (n + 1)) d n ≠ (ring (n + 1)).one) (v w : V Int (n + 1 + 1)) (M : Nat)
    (hY : pw (CycRing.cyc K (n + 1)) (pw (CycRing.cyc K (n + 1))
        (CycEis.phz (CycRing.cyc K (n + 1)) (n + 1) (CycUnit.u K (n + 1)) v) M) (n + 1 + 1) = (CycRing.cyc K (n + 1)).one)
    (hYw : pw (CycRing.cyc K (n + 1)) (pw (CycRing.cyc K (n + 1))
        (CycEis.phz (CycRing.cyc K (n + 1)) (n + 1) (CycUnit.u K (n + 1)) w) M) (n + 1 + 1) = (CycRing.cyc K (n + 1)).one)
    (hrew : CycEis.phz (CycRing.cyc K (n + 1)) (n + 1) (CycUnit.u K (n + 1)) (CycGal.gsig LibInt.intR (n + 1) (StickBB.e (n + 1)) w)
        = CycEis.phz (CycRing.cyc K (n + 1)) (n + 1) (CycUnit.u K (n + 1)) w)
    (hvw : CycEis.phz (CycRing.cyc K (n + 1)) (n + 1) (CycUnit.u K (n + 1)) (CycGal.gsig LibInt.intR (n + 1) d v)
        = (CycRing.cyc K (n + 1)).mul (CycEis.phz (CycRing.cyc K (n + 1)) (n + 1) (CycUnit.u K (n + 1)) v)
            (CycEis.phz (CycRing.cyc K (n + 1)) (n + 1) (CycUnit.u K (n + 1)) w)) :
    SymG.G K n g (pw (CycRing.cyc K (n + 1)) (CycEis.phz (CycRing.cyc K (n + 1)) (n + 1) (CycUnit.u K (n + 1)) v) M)
      = (CycRing.cyc K (n + 1)).one := by
  refine G_fix K n g hg hℓ d hd hd1 _ _ hY (RealSym.G_real_v K n g hg hℓ h hn w M hYw hrew) ?_
  rw [SymG.tau_pw K n (pw (ring (n + 1)) d n) d (SymB1.inv_ne n hℓ d hd),
    ← SymB1.phz_gsig_tau K n hℓ d hd v, hvw, Frobenius.pw_mul]

include hg hℓ in
/-- **The computed symbols of v add up to 0** when σ(d) v = v·w up to φ_u, w real, d ≢ 1. -/
theorem rho_fix (h : Nat) (hn : n = h + h + 1)
    {T : Type} (F : CRing T) (ρ : CycRing.C K (n + 1) → T)
    (hmul : ∀ x y, ρ ((CycRing.cyc K (n + 1)).mul x y) = F.mul (ρ x) (ρ y)) (hone : ρ (CycRing.cyc K (n + 1)).one = F.one)
    (hK : NoZD F) (h10 : F.one ≠ F.zero) (dec : DecidableEq T) (hu1 : ρ (CycUnit.u K (n + 1)) ≠ F.one)
    (d : Zp (n + 1)) (hd : d ≠ (ring (n + 1)).zero)
    (hd1 : pw (ring (n + 1)) d n ≠ (ring (n + 1)).one) (v w : V Int (n + 1 + 1)) (M : Nat)
    (hY : pw (CycRing.cyc K (n + 1)) (pw (CycRing.cyc K (n + 1))
        (CycEis.phz (CycRing.cyc K (n + 1)) (n + 1) (CycUnit.u K (n + 1)) v) M) (n + 1 + 1) = (CycRing.cyc K (n + 1)).one)
    (hYw : pw (CycRing.cyc K (n + 1)) (pw (CycRing.cyc K (n + 1))
        (CycEis.phz (CycRing.cyc K (n + 1)) (n + 1) (CycUnit.u K (n + 1)) w) M) (n + 1 + 1) = (CycRing.cyc K (n + 1)).one)
    (hrew : CycEis.phz (CycRing.cyc K (n + 1)) (n + 1) (CycUnit.u K (n + 1)) (CycGal.gsig LibInt.intR (n + 1) (StickBB.e (n + 1)) w)
        = CycEis.phz (CycRing.cyc K (n + 1)) (n + 1) (CycUnit.u K (n + 1)) w)
    (hvw : CycEis.phz (CycRing.cyc K (n + 1)) (n + 1) (CycUnit.u K (n + 1)) (CycGal.gsig LibInt.intR (n + 1) d v)
        = (CycRing.cyc K (n + 1)).mul (CycEis.phz (CycRing.cyc K (n + 1)) (n + 1) (CycUnit.u K (n + 1)) v)
            (CycEis.phz (CycRing.cyc K (n + 1)) (n + 1) (CycUnit.u K (n + 1)) w)) :
    pw F (ρ (CycUnit.u K (n + 1)))
        (SymRho.sumN (EisRhoF.syF K n g F ρ dec
          (pw (CycRing.cyc K (n + 1)) (CycEis.phz (CycRing.cyc K (n + 1)) (n + 1) (CycUnit.u K (n + 1)) v) M)) (n + 1))
      = F.one := by
  rw [← EisRhoF.rho_G_field K n g hg.1 F ρ hmul hone hK h10 dec hℓ hu1 _ hY,
    G_fix_v K n g hg hℓ h hn d hd hd1 v w M hY hYw hrew hvw, hone]

end FixSym

#print axioms FixSym.pw_pw
#print axioms FixSym.fix_one
#print axioms FixSym.G_fix
#print axioms FixSym.G_fix_v
#print axioms FixSym.rho_fix
