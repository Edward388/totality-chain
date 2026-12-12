/-
  lang/SymB1 — T49 (from A to α, step 6): **the global symbol of the Stickelberger product B**.
  E = R[C_ℓ]/(N), ℓ = n + 2 prime, g a generator of 𝔽_ℓ^×, G the operator of lang/SymG, Y = φ_u(α)^M with Y^ℓ = 1.
  For B = Π_q σ(d_q)(α)^(a_q) σ(−d_q)(α)^(b_q) (StickBB.ents, all d_q ≠ 0):
    G_one, G_pw          G(1) = 1, G(W^e) = G(W)^e
    G_tau_ne             d ≠ 0, W^ℓ = 1 ⇒ G(τ(d) W) = G(W)^(d^(ℓ−2))
    phz_gsig_tau         d ≠ 0 ⇒ φ_u(σ(d) v) = τ(d)(φ_u(v))
    ed_ne                d ≠ 0 ⇒ −d ≠ 0
    expo                 Σ_q (d_q^(ℓ−2)·a_q + (−d_q)^(ℓ−2)·b_q)
    G_B                  G(φ_u(B)^M) = G(Y)^(expo)
  Lean 4 core only, proofs by hand (lib_ring, lib_nat), no axioms.
-/
import lang.SymG
import lang.PhzPw
import lang.StickBB
import lang.CycGalEv
import lang.DLogF
import lang.NthEis
import lib.RingTac
import lib.Semi

namespace SymB1

open FTAChain ZMod YMChain FiniteRecChain DetChain Frobenius GroupRing GroupRingFrob

variable {R : Type} (K : CRing R) (n : Nat) (g : Zp (n + 1)) (hg : OrdMul.Ord (ring (n + 1)) g (n + 1))
  (hℓ : ∀ d, Dv d (n + 1 + 1) → d = 1 ∨ d = n + 1 + 1)

include hg in
theorem G_one : SymG.G K n g (CycRing.cyc K (n + 1)).one = (CycRing.cyc K (n + 1)).one := by
  have e : ∀ i, pw (CycRing.cyc K (n + 1)) (CycTau.tau K (n + 1) (SymG.dI n g i) (CycRing.cyc K (n + 1)).one) (SymG.dI n g i).val
      = (CycRing.cyc K (n + 1)).one := fun i => by
    rw [CycTau.tau_one K (n + 1) (SymG.cI n g i) (SymG.dI n g i) (SymG.cd_one n g hg.1 i)]
    exact SymG.one_pw _ _
  unfold SymG.G
  rw [SymG.prodL_ext _ _ _ e (n + 1), SymG.prodL_const]
  exact SymG.one_pw _ _

include hg in
theorem G_pw (W : CycRing.C K (n + 1)) : ∀ e, SymG.G K n g (pw (CycRing.cyc K (n + 1)) W e) = pw (CycRing.cyc K (n + 1)) (SymG.G K n g W) e
  | 0 => G_one K n g hg
  | e + 1 => by
    show SymG.G K n g ((CycRing.cyc K (n + 1)).mul (pw (CycRing.cyc K (n + 1)) W e) W)
      = (CycRing.cyc K (n + 1)).mul (pw (CycRing.cyc K (n + 1)) (SymG.G K n g W) e) (SymG.G K n g W)
    rw [SymG.G_mul K n g hg.1, G_pw W e]

include hg hℓ in
/-- **G(τ(d) W) = G(W)^(d^(ℓ−2))** for every d ≠ 0 (W^ℓ = 1). -/
theorem G_tau_ne (d : Zp (n + 1)) (hd : d ≠ (ring (n + 1)).zero) (W : CycRing.C K (n + 1))
    (hW : pw (CycRing.cyc K (n + 1)) W (n + 1 + 1) = (CycRing.cyc K (n + 1)).one) :
    SymG.G K n g (CycTau.tau K (n + 1) d W) = pw (CycRing.cyc K (n + 1)) (SymG.G K n g W) (pw (ring (n + 1)) d n).val := by
  obtain ⟨hs, _⟩ := DLogF.dlog_spec n hℓ g hg d hd
  have e : d = SymG.dI n g (DLogF.dlog n g d) := hs.symm
  rw [e]
  exact SymG.G_tau K n g hg.1 (DLogF.dlog n g d) W hW

include hℓ in
theorem inv_ne (d : Zp (n + 1)) (hd : d ≠ (ring (n + 1)).zero) :
    (ring (n + 1)).mul (pw (ring (n + 1)) d n) d = (ring (n + 1)).one :=
  NthEis.fermat_unit n hℓ d hd

include hℓ in
/-- **φ_u(σ(d) v) = τ(d)(φ_u(v))** for d ≠ 0. -/
theorem phz_gsig_tau (d : Zp (n + 1)) (hd : d ≠ (ring (n + 1)).zero) (v : V Int (n + 1 + 1)) :
    CycEis.phz (CycRing.cyc K (n + 1)) (n + 1) (CycUnit.u K (n + 1)) (CycGal.gsig LibInt.intR (n + 1) d v)
      = CycTau.tau K (n + 1) d (CycEis.phz (CycRing.cyc K (n + 1)) (n + 1) (CycUnit.u K (n + 1)) v) := by
  rw [CycGalEv.phz_gsig (CycRing.cyc K (n + 1)) (n + 1) _ (CycUnit.u_ell K (n + 1)) _ d (inv_ne n hℓ d hd) v,
    CycTau.tau_phz K (n + 1) _ d (inv_ne n hℓ d hd) v]

theorem ed_ne (d : Zp (n + 1)) (hd : d ≠ (ring (n + 1)).zero) :
    (ring (n + 1)).mul (StickBB.e (n + 1)) d ≠ (ring (n + 1)).zero := fun h => hd (by
  calc d = (ring (n + 1)).mul ((ring (n + 1)).mul (StickBB.e (n + 1)) (StickBB.e (n + 1))) d := by
        rw [StickBB.e_sq]; lib_ring
    _ = (ring (n + 1)).mul (StickBB.e (n + 1)) ((ring (n + 1)).mul (StickBB.e (n + 1)) d) := by lib_ring
    _ = (ring (n + 1)).mul (StickBB.e (n + 1)) (ring (n + 1)).zero := by rw [h]
    _ = (ring (n + 1)).zero := by lib_ring)

/-- the exponent Σ_q (d_q^(ℓ−2)·a_q + (−d_q)^(ℓ−2)·b_q). -/
def expo : List (Zp (n + 1) × Nat × Nat) → Nat
  | [] => 0
  | q :: qs => (pw (ring (n + 1)) q.1 n).val * q.2.1
      + (pw (ring (n + 1)) ((ring (n + 1)).mul (StickBB.e (n + 1)) q.1) n).val * q.2.2 + expo qs

def NZ : List (Zp (n + 1) × Nat × Nat) → Prop
  | [] => True
  | q :: qs => q.1 ≠ (ring (n + 1)).zero ∧ NZ qs

theorem pw_pw_comm {S : Type} (E : CRing S) (x : S) (a b : Nat) : pw E (pw E x a) b = pw E (pw E x b) a := by
  rw [TwoPower.pwpow, TwoPower.pwpow, show a * b = b * a by lib_nat]

include hg hℓ in
/-- **G(φ_u(B)^M) = G(Y)^(expo)**, Y = φ_u(α)^M, Y^ℓ = 1. -/
theorem G_evB (α : V Int (n + 1 + 1)) (M : Nat)
    (hY : pw (CycRing.cyc K (n + 1)) (pw (CycRing.cyc K (n + 1)) (CycEis.phz (CycRing.cyc K (n + 1)) (n + 1) (CycUnit.u K (n + 1)) α) M) (n + 1 + 1)
      = (CycRing.cyc K (n + 1)).one) :
    ∀ qs, NZ n qs →
    SymG.G K n g (pw (CycRing.cyc K (n + 1)) (PhzPw.evBp (CycRing.cyc K (n + 1)) (n + 1) (CycUnit.u K (n + 1)) (StickBB.ents (n + 1) α qs)) M)
      = pw (CycRing.cyc K (n + 1))
          (SymG.G K n g (pw (CycRing.cyc K (n + 1)) (CycEis.phz (CycRing.cyc K (n + 1)) (n + 1) (CycUnit.u K (n + 1)) α) M)) (expo n qs)
  | [], _ => by
    show SymG.G K n g (pw (CycRing.cyc K (n + 1)) (CycRing.cyc K (n + 1)).one M) = (CycRing.cyc K (n + 1)).one
    rw [SymG.one_pw]
    exact G_one K n g hg
  | q :: qs, ⟨hq, hqs⟩ => by
    have ih := G_evB α M hY qs hqs
    show SymG.G K n g (pw (CycRing.cyc K (n + 1)) ((CycRing.cyc K (n + 1)).mul ((CycRing.cyc K (n + 1)).mul
        (pw (CycRing.cyc K (n + 1)) (CycEis.phz (CycRing.cyc K (n + 1)) (n + 1) (CycUnit.u K (n + 1)) (CycGal.gsig LibInt.intR (n + 1) q.1 α)) q.2.1)
        (pw (CycRing.cyc K (n + 1)) (CycEis.phz (CycRing.cyc K (n + 1)) (n + 1) (CycUnit.u K (n + 1))
          (CycGal.gsig LibInt.intR (n + 1) ((ring (n + 1)).mul (StickBB.e (n + 1)) q.1) α)) q.2.2))
        (PhzPw.evBp (CycRing.cyc K (n + 1)) (n + 1) (CycUnit.u K (n + 1)) (StickBB.ents (n + 1) α qs))) M)
      = pw (CycRing.cyc K (n + 1)) _ ((pw (ring (n + 1)) q.1 n).val * q.2.1
          + (pw (ring (n + 1)) ((ring (n + 1)).mul (StickBB.e (n + 1)) q.1) n).val * q.2.2 + expo n qs)
    rw [phz_gsig_tau K n hℓ q.1 hq, phz_gsig_tau K n hℓ _ (ed_ne n q.1 hq)]
    rw [Frobenius.pw_mul, Frobenius.pw_mul, SymG.G_mul K n g hg.1, SymG.G_mul K n g hg.1, ih]
    rw [pw_pw_comm _ (CycTau.tau K (n + 1) q.1 _) q.2.1 M, pw_pw_comm _ (CycTau.tau K (n + 1) _ _) q.2.2 M]
    rw [← SymG.tau_pw K n _ q.1 (inv_ne n hℓ q.1 hq), ← SymG.tau_pw K n _ _ (inv_ne n hℓ _ (ed_ne n q.1 hq))]
    rw [G_pw K n g hg, G_pw K n g hg]
    rw [G_tau_ne K n g hg hℓ q.1 hq _ hY, G_tau_ne K n g hg hℓ _ (ed_ne n q.1 hq) _ hY]
    rw [TwoPower.pwpow, TwoPower.pwpow, ← SymG.pw_add, ← SymG.pw_add]

end SymB1

#print axioms SymB1.G_one
#print axioms SymB1.G_pw
#print axioms SymB1.G_tau_ne
#print axioms SymB1.inv_ne
#print axioms SymB1.phz_gsig_tau
#print axioms SymB1.ed_ne
#print axioms SymB1.pw_pw_comm
#print axioms SymB1.G_evB
