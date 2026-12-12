/-
  lang/CycFrob — T49 (from A to α, step 3): **Frobenius on E = 𝔽_q[C_ℓ]/(N) is the Galois automorphism τ_q**:
    nsm_mul       n·a = a·(n·1) in 𝔽_ℓ
    gsig_sumK     σ_c(Σ v_i) = Σ σ_c(v_i)
    gsig_comp     σ(d) ∘ σ(d') = σ(d'·d)        (coefficient form, any coefficient ring)
    gsig_id       σ(1) = id
    frob_G        v^q = σ(d) v in 𝔽_q[C_ℓ]       (c·d = 1, c = q·1 in 𝔽_ℓ; Fermat x^q = x in 𝔽_q)
    frob_E        x^q = τ(d) x in E
    tau_comp, tau_id        τ(d) ∘ τ(d') = τ(d'·d), τ(1) = id
    frob_pow      x^(q^n) = τ(d^n) x
    frob_fix      q^f ≡ 1 (mod ℓ) ⇒ x^(q^f) = x for every x ∈ E
  Lean 4 core only, proofs by hand (lib_ring), no axioms.
-/
import lang.CycTau
import lib.RingTac
import lib.Semi

namespace CycFrob

open FTAChain ZMod YMChain FiniteRecChain DetChain Frobenius GroupRing GroupRingFrob

theorem nsm_mul (m : Nat) (a : Zp m) : ∀ n, nsm (ring m) n a = (ring m).mul a (nsm (ring m) n (ring m).one)
  | 0 => by show (ring m).zero = (ring m).mul a (ring m).zero; lib_ring
  | n + 1 => by
    show (ring m).add (nsm (ring m) n a) a = (ring m).mul a ((ring m).add (nsm (ring m) n (ring m).one) (ring m).one)
    rw [nsm_mul m a n]
    lib_ring

variable {R : Type} (K : CRing R) (m : Nat)

theorem gsig_sumK (d : Zp m) {A : Type} (f : A → V R (m + 1)) : ∀ l : List A,
    CycGal.gsig K m d (sumK (gring K m) f l) = sumK (gring K m) (fun a => CycGal.gsig K m d (f a)) l
  | [] => CycGal.gsig_zero K m d
  | a :: l => by
    show CycGal.gsig K m d (gadd K m (f a) (sumK (gring K m) f l))
      = gadd K m (CycGal.gsig K m d (f a)) (sumK (gring K m) (fun a => CycGal.gsig K m d (f a)) l)
    rw [CycGal.gsig_add, gsig_sumK d f l]

theorem gsig_comp (d d' : Zp m) (u : V R (m + 1)) :
    CycGal.gsig K m d (CycGal.gsig K m d' u) = CycGal.gsig K m ((ring m).mul d' d) u :=
  ext K m _ _ (fun b => by
    rw [CycGal.gt_gsig, CycGal.gt_gsig, CycGal.gt_gsig]
    rw [show (ring m).mul ((ring m).mul b d) d' = (ring m).mul b ((ring m).mul d' d) by lib_ring])

theorem gsig_id (u : V R (m + 1)) : CycGal.gsig K m (ring m).one u = u :=
  ext K m _ _ (fun b => by
    rw [CycGal.gt_gsig, show (ring m).mul b (ring m).one = b by lib_ring])

theorem tau_comp (d d' : Zp m) (x : CycRing.C K m) :
    CycTau.tau K m d (CycTau.tau K m d' x) = CycTau.tau K m ((ring m).mul d' d) x := by
  show CycTau.tau K m d (CycRing.qmap K m (CycGal.gsig K m d' x.val)) = _
  rw [CycTau.tau_qmap, gsig_comp]
  rfl

theorem tau_id (x : CycRing.C K m) : CycTau.tau K m (ring m).one x = x := by
  apply CycRing.cext
  show CycRing.red K m (CycGal.gsig K m (ring m).one x.val) = x.val
  rw [gsig_id]
  exact CycRing.red_fix K m _ x.property

/-- **Frobenius in 𝔽_q[C_ℓ]: v^q = σ(d) v** (c·d = 1, c = q·1). -/
theorem frob_G (k' : Nat) (hq : ∀ d, Dv d (k' + 1 + 1) → d = 1 ∨ d = k' + 1 + 1) (c d : Zp m)
    (hcd : (ring m).mul c d = (ring m).one) (hc : c = nsm (ring m) (k' + 1 + 1) (ring m).one)
    (v : V (Zp (k' + 1)) (m + 1)) :
    pw (gring (ring (k' + 1)) m) v (k' + 1 + 1) = CycGal.gsig (ring (k' + 1)) m d v := by
  have hv := decomp (ring (k' + 1)) m v
  have hL : pw (gring (ring (k' + 1)) m) v (k' + 1 + 1)
      = sumK (gring (ring (k' + 1)) m) (fun a => mono (ring (k' + 1)) m ((ring m).mul a c) (gt (ring (k' + 1)) m v a)) (L m) := by
    rw [hv]
    rw [frob_sum (ring (k' + 1)) m k' hq (ZMod.char_p (k' + 1))]
    rw [← hv]
    exact sumK_ext (gring (ring (k' + 1)) m) _ _ (fun a => by
      rw [mono_pow, ZMod.fermat k' hq, nsm_mul m a (k' + 1 + 1), ← hc]) (L m)
  have hR : CycGal.gsig (ring (k' + 1)) m d v
      = sumK (gring (ring (k' + 1)) m) (fun a => mono (ring (k' + 1)) m ((ring m).mul a c) (gt (ring (k' + 1)) m v a)) (L m) := by
    rw [hv, gsig_sumK]
    rw [← hv]
    exact sumK_ext (gring (ring (k' + 1)) m) _ _ (fun a => CycGal.gsig_mono (ring (k' + 1)) m c d hcd a _) (L m)
  rw [hL, hR]

/-- **Frobenius in E: x^q = τ(d) x**. -/
theorem frob_E (k' : Nat) (hq : ∀ d, Dv d (k' + 1 + 1) → d = 1 ∨ d = k' + 1 + 1) (c d : Zp m)
    (hcd : (ring m).mul c d = (ring m).one) (hc : c = nsm (ring m) (k' + 1 + 1) (ring m).one)
    (x : CycRing.C (ring (k' + 1)) m) :
    pw (CycRing.cyc (ring (k' + 1)) m) x (k' + 1 + 1) = CycTau.tau (ring (k' + 1)) m d x := by
  have hx : x = CycRing.qmap (ring (k' + 1)) m x.val :=
    CycRing.cext _ m _ _ (CycRing.red_fix (ring (k' + 1)) m _ x.property).symm
  rw [hx, CycUnit.qmap_pw, frob_G m k' hq c d hcd hc, CycTau.tau_qmap]

/-- **x^(q^n) = τ(d^n) x**. -/
theorem frob_pow (k' : Nat) (hq : ∀ d, Dv d (k' + 1 + 1) → d = 1 ∨ d = k' + 1 + 1) (c d : Zp m)
    (hcd : (ring m).mul c d = (ring m).one) (hc : c = nsm (ring m) (k' + 1 + 1) (ring m).one)
    (x : CycRing.C (ring (k' + 1)) m) : ∀ n,
    pw (CycRing.cyc (ring (k' + 1)) m) x ((k' + 1 + 1) ^ n) = CycTau.tau (ring (k' + 1)) m (pw (ring m) d n) x
  | 0 => by
    show pw (CycRing.cyc (ring (k' + 1)) m) x 1 = CycTau.tau (ring (k' + 1)) m (ring m).one x
    rw [tau_id]
    show (CycRing.cyc (ring (k' + 1)) m).mul (CycRing.cyc (ring (k' + 1)) m).one x = x
    exact (CycRing.cyc (ring (k' + 1)) m).one_mul x
  | n + 1 => by
    show pw (CycRing.cyc (ring (k' + 1)) m) x ((k' + 1 + 1) ^ n * (k' + 1 + 1))
      = CycTau.tau (ring (k' + 1)) m ((ring m).mul (pw (ring m) d n) d) x
    rw [← TwoPower.pwpow, frob_pow k' hq c d hcd hc x n, frob_E m k' hq c d hcd hc, tau_comp]

theorem one_pw {S : Type} (E : CRing S) : ∀ t, pw E E.one t = E.one
  | 0 => rfl
  | t + 1 => by
    show E.mul (pw E E.one t) E.one = E.one
    rw [one_pw E t]
    lib_ring

/-- **x^(q^f) = x** when q^f ≡ 1 (mod ℓ). -/
theorem frob_fix (k' : Nat) (hq : ∀ d, Dv d (k' + 1 + 1) → d = 1 ∨ d = k' + 1 + 1) (c d : Zp m)
    (hcd : (ring m).mul c d = (ring m).one) (hc : c = nsm (ring m) (k' + 1 + 1) (ring m).one) (f : Nat)
    (hf : pw (ring m) c f = (ring m).one) (x : CycRing.C (ring (k' + 1)) m) :
    pw (CycRing.cyc (ring (k' + 1)) m) x ((k' + 1 + 1) ^ f) = x := by
  have hdf : pw (ring m) d f = (ring m).one := by
    calc pw (ring m) d f = (ring m).mul (pw (ring m) c f) (pw (ring m) d f) := by rw [hf]; lib_ring
      _ = pw (ring m) ((ring m).mul c d) f := (Frobenius.pw_mul (ring m) c d f).symm
      _ = (ring m).one := by rw [hcd]; exact one_pw (ring m) f
  rw [frob_pow m k' hq c d hcd hc x f, hdf, tau_id]

end CycFrob

#print axioms CycFrob.nsm_mul
#print axioms CycFrob.gsig_sumK
#print axioms CycFrob.gsig_comp
#print axioms CycFrob.gsig_id
#print axioms CycFrob.tau_comp
#print axioms CycFrob.tau_id
#print axioms CycFrob.frob_G
#print axioms CycFrob.frob_E
#print axioms CycFrob.frob_pow
#print axioms CycFrob.one_pw
#print axioms CycFrob.frob_fix
