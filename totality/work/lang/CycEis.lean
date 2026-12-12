/-
  lang/CycEis — T49 (general odd ℓ = k + 2): **Eisenstein's relation for the primary element A ∈ ℤ[C_ℓ]**.
  E any ring of characteristic q, u ∈ E with u^ℓ = 1 and Σ_(i<ℓ) (u^c)^i = 0 for 1 ≤ c ≤ ℓ − 1 (u a primitive ℓ-th
  root of unity in a field). With ψ_u = u^dlog (CycChar), φ_u : ℤ[C_ℓ] → E, v ↦ Σ_a v(a) u^a, and χ, A as in CycPrim:
    psi_pw       ψ(x^n) = ψ(x)^n
    psi_ell      ψ(x)^ℓ = 1 (x ≠ 0)
    psi_inv      ψ(x)^(ℓ−1) = ψ(x^(p−2))           (p − 1 = ℓ(t + 1))
    psi_fix      ψ(x)^(ℓM+1) = ψ(x)
    phz_add, phz_mul, phz_zero, phz_one, phz_delta, phz_chi    φ_u is a ring map and φ_u∘χ = ψ_u
    cyc_eis      ψ_u(q^(−e)) = φ_u(A)^M  when q^e = ℓM + 1, (q − 1) | M, p ≢ 0 (mod q)
    gs_mul, gs_zero, cyc_eis_field   Σ_(i<ℓ) w^i = 0 for w ≠ 1, w^ℓ = 1 without zero divisors; u primitive suffices
  Together with CycPrim (A·p ≡ −1 modulo (ℓ, (σ − 1)²)) this is Eisenstein's relation χ_p(q)^(−e) ≡ A^((q^e−1)/ℓ) (mod q)
  for one primary element A of ℤ[C_ℓ], every odd ℓ.
  Lean 4 core only, proofs by hand (lib_ring), no axioms.
-/
import lang.CycChar
import lang.CycPrim

namespace CycEis

open FTAChain ZMod YMChain FiniteRecChain DetChain Frobenius GroupRing GroupRingFrob GEval CharSumGen
open FiniteRecChain (ite_pos' ite_neg')
open LibRing (castZ castN)

variable {S : Type} (E : CRing S) (j : Nat) (g : Zp (j + 1 + 1))

theorem psi_pw (hpr : ∀ d, Dv d (j + 1 + 1 + 1) → d = 1 ∨ d = j + 1 + 1 + 1) (hg : OrdMul.Ord (ring (j + 1 + 1)) g (j + 1 + 1))
    (w : S) (hw : pw E w (j + 1 + 1) = E.one) (x : Zp (j + 1 + 1)) :
    ∀ n, CycChar.psi (j + 1) g E w (pw (ring (j + 1 + 1)) x n) = pw E (CycChar.psi (j + 1) g E w x) n
  | 0 => CycChar.psi_one (j + 1) g E hpr hg w
  | n + 1 => by
    show CycChar.psi (j + 1) g E w ((ring (j + 1 + 1)).mul (pw (ring (j + 1 + 1)) x n) x) =
      E.mul (pw E (CycChar.psi (j + 1) g E w x) n) (CycChar.psi (j + 1) g E w x)
    rw [CycChar.psi_mul (j + 1) g E hpr hg w hw, psi_pw hpr hg w hw x n]

theorem psi_ell (k : Nat) (u : S) (hu : pw E u (k + 2) = E.one) (x : Zp (j + 1 + 1)) (hx : x ≠ (ring (j + 1 + 1)).zero) :
    pw E (CycChar.psi (j + 1) g E u x) (k + 2) = E.one := by
  unfold CycChar.psi
  rw [ite_neg' _ _ hx, StickHom.pw_swap E u (DLogF.dlog (j + 1) g x) (k + 2), hu]
  exact NthEis.pw_one E _

theorem pw_ell_mul (a : S) (k t : Nat) (h : pw E a (k + 2) = E.one) (r : Nat) : pw E a ((k + 2) * t + r) = pw E a r := by
  rw [HasseCM.pw_add', ← TwoPower.pwpow, h, NthEis.pw_one E t]
  lib_ring

/-- **ψ(x)^(ℓ−1) = ψ(x^(p−2))** = ψ(ι x), p − 1 = ℓ(t + 1). -/
theorem psi_inv (hpr : ∀ d, Dv d (j + 1 + 1 + 1) → d = 1 ∨ d = j + 1 + 1 + 1) (hg : OrdMul.Ord (ring (j + 1 + 1)) g (j + 1 + 1))
    (k t : Nat) (hN : j + 1 + 1 = (k + 2) * (t + 1)) (u : S) (hu : pw E u (k + 2) = E.one) (x : Zp (j + 1 + 1)) :
    pw E (CycChar.psi (j + 1) g E u x) (k + 1) = CycChar.psi (j + 1) g E u (iv j x) := by
  have hw : pw E u (j + 1 + 1) = E.one := by rw [hN, ← TwoPower.pwpow, hu]; exact NthEis.pw_one E _
  have hj : j + 1 = (k + 2) * t + (k + 1) := Nat.succ.inj hN
  show _ = CycChar.psi (j + 1) g E u (pw (ring (j + 1 + 1)) x (j + 1))
  rw [psi_pw E j g hpr hg u hw x (j + 1), show pw E (CycChar.psi (j + 1) g E u x) (j + 1) =
    pw E (CycChar.psi (j + 1) g E u x) ((k + 2) * t + (k + 1)) from congrArg (pw E (CycChar.psi (j + 1) g E u x)) hj]
  by_cases hx : x = (ring (j + 1 + 1)).zero
  · rw [hx, CycChar.psi_zero, GroupRingFrob.pw_zero_succ' E k, HasseCM.pw_add', GroupRingFrob.pw_zero_succ' E k]
    lib_ring
  · exact (pw_ell_mul E _ k t (psi_ell E j g k u hu x hx) (k + 1)).symm

/-- **ψ(x)^(ℓM+1) = ψ(x)**. -/
theorem psi_fix (k : Nat) (u : S) (hu : pw E u (k + 2) = E.one) (M : Nat) (x : Zp (j + 1 + 1)) :
    pw E (CycChar.psi (j + 1) g E u x) ((k + 2) * M + 1) = CycChar.psi (j + 1) g E u x := by
  by_cases hx : x = (ring (j + 1 + 1)).zero
  · rw [hx, CycChar.psi_zero]
    exact GroupRingFrob.pw_zero_succ' E _
  · rw [pw_ell_mul E _ k M (psi_ell E j g k u hu x hx) 1]
    show E.mul E.one _ = _
    lib_ring

/-! ## evaluation ℤ[C_ℓ] → E at u -/

/-- φ_u(v) = Σ_a v(a) u^a. -/
def phz (n : Nat) (z : S) (v : V Int (n + 1)) : S := gev E n z (gmap LibInt.intR n (castZ E) v)

theorem phz_add (n : Nat) (z : S) (v w : V Int (n + 1)) :
    phz E n z ((gring LibInt.intR n).add v w) = E.add (phz E n z v) (phz E n z w) := by
  show gev E n z (gmap LibInt.intR n (castZ E) (gadd LibInt.intR n v w)) = _
  rw [gmap_add LibInt.intR n E (castZ E) (fun a b => IntCast.castZ_add E a b), gev_add]
  rfl

theorem phz_mul (n : Nat) (z : S) (hz : pw E z (n + 1) = E.one) (v w : V Int (n + 1)) :
    phz E n z ((gring LibInt.intR n).mul v w) = E.mul (phz E n z v) (phz E n z w) := by
  show gev E n z (gmap LibInt.intR n (castZ E) (gmul LibInt.intR n v w)) = _
  rw [gmap_mul LibInt.intR n E (castZ E) (fun a b => IntCast.castZ_add E a b) (fun a b => HasseDavenport.castZ_mul E a b) rfl,
    gev_mul E n z hz]
  rfl

theorem phz_zero (n : Nat) (z : S) : phz E n z (gring LibInt.intR n).zero = E.zero := by
  have h := phz_add E n z (gring LibInt.intR n).zero (gring LibInt.intR n).zero
  rw [(gring LibInt.intR n).zero_add] at h
  calc phz E n z (gring LibInt.intR n).zero
      = E.add (E.add (phz E n z (gring LibInt.intR n).zero) (phz E n z (gring LibInt.intR n).zero))
          (E.neg (phz E n z (gring LibInt.intR n).zero)) := by lib_ring
    _ = E.add (phz E n z (gring LibInt.intR n).zero) (E.neg (phz E n z (gring LibInt.intR n).zero)) := by rw [← h]
    _ = E.zero := by lib_ring

theorem phz_delta (n : Nat) (z : S) (v : V Int (n + 1)) (a : Zp n) (hv : ∀ b, castZ E (gt LibInt.intR n v b) = delta E b a) :
    phz E n z v = pw E z a.val := by
  show sumK E (fun b => E.mul (gt E n (gmap LibInt.intR n (castZ E) v) b) (pw E z b.val)) (L n) = _
  rw [sumK_ext E _ (fun b => E.mul (delta E b a) (pw E z b.val)) (fun b => by
    unfold gmap; rw [gt_tb, hv]) (L n)]
  exact pick E _ (CMInert.complete_allZ n E) (fun b => pw E z b.val) a

theorem phz_one (n : Nat) (z : S) : phz E n z (gring LibInt.intR n).one = E.one := by
  rw [phz_delta E n z _ (ring n).zero (fun b => by
    show castZ E (gt LibInt.intR n (tb n (fun x => delta LibInt.intR x (ring n).zero)) b) = _
    rw [gt_tb, CycPrim.cast_delta])]
  rfl

theorem phz_chi (_hpr : ∀ d, Dv d (j + 1 + 1 + 1) → d = 1 ∨ d = j + 1 + 1 + 1) (_hg : OrdMul.Ord (ring (j + 1 + 1)) g (j + 1 + 1))
    (n : Nat) (z : S) (hz : pw E z (n + 1) = E.one) (x : Zp (j + 1 + 1)) :
    phz E n z (CycPrim.chi n j g x) = CycChar.psi (j + 1) g E z x := by
  unfold CycPrim.chi CycChar.psi
  by_cases hx : x = (ring (j + 1 + 1)).zero
  · rw [ite_pos' _ _ hx, ite_pos' _ _ hx]
    exact phz_zero E n z
  · rw [ite_neg' _ _ hx, ite_neg' _ _ hx,
      phz_delta E n z _ (mk n (DLogF.dlog (j + 1) g x)) (fun b => by
        rw [gt_mono]
        show castZ E (Int.mul 1 (delta LibInt.intR b (mk n (DLogF.dlog (j + 1) g x)))) = _
        rw [show Int.mul 1 (delta LibInt.intR b (mk n (DLogF.dlog (j + 1) g x))) = 1 * delta LibInt.intR b (mk n (DLogF.dlog (j + 1) g x)) from rfl,
          HasseDavenport.castZ_mul, CycPrim.cast_delta]
        show E.mul (E.add E.one E.zero) (delta E b (mk n (DLogF.dlog (j + 1) g x))) = _
        lib_ring)]
    exact pw_md E n _ hz _

/-- **Eisenstein's relation for A ∈ ℤ[C_ℓ]**, ℓ = k + 2: ψ_u(q^(−e)) = φ_u(A)^M. -/
theorem cyc_eis (hpr : ∀ d, Dv d (j + 1 + 1 + 1) → d = 1 ∨ d = j + 1 + 1 + 1) (hg : OrdMul.Ord (ring (j + 1 + 1)) g (j + 1 + 1))
    (k t : Nat) (hN : j + 1 + 1 = (k + 2) * (t + 1)) (u : S) (hu : pw E u (k + 2) = E.one)
    (hsum : ∀ c, c < k + 1 → CycChar.gs E (pw E u (c + 1)) (k + 2) = E.zero)
    (k' : Nat) (hq : ∀ d, Dv d (k' + 1 + 1) → d = 1 ∨ d = k' + 1 + 1) (hE : nsm E (k' + 1 + 1) E.one = E.zero) (e : Nat)
    (hQ : nsm (ring (j + 1 + 1)) ((k' + 1 + 1) ^ e) (ring (j + 1 + 1)).one ≠ (ring (j + 1 + 1)).zero)
    (M : Nat) (hqn : (k' + 1 + 1) ^ e = (k + 2) * M + 1)
    (ι : Zp (k' + 1) → S) (hιa : ∀ a b, ι ((ring (k' + 1)).add a b) = E.add (ι a) (ι b))
    (hιm : ∀ a b, ι ((ring (k' + 1)).mul a b) = E.mul (ι a) (ι b)) (hι1 : ι (ring (k' + 1)).one = E.one)
    (hι0 : ι (ring (k' + 1)).zero = E.zero)
    (hp : nsm (ring (k' + 1)) (j + 1 + 1 + 1) (ring (k' + 1)).one ≠ (ring (k' + 1)).zero) (s : Nat) (hs : M = (k' + 1) * s) :
    CycChar.psi (j + 1) g E u (pw (ring (j + 1 + 1)) (nsm (ring (j + 1 + 1)) ((k' + 1 + 1) ^ e) (ring (j + 1 + 1)).one) (j + 1)) =
      pw E (phz E (k + 1) u (EisBridge.AA (gring LibInt.intR (k + 1)) j (CycPrim.chi (k + 1) j g) k)) M := by
  have hw : pw E u (j + 1 + 1) = E.one := by rw [hN, ← TwoPower.pwpow, hu]; exact NthEis.pw_one E _
  have hpsum : ∀ c, c < k + 1 → sumK E (CycChar.psi (j + 1) g E (pw E u (c + 1))) (LL j) = E.zero := fun c hc =>
    CycChar.sum_psi (j + 1) g E hpr hg _ (k + 2) (t + 1) hN (hsum c hc)
  exact EisBridge.a_eis (gring LibInt.intR (k + 1)) E (phz E (k + 1) u) (phz_add E (k + 1) u) (phz_zero E (k + 1) u)
    (phz_mul E (k + 1) u hu) (phz_one E (k + 1) u) j hpr (CycPrim.chi (k + 1) j g) (CycChar.psi (j + 1) g E u)
    (phz_chi E j g hpr hg (k + 1) u hu)
    (CycChar.psi_mul (j + 1) g E hpr hg u hw) (CycChar.psi_one (j + 1) g E hpr hg u) (CycChar.psi_zero (j + 1) g E u)
    (by
      have h0 := hpsum 0 (Nat.zero_lt_succ k)
      rw [show pw E u (0 + 1) = u by show E.mul E.one u = u; lib_ring] at h0
      exact h0)
    k
    (fun i hi => (sumK_ext E _ _ (fun a => CycChar.psi_pow (j + 1) g E u a (i + 1)) (LL j)).trans
      (hpsum (i + 1) (Nat.succ_lt_succ hi)))
    (psi_inv E j g hpr hg k t hN u hu)
    k' hq hE e (fun a => by rw [hqn]; exact psi_fix E j g k u hu M a) hQ M hqn ι hιa hιm hι1 hι0 hp s hs

/-! ## the geometric sums in a ring without zero divisors -/

theorem gs_mul (w : S) : ∀ n, E.mul (E.add w (E.neg E.one)) (CycChar.gs E w n) = E.add (pw E w n) (E.neg E.one)
  | 0 => by show E.mul (E.add w (E.neg E.one)) E.zero = E.add E.one (E.neg E.one); lib_ring
  | n + 1 => by
    show E.mul (E.add w (E.neg E.one)) (E.add (pw E w n) (CycChar.gs E w n)) = E.add (E.mul (pw E w n) w) (E.neg E.one)
    have ih := gs_mul w n
    calc E.mul (E.add w (E.neg E.one)) (E.add (pw E w n) (CycChar.gs E w n))
        = E.add (E.mul (E.add w (E.neg E.one)) (pw E w n)) (E.mul (E.add w (E.neg E.one)) (CycChar.gs E w n)) := by lib_ring
      _ = E.add (E.mul (E.add w (E.neg E.one)) (pw E w n)) (E.add (pw E w n) (E.neg E.one)) := by rw [ih]
      _ = E.add (E.mul (pw E w n) w) (E.neg E.one) := by lib_ring

/-- **Σ_(i<n) w^i = 0** when w^n = 1, w ≠ 1 and E has no zero divisors. -/
theorem gs_zero (hK : NoZD E) (w : S) (hw1 : w ≠ E.one) (n : Nat) (hwn : pw E w n = E.one) : CycChar.gs E w n = E.zero := by
  have h := gs_mul E w n
  rw [hwn] at h
  have h0 : E.mul (E.add w (E.neg E.one)) (CycChar.gs E w n) = E.zero := h.trans (by lib_ring)
  cases hK _ _ h0 with
  | inl h1 =>
    exact absurd (calc w = E.add (E.add w (E.neg E.one)) E.one := by lib_ring
      _ = E.add E.zero E.one := by rw [h1]
      _ = E.one := by lib_ring) hw1
  | inr h2 => exact h2

/-- **Eisenstein's relation for A ∈ ℤ[C_ℓ] in a ring without zero divisors**: u a primitive ℓ-th root of unity
    (u^ℓ = 1, u^c ≠ 1 for 1 ≤ c ≤ ℓ − 1). -/
theorem cyc_eis_field (hK : NoZD E) (hpr : ∀ d, Dv d (j + 1 + 1 + 1) → d = 1 ∨ d = j + 1 + 1 + 1)
    (hg : OrdMul.Ord (ring (j + 1 + 1)) g (j + 1 + 1))
    (k t : Nat) (hN : j + 1 + 1 = (k + 2) * (t + 1)) (u : S) (hu : pw E u (k + 2) = E.one)
    (hprim : ∀ c, c < k + 1 → pw E u (c + 1) ≠ E.one)
    (k' : Nat) (hq : ∀ d, Dv d (k' + 1 + 1) → d = 1 ∨ d = k' + 1 + 1) (hE : nsm E (k' + 1 + 1) E.one = E.zero) (e : Nat)
    (hQ : nsm (ring (j + 1 + 1)) ((k' + 1 + 1) ^ e) (ring (j + 1 + 1)).one ≠ (ring (j + 1 + 1)).zero)
    (M : Nat) (hqn : (k' + 1 + 1) ^ e = (k + 2) * M + 1)
    (ι : Zp (k' + 1) → S) (hιa : ∀ a b, ι ((ring (k' + 1)).add a b) = E.add (ι a) (ι b))
    (hιm : ∀ a b, ι ((ring (k' + 1)).mul a b) = E.mul (ι a) (ι b)) (hι1 : ι (ring (k' + 1)).one = E.one)
    (hι0 : ι (ring (k' + 1)).zero = E.zero)
    (hp : nsm (ring (k' + 1)) (j + 1 + 1 + 1) (ring (k' + 1)).one ≠ (ring (k' + 1)).zero) (s : Nat) (hs : M = (k' + 1) * s) :
    CycChar.psi (j + 1) g E u (pw (ring (j + 1 + 1)) (nsm (ring (j + 1 + 1)) ((k' + 1 + 1) ^ e) (ring (j + 1 + 1)).one) (j + 1)) =
      pw E (phz E (k + 1) u (EisBridge.AA (gring LibInt.intR (k + 1)) j (CycPrim.chi (k + 1) j g) k)) M :=
  cyc_eis E j g hpr hg k t hN u hu
    (fun c hc => gs_zero E hK _ (hprim c hc) (k + 2)
      (by rw [StickHom.pw_swap E u (c + 1) (k + 2), hu]; exact NthEis.pw_one E _))
    k' hq hE e hQ M hqn ι hιa hιm hι1 hι0 hp s hs

end CycEis

#print axioms CycEis.psi_pw
#print axioms CycEis.psi_ell
#print axioms CycEis.pw_ell_mul
#print axioms CycEis.psi_inv
#print axioms CycEis.psi_fix
#print axioms CycEis.phz_add
#print axioms CycEis.phz_mul
#print axioms CycEis.phz_zero
#print axioms CycEis.phz_delta
#print axioms CycEis.phz_one
#print axioms CycEis.phz_chi
#print axioms CycEis.cyc_eis
#print axioms CycEis.gs_mul
#print axioms CycEis.gs_zero
#print axioms CycEis.cyc_eis_field
