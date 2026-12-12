/-
  lang/PhzModN — T49 (from A to α, step 1): **evaluation at u kills N**, so the element-level
  Stickelberger congruence A ≡ ε σ^j B (mod N) becomes an equation in E = R[C_ℓ]/(N):
    sumK_cmul    Σ c·f = c·Σ f
    sumK_addc    Σ (f + c)·g = Σ f g + c·Σ g
    phz_modn     Σ_b z^b = 0 and u ≡ v (mod N) ⇒ φ_z(u) = φ_z(v)
    phz_mono     φ_z(s·σ^a) = s·z^a
    rng_gs       Σ_(i<n) w^i over rng n is CycChar.gs w n
    sum_u        Σ_b u^b = 0 in R[C_ℓ]/(N) (ℓ prime)
    phz_u_modn   u ≡ v (mod N) ⇒ φ_u(u) = φ_u(v) in R[C_ℓ]/(N)
    phz_A_B      A ≡ ε σ^j B (mod N) ⇒ φ_u(A) = ε·u^j·φ_u(B)
  Lean 4 core only, proofs by hand (lib_ring), no axioms.
-/
import lang.ModN
import lang.CycEis
import lang.CycUnit
import lang.PhzSum
import lib.RingTac
import lib.Semi

namespace PhzModN

open FTAChain ZMod YMChain FiniteRecChain DetChain Frobenius GroupRing GroupRingFrob
open LibRing (castZ castN)

variable {S : Type} (E : CRing S)

theorem sumK_cmul {A : Type} (c : S) (f : A → S) : ∀ l : List A,
    sumK E (fun a => E.mul c (f a)) l = E.mul c (sumK E f l)
  | [] => by show E.zero = E.mul c E.zero; lib_ring
  | a :: l => by
    show E.add (E.mul c (f a)) (sumK E (fun a => E.mul c (f a)) l) = E.mul c (E.add (f a) (sumK E f l))
    rw [sumK_cmul c f l]
    lib_ring

theorem sumK_addc {A : Type} (c : S) (f g : A → S) : ∀ l : List A,
    sumK E (fun a => E.mul (E.add (f a) c) (g a)) l
      = E.add (sumK E (fun a => E.mul (f a) (g a)) l) (E.mul c (sumK E g l))
  | [] => by show E.zero = E.add E.zero (E.mul c E.zero); lib_ring
  | a :: l => by
    show E.add (E.mul (E.add (f a) c) (g a)) (sumK E (fun a => E.mul (E.add (f a) c) (g a)) l)
      = E.add (E.add (E.mul (f a) (g a)) (sumK E (fun a => E.mul (f a) (g a)) l)) (E.mul c (E.add (g a) (sumK E g l)))
    rw [sumK_addc c f g l]
    generalize sumK E (fun a => E.mul (f a) (g a)) l = X
    generalize sumK E g l = Y
    lib_ring

theorem phz_eq (m : Nat) (z : S) (v : V Int (m + 1)) :
    CycEis.phz E m z v = sumK E (fun b => E.mul (castZ E (gt LibInt.intR m v b)) (pw E z b.val)) (L m) :=
  PhzSum.phz_sum E m z v

/-- **φ_z respects congruence mod N when Σ_b z^b = 0**. -/
theorem phz_modn (m : Nat) (z : S) (hs : sumK E (fun b : Zp m => pw E z b.val) (L m) = E.zero)
    (u v : V Int (m + 1)) (h : ModN.ModN m u v) : CycEis.phz E m z u = CycEis.phz E m z v := by
  obtain ⟨t, ht⟩ := h
  have e1 : sumK E (fun b => E.mul (castZ E (gt LibInt.intR m u b)) (pw E z b.val)) (L m)
      = sumK E (fun b => E.mul (E.add (castZ E (gt LibInt.intR m v b)) (castZ E t)) (pw E z b.val)) (L m) :=
    sumK_ext E _ _ (fun b => by rw [ht b, IntCast.castZ_add]) (L m)
  have e2 := sumK_addc E (castZ E t) (fun b => castZ E (gt LibInt.intR m v b)) (fun b : Zp m => pw E z b.val) (L m)
  rw [phz_eq, phz_eq, e1]
  refine e2.trans ?_
  show E.add (sumK E (fun b => E.mul (castZ E (gt LibInt.intR m v b)) (pw E z b.val)) (L m))
      (E.mul (castZ E t) (sumK E (fun b : Zp m => pw E z b.val) (L m))) = _
  rw [hs]
  lib_ring

/-- **φ_z(s·σ^a) = s·z^a**. -/
theorem phz_mono (m : Nat) (z : S) (a : Zp m) (s : Int) :
    CycEis.phz E m z (mono LibInt.intR m a s) = E.mul (castZ E s) (pw E z a.val) := by
  have e1 : sumK E (fun b => E.mul (castZ E (gt LibInt.intR m (mono LibInt.intR m a s) b)) (pw E z b.val)) (L m)
      = sumK E (fun b => E.mul (castZ E s) (E.mul (delta E b a) (pw E z b.val))) (L m) :=
    sumK_ext E _ _ (fun b => by
      rw [gt_mono]
      show E.mul (castZ E (s * delta LibInt.intR b a)) (pw E z b.val) = _
      rw [HasseDavenport.castZ_mul, CycPrim.cast_delta]
      lib_ring) (L m)
  rw [phz_eq, e1]
  refine (sumK_cmul E (castZ E s) (fun b => E.mul (delta E b a) (pw E z b.val)) (L m)).trans ?_
  exact congrArg (E.mul (castZ E s)) (pick E _ (CMInert.complete_allZ m E) (fun b => pw E z b.val) a)

theorem rng_gs (w : S) : ∀ n, sumK E (fun i => pw E w i) (CycUnit.rng n) = CycChar.gs E w n
  | 0 => rfl
  | n + 1 => by
    show sumK E (fun i => pw E w i) (CycUnit.rng n ++ [n]) = E.add (pw E w n) (CycChar.gs E w n)
    rw [sumK_append, rng_gs w n]
    show E.add (CycChar.gs E w n) (E.add (pw E w n) E.zero) = _
    lib_ring

variable {R : Type} (K : CRing R)

/-- **Σ_b u^b = 0 in R[C_ℓ]/(N)**, ℓ = n + 2 prime. -/
theorem sum_u (n : Nat) (hpr : ∀ d, Dv d (n + 1 + 1) → d = 1 ∨ d = n + 1 + 1) :
    sumK (CycRing.cyc K (n + 1)) (fun b : Zp (n + 1) => pw (CycRing.cyc K (n + 1)) (CycUnit.u K (n + 1)) b.val) (L (n + 1))
      = (CycRing.cyc K (n + 1)).zero := by
  show sumK (CycRing.cyc K (n + 1)) (fun b : Zp (n + 1) => pw (CycRing.cyc K (n + 1)) (CycUnit.u K (n + 1)) b.val)
    (CMInert.allZ (n + 1) (n + 1 + 1)) = _
  rw [CycUnit.sum_allZ (n + 1) (CycRing.cyc K (n + 1)) _ (n + 1 + 1)]
  have e1 : sumK (CycRing.cyc K (n + 1)) (fun i => pw (CycRing.cyc K (n + 1)) (CycUnit.u K (n + 1)) (md (n + 1) i))
        (CycUnit.rng (n + 1 + 1))
      = sumK (CycRing.cyc K (n + 1)) (fun i => pw (CycRing.cyc K (n + 1)) (CycUnit.u K (n + 1)) i) (CycUnit.rng (n + 1 + 1)) :=
    sumK_ext (CycRing.cyc K (n + 1)) _ _ (fun i =>
      GEval.pw_md (CycRing.cyc K (n + 1)) (n + 1) _ (CycUnit.u_ell K (n + 1)) i) (CycUnit.rng (n + 1 + 1))
  refine Eq.trans e1 ?_
  rw [rng_gs]
  have h1 : CycUnit.u K (n + 1) = pw (CycRing.cyc K (n + 1)) (CycUnit.u K (n + 1)) 1 := by
    show CycUnit.u K (n + 1) = (CycRing.cyc K (n + 1)).mul (CycRing.cyc K (n + 1)).one (CycUnit.u K (n + 1))
    exact ((CycRing.cyc K (n + 1)).one_mul _).symm
  rw [h1]
  apply CycUnit.gs_u K n hpr 1
  intro h0
  rw [CycUnit.nsm_mk (n + 1) 1] at h0
  have hv := congrArg Subtype.val h0
  have e1 : (mk (n + 1) 1).val = 1 := md_small (n + 1) 1 (Nat.succ_lt_succ (Nat.zero_lt_succ n))
  have e0 : ((ring (n + 1)).zero).val = 0 := md_small (n + 1) 0 (Nat.zero_lt_succ (n + 1))
  rw [e1, e0] at hv
  exact Nat.noConfusion hv

/-- **u ≡ v (mod N) ⇒ φ_u(u) = φ_u(v)** in R[C_ℓ]/(N). -/
theorem phz_u_modn (n : Nat) (hpr : ∀ d, Dv d (n + 1 + 1) → d = 1 ∨ d = n + 1 + 1) (x y : V Int (n + 1 + 1))
    (h : ModN.ModN (n + 1) x y) :
    CycEis.phz (CycRing.cyc K (n + 1)) (n + 1) (CycUnit.u K (n + 1)) x
      = CycEis.phz (CycRing.cyc K (n + 1)) (n + 1) (CycUnit.u K (n + 1)) y :=
  phz_modn (CycRing.cyc K (n + 1)) (n + 1) _ (sum_u K n hpr) x y h

/-- **A ≡ ε σ^j B (mod N) ⇒ φ_u(A) = ε·u^j·φ_u(B)** in R[C_ℓ]/(N). -/
theorem phz_A_B (n : Nat) (hpr : ∀ d, Dv d (n + 1 + 1) → d = 1 ∨ d = n + 1 + 1) (x y : V Int (n + 1 + 1))
    (jj : Zp (n + 1)) (ε : Int) (h : ModN.ModN (n + 1) x (gmul LibInt.intR (n + 1) (mono LibInt.intR (n + 1) jj ε) y)) :
    CycEis.phz (CycRing.cyc K (n + 1)) (n + 1) (CycUnit.u K (n + 1)) x
      = (CycRing.cyc K (n + 1)).mul
          ((CycRing.cyc K (n + 1)).mul (castZ (CycRing.cyc K (n + 1)) ε) (pw (CycRing.cyc K (n + 1)) (CycUnit.u K (n + 1)) jj.val))
          (CycEis.phz (CycRing.cyc K (n + 1)) (n + 1) (CycUnit.u K (n + 1)) y) := by
  rw [phz_u_modn K n hpr _ _ h]
  show CycEis.phz (CycRing.cyc K (n + 1)) (n + 1) (CycUnit.u K (n + 1))
      ((gring LibInt.intR (n + 1)).mul (mono LibInt.intR (n + 1) jj ε) y) = _
  rw [CycEis.phz_mul (CycRing.cyc K (n + 1)) (n + 1) _ (CycUnit.u_ell K (n + 1)), phz_mono]

end PhzModN

#print axioms PhzModN.sumK_cmul
#print axioms PhzModN.sumK_addc
#print axioms PhzModN.phz_eq
#print axioms PhzModN.phz_modn
#print axioms PhzModN.phz_mono
#print axioms PhzModN.rng_gs
#print axioms PhzModN.sum_u
#print axioms PhzModN.phz_u_modn
#print axioms PhzModN.phz_A_B
