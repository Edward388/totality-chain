/-
  lang/CycNorm — T49/T54 (every prime ℓ = k + 2 ≥ 3): **J(ψ, ψ)·J(ψ̄, ψ̄) = p in ℤ[ζ_ℓ] = ℤ[C_ℓ]/(N)**.
  ψ = u^dlog with u = [σ] (CycUnit, coefficients ℤ). In ℤ[C_ℓ] itself this fails (Σψ = ((p−1)/ℓ)·N ≠ 0); in the
  quotient N = 0 and all hypotheses of CharSumGen.jac_norm hold:
    nsm_int      n·1 = n in ℤ
    val_nsm      coordinates of n·a in R[C_ℓ]/(N) are n·a(x)
    cancel       (p − 1)·a = (p − 1)·b ⇒ a = b in ℤ[C_ℓ]/(N)
    cyc_norm     J(ψ, ψ)·J(ψ∘ι, ψ∘ι) = p
  Lean 4 core only, proofs by hand (lib_ring), no axioms.
-/
import lang.CycUnit
import lang.CycFq
import lang.JacNormN
import lib.IntRing

namespace CycNorm

open FTAChain ZMod YMChain FiniteRecChain DetChain Frobenius GroupRing GroupRingFrob CharSumGen

theorem nsm_int : ∀ c : Nat, nsm LibInt.intR c LibInt.intR.one = Int.ofNat c
  | 0 => rfl
  | c + 1 => by
    show Int.add (nsm LibInt.intR c LibInt.intR.one) 1 = Int.ofNat (c + 1)
    rw [nsm_int c]
    rfl

theorem val_nsm {R : Type} (K : CRing R) (m : Nat) (a : CycRing.C K m) (x : Zp m) :
    ∀ c : Nat, gt K m (nsm (CycRing.cyc K m) c a).val x = nsm K c (gt K m a.val x)
  | 0 => by
    show gt K m (gzero K m) x = K.zero
    unfold gzero; rw [gt_tb]
  | c + 1 => by
    show gt K m (gadd K m (nsm (CycRing.cyc K m) c a).val a.val) x = K.add (nsm K c (gt K m a.val x)) (gt K m a.val x)
    unfold gadd
    rw [gt_tb, val_nsm K m a x c]

/-- **cancellation of c ≥ 1 in ℤ[C_ℓ]/(N)**. -/
theorem cancel (m c : Nat) (a b : CycRing.C LibInt.intR m)
    (h : nsm (CycRing.cyc LibInt.intR m) (c + 1) a = nsm (CycRing.cyc LibInt.intR m) (c + 1) b) : a = b :=
  CycRing.cext LibInt.intR m _ _ (ext LibInt.intR m _ _ (fun x => by
    have hx : nsm LibInt.intR (c + 1) (gt LibInt.intR m a.val x) = nsm LibInt.intR (c + 1) (gt LibInt.intR m b.val x) := by
      rw [← val_nsm, ← val_nsm, h]
    rw [Teich.nsm_one_mul LibInt.intR (c + 1) (gt LibInt.intR m a.val x),
      Teich.nsm_one_mul LibInt.intR (c + 1) (gt LibInt.intR m b.val x), nsm_int] at hx
    have h0 : LibInt.intR.mul (Int.ofNat (c + 1)) (LibInt.intR.add (gt LibInt.intR m a.val x) (LibInt.intR.neg (gt LibInt.intR m b.val x)))
        = LibInt.intR.zero := by
      calc LibInt.intR.mul (Int.ofNat (c + 1)) (LibInt.intR.add (gt LibInt.intR m a.val x) (LibInt.intR.neg (gt LibInt.intR m b.val x)))
          = LibInt.intR.add (LibInt.intR.mul (Int.ofNat (c + 1)) (gt LibInt.intR m a.val x))
              (LibInt.intR.neg (LibInt.intR.mul (Int.ofNat (c + 1)) (gt LibInt.intR m b.val x))) := by lib_ring
        _ = LibInt.intR.add (LibInt.intR.mul (Int.ofNat (c + 1)) (gt LibInt.intR m b.val x))
              (LibInt.intR.neg (LibInt.intR.mul (Int.ofNat (c + 1)) (gt LibInt.intR m b.val x))) := by rw [hx]
        _ = LibInt.intR.zero := by lib_ring
    cases LibInt.int_noZD _ _ h0 with
    | inl e => exact Nat.noConfusion (Int.ofNat.inj e)
    | inr e =>
      calc gt LibInt.intR m a.val x
          = LibInt.intR.add (LibInt.intR.add (gt LibInt.intR m a.val x) (LibInt.intR.neg (gt LibInt.intR m b.val x)))
              (gt LibInt.intR m b.val x) := by lib_ring
        _ = LibInt.intR.add LibInt.intR.zero (gt LibInt.intR m b.val x) := by rw [e]
        _ = gt LibInt.intR m b.val x := by lib_ring))

/-- **J(ψ, ψ)·J(ψ̄, ψ̄) = p in ℤ[ζ_ℓ]**, ψ = u^dlog, ℓ = k + 2 ≥ 3 prime, p − 1 = ℓ(t + 1). -/
theorem cyc_norm (j : Nat) (g : Zp (j + 1 + 1)) (hpr : ∀ d, Dv d (j + 1 + 1 + 1) → d = 1 ∨ d = j + 1 + 1 + 1)
    (hg : OrdMul.Ord (ring (j + 1 + 1)) g (j + 1 + 1))
    (k t : Nat) (hk : 1 ≤ k) (hℓ : ∀ d, Dv d (k + 1 + 1) → d = 1 ∨ d = k + 1 + 1) (hN : j + 1 + 1 = (k + 1 + 1) * (t + 1)) :
    (CycRing.cyc LibInt.intR (k + 1)).mul
        (J2 (CycRing.cyc LibInt.intR (k + 1)) j (CycChar.psi (j + 1) g (CycRing.cyc LibInt.intR (k + 1)) (CycUnit.u LibInt.intR (k + 1)))
          (CycChar.psi (j + 1) g (CycRing.cyc LibInt.intR (k + 1)) (CycUnit.u LibInt.intR (k + 1))))
        (J2 (CycRing.cyc LibInt.intR (k + 1)) j
          (fun x => CycChar.psi (j + 1) g (CycRing.cyc LibInt.intR (k + 1)) (CycUnit.u LibInt.intR (k + 1)) (iv j x))
          (fun x => CycChar.psi (j + 1) g (CycRing.cyc LibInt.intR (k + 1)) (CycUnit.u LibInt.intR (k + 1)) (iv j x))) =
      Pp (CycRing.cyc LibInt.intR (k + 1)) j := by
  have hw : pw (CycRing.cyc LibInt.intR (k + 1)) (CycUnit.u LibInt.intR (k + 1)) (j + 1 + 1) = (CycRing.cyc LibInt.intR (k + 1)).one := by
    rw [hN, ← TwoPower.pwpow, CycUnit.u_ell]
    exact NthEis.pw_one _ _
  have hz1 := CycUnit.gs_u LibInt.intR k hℓ 1 (CycFq.small_ne k 0 (Nat.succ_lt_succ (Nat.zero_lt_succ k)))
  rw [show pw (CycRing.cyc LibInt.intR (k + 1)) (CycUnit.u LibInt.intR (k + 1)) 1 = CycUnit.u LibInt.intR (k + 1) by
    show (CycRing.cyc LibInt.intR (k + 1)).mul (CycRing.cyc LibInt.intR (k + 1)).one (CycUnit.u LibInt.intR (k + 1)) = _; lib_ring] at hz1
  have hz2 := CycUnit.gs_u LibInt.intR k hℓ (1 + 1) (CycFq.small_ne k 1 (Nat.succ_lt_succ (Nat.succ_lt_succ hk)))
  have hs2 : sumK (CycRing.cyc LibInt.intR (k + 1))
      (fun a => (CycRing.cyc LibInt.intR (k + 1)).mul
        (CycChar.psi (j + 1) g (CycRing.cyc LibInt.intR (k + 1)) (CycUnit.u LibInt.intR (k + 1)) a)
        (CycChar.psi (j + 1) g (CycRing.cyc LibInt.intR (k + 1)) (CycUnit.u LibInt.intR (k + 1)) a)) (LL j) =
      (CycRing.cyc LibInt.intR (k + 1)).zero :=
    (sumK_ext _ _ _ (fun a => (show (CycRing.cyc LibInt.intR (k + 1)).mul
        (CycChar.psi (j + 1) g (CycRing.cyc LibInt.intR (k + 1)) (CycUnit.u LibInt.intR (k + 1)) a)
        (CycChar.psi (j + 1) g (CycRing.cyc LibInt.intR (k + 1)) (CycUnit.u LibInt.intR (k + 1)) a) =
        pw (CycRing.cyc LibInt.intR (k + 1)) (CycChar.psi (j + 1) g (CycRing.cyc LibInt.intR (k + 1)) (CycUnit.u LibInt.intR (k + 1)) a) (1 + 1) by
          show _ = (CycRing.cyc LibInt.intR (k + 1)).mul ((CycRing.cyc LibInt.intR (k + 1)).mul (CycRing.cyc LibInt.intR (k + 1)).one _) _
          lib_ring).trans
        (CycChar.psi_pow (j + 1) g (CycRing.cyc LibInt.intR (k + 1)) (CycUnit.u LibInt.intR (k + 1)) a 1)) (LL j)).trans
      (CycChar.sum_psi (j + 1) g _ hpr hg _ (k + 1 + 1) (t + 1) hN hz2)
  refine CharSumGen.jac_norm (CycRing.cyc LibInt.intR (k + 1)) j hpr _
    (CycChar.psi_mul (j + 1) g _ hpr hg _ hw) (CycChar.psi_one (j + 1) g _ hpr hg _) (CycChar.psi_zero (j + 1) g _ _)
    (CycChar.sum_psi (j + 1) g _ hpr hg _ (k + 1 + 1) (t + 1) hN hz1) hs2
    ((reindex (CycRing.cyc LibInt.intR (k + 1)) (LL j) (CMInert.complete_allZ (j + 1 + 1) _) (iv j) (iv j)
      (CharSumGen.iv_iv j hpr) (CharSumGen.iv_iv j hpr)
      (fun a => (CycRing.cyc LibInt.intR (k + 1)).mul
        (CycChar.psi (j + 1) g (CycRing.cyc LibInt.intR (k + 1)) (CycUnit.u LibInt.intR (k + 1)) a)
        (CycChar.psi (j + 1) g (CycRing.cyc LibInt.intR (k + 1)) (CycUnit.u LibInt.intR (k + 1)) a))).trans hs2) ?_
  intro a b hab
  apply cancel (k + 1) (j + 1) a b
  have e : ∀ y, (CycRing.cyc LibInt.intR (k + 1)).mul y
      ((CycRing.cyc LibInt.intR (k + 1)).add (Pp (CycRing.cyc LibInt.intR (k + 1)) j) ((CycRing.cyc LibInt.intR (k + 1)).neg (CycRing.cyc LibInt.intR (k + 1)).one)) =
      nsm (CycRing.cyc LibInt.intR (k + 1)) (j + 1 + 1) y := fun y => by
    rw [NthEis.pp_nsm, Teich.nsm_one_mul (CycRing.cyc LibInt.intR (k + 1)) (j + 1 + 1) y]
    show (CycRing.cyc LibInt.intR (k + 1)).mul y ((CycRing.cyc LibInt.intR (k + 1)).add
      ((CycRing.cyc LibInt.intR (k + 1)).add (nsm (CycRing.cyc LibInt.intR (k + 1)) (j + 1 + 1) (CycRing.cyc LibInt.intR (k + 1)).one)
        (CycRing.cyc LibInt.intR (k + 1)).one) ((CycRing.cyc LibInt.intR (k + 1)).neg (CycRing.cyc LibInt.intR (k + 1)).one)) = _
    lib_ring
  rw [← e a, ← e b]
  exact hab

end CycNorm

#print axioms CycNorm.nsm_int
#print axioms CycNorm.val_nsm
#print axioms CycNorm.cancel
#print axioms CycNorm.cyc_norm
