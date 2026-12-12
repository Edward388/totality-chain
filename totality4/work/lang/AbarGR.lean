/-
  lang/AbarGR — T49 (O3'): **A·σ_(−1)(A) ≡ p^(ℓ−2) (mod N) in the group ring ℤ[C_ℓ]** (the hypothesis hA of WWbar.ww).
  The quotient map q : ℤ[C_ℓ] → ℤ[C_ℓ]/(N) (CycRing.qmap) sends χ to ψ_u and σ_(−1)A(χ) = A(χ^(ℓ−1)) to A(ψ̄);
  CycAbar.A_norm gives q(A·σ_(−1)A) = q(p^(ℓ−2)), and equal images differ by a constant vector:
    hc_neg    −1 = (ℓ − 1)·1 in 𝔽_ℓ
    q_nsm     q(n·1) = n·1
    q_chi     q(χ(x)) = ψ_u(x)
    q_A       q(A(χ)) = A(ψ_u)
    q_JA      q(σ_(−1)A(χ)) = A(ψ_u ∘ ι)
    red_eq    q(X) = q(Y) ⇒ X(b) = Y(b) + (X(top) − Y(top))
    abar_hA   (A·σ_(−1)A)(b) = p^(ℓ−2)·δ_b + s
  Lean 4 core only, proofs by hand (lib_ring, lib_int), no axioms.
-/
import lang.CycAbar
import lang.CycGalA
import lang.CycEis
import lang.NsmCoef
import lib.IntRing
import lib.RingTac

namespace AbarGR

open FTAChain ZMod YMChain FiniteRecChain DetChain Frobenius GroupRing GroupRingFrob CharSumGen

variable (j : Nat) (g : Zp (j + 1 + 1)) (hpr : ∀ d, Dv d (j + 1 + 1 + 1) → d = 1 ∨ d = j + 1 + 1 + 1)
  (hg : OrdMul.Ord (ring (j + 1 + 1)) g (j + 1 + 1))
  (k t : Nat) (hℓ : ∀ d, Dv d (k + 1 + 1) → d = 1 ∨ d = k + 1 + 1) (hN : j + 1 + 1 = (k + 1 + 1) * (t + 1))

/-- −1 = (ℓ − 1)·1 in 𝔽_ℓ. -/
theorem hc_neg : StickBB.e (k + 1) = Frobenius.nsm (ring (k + 1)) (k + 1) (ring (k + 1)).one := by
  have h : (ring (k + 1)).add (Frobenius.nsm (ring (k + 1)) (k + 1) (ring (k + 1)).one) (ring (k + 1)).one
      = (ring (k + 1)).zero := ZMod.char_p (k + 1)
  show (ring (k + 1)).neg (ring (k + 1)).one = _
  generalize Frobenius.nsm (ring (k + 1)) (k + 1) (ring (k + 1)).one = X at h ⊢
  calc (ring (k + 1)).neg (ring (k + 1)).one
      = (ring (k + 1)).add X ((ring (k + 1)).neg ((ring (k + 1)).add X (ring (k + 1)).one)) := by lib_ring
    _ = (ring (k + 1)).add X ((ring (k + 1)).neg (ring (k + 1)).zero) := by rw [h]
    _ = X := by lib_ring

/-- q(n·1) = n·1. -/
theorem q_nsm : ∀ n, CycRing.qmap LibInt.intR (k + 1) (Frobenius.nsm (gring LibInt.intR (k + 1)) n (gring LibInt.intR (k + 1)).one)
    = Frobenius.nsm (CycRing.cyc LibInt.intR (k + 1)) n (CycRing.cyc LibInt.intR (k + 1)).one
  | 0 => CycRing.qmap_zero LibInt.intR (k + 1)
  | n + 1 => by
    show CycRing.qmap LibInt.intR (k + 1) (gadd LibInt.intR (k + 1)
        (Frobenius.nsm (gring LibInt.intR (k + 1)) n (gring LibInt.intR (k + 1)).one) (gone LibInt.intR (k + 1)))
      = (CycRing.cyc LibInt.intR (k + 1)).add
        (Frobenius.nsm (CycRing.cyc LibInt.intR (k + 1)) n (CycRing.cyc LibInt.intR (k + 1)).one) (CycRing.cyc LibInt.intR (k + 1)).one
    rw [CycRing.qmap_add, q_nsm n, CycRing.qmap_one]

/-- q(χ(x)) = ψ_u(x). -/
theorem q_chi (x : Zp (j + 1 + 1)) :
    CycRing.qmap LibInt.intR (k + 1) (CycPrim.chi (k + 1) j g x)
      = CycChar.psi (j + 1) g (CycRing.cyc LibInt.intR (k + 1)) (CycUnit.u LibInt.intR (k + 1)) x := by
  unfold CycPrim.chi CycChar.psi
  by_cases hx : x = (ring (j + 1 + 1)).zero
  · rw [ite_pos' _ _ hx, ite_pos' _ _ hx]
    exact CycRing.qmap_zero LibInt.intR (k + 1)
  · rw [ite_neg' _ _ hx, ite_neg' _ _ hx]
    exact (congrArg (fun a => CycRing.qmap LibInt.intR (k + 1) (mono LibInt.intR (k + 1) a 1))
      (CycUnit.nsm_mk (k + 1) (DLogF.dlog (j + 1) g x)).symm).trans
      (CycUnit.u_pow LibInt.intR (k + 1) (DLogF.dlog (j + 1) g x)).symm

/-- q(A(χ)) = A(ψ_u). -/
theorem q_A :
    CycRing.qmap LibInt.intR (k + 1) (EisBridge.AA (gring LibInt.intR (k + 1)) j (CycPrim.chi (k + 1) j g) k)
      = EisBridge.AA (CycRing.cyc LibInt.intR (k + 1)) j
          (CycChar.psi (j + 1) g (CycRing.cyc LibInt.intR (k + 1)) (CycUnit.u LibInt.intR (k + 1))) k :=
  EisBridge.aa_map (gring LibInt.intR (k + 1)) (CycRing.cyc LibInt.intR (k + 1)) (CycRing.qmap LibInt.intR (k + 1))
    (fun a b => CycRing.qmap_add LibInt.intR (k + 1) a b) (CycRing.qmap_zero LibInt.intR (k + 1))
    (fun a b => CycRing.qmap_mul LibInt.intR (k + 1) a b) (CycRing.qmap_one LibInt.intR (k + 1)) j
    (CycPrim.chi (k + 1) j g) _ (q_chi j g k) k

include hpr hg hN in
/-- q(σ_(−1)A(χ)) = A(ψ_u ∘ ι). -/
theorem q_JA :
    CycRing.qmap LibInt.intR (k + 1)
        (StickBB.J (k + 1) (EisBridge.AA (gring LibInt.intR (k + 1)) j (CycPrim.chi (k + 1) j g) k))
      = EisBridge.AA (CycRing.cyc LibInt.intR (k + 1)) j
          (fun x => CycChar.psi (j + 1) g (CycRing.cyc LibInt.intR (k + 1)) (CycUnit.u LibInt.intR (k + 1)) (iv j x)) k := by
  show CycRing.qmap LibInt.intR (k + 1) (CycGal.gsig LibInt.intR (k + 1) (StickBB.e (k + 1))
      (EisBridge.AA (gring LibInt.intR (k + 1)) j (CycPrim.chi (k + 1) j g) k)) = _
  rw [CycGalA.gsig_AA (k + 1) j g (StickBB.e (k + 1)) (StickBB.e (k + 1)) (StickBB.e_sq (k + 1)) k (hc_neg k) k]
  exact EisBridge.aa_map (gring LibInt.intR (k + 1)) (CycRing.cyc LibInt.intR (k + 1)) (CycRing.qmap LibInt.intR (k + 1))
    (fun a b => CycRing.qmap_add LibInt.intR (k + 1) a b) (CycRing.qmap_zero LibInt.intR (k + 1))
    (fun a b => CycRing.qmap_mul LibInt.intR (k + 1) a b) (CycRing.qmap_one LibInt.intR (k + 1)) j _ _
    (fun x => by
      show CycRing.qmap LibInt.intR (k + 1) (pw (gring LibInt.intR (k + 1)) (CycPrim.chi (k + 1) j g x) (k + 1)) = _
      rw [← CycUnit.qmap_pw, q_chi]
      exact CycEis.psi_inv (CycRing.cyc LibInt.intR (k + 1)) j g hpr hg k t hN (CycUnit.u LibInt.intR (k + 1))
        (CycUnit.u_ell LibInt.intR (k + 1)) x) k

/-- equal images under q differ by a constant vector. -/
theorem red_eq (X Y : V Int (k + 1 + 1))
    (h : CycRing.qmap LibInt.intR (k + 1) X = CycRing.qmap LibInt.intR (k + 1) Y) (b : Zp (k + 1)) :
    gt LibInt.intR (k + 1) X b = gt LibInt.intR (k + 1) Y b
      + (gt LibInt.intR (k + 1) X (CycRing.top (k + 1)) + -gt LibInt.intR (k + 1) Y (CycRing.top (k + 1))) := by
  have h1 : gt LibInt.intR (k + 1) (CycRing.red LibInt.intR (k + 1) X) b
      = gt LibInt.intR (k + 1) (CycRing.red LibInt.intR (k + 1) Y) b := by
    rw [show CycRing.red LibInt.intR (k + 1) X = CycRing.red LibInt.intR (k + 1) Y from congrArg Subtype.val h]
  rw [CycRing.gt_red, CycRing.gt_red] at h1
  have h2 : gt LibInt.intR (k + 1) X b + -gt LibInt.intR (k + 1) X (CycRing.top (k + 1))
      = gt LibInt.intR (k + 1) Y b + -gt LibInt.intR (k + 1) Y (CycRing.top (k + 1)) := h1
  generalize gt LibInt.intR (k + 1) X b = a at h2 ⊢
  generalize gt LibInt.intR (k + 1) Y b = c at h2 ⊢
  generalize gt LibInt.intR (k + 1) X (CycRing.top (k + 1)) = d at h2 ⊢
  generalize gt LibInt.intR (k + 1) Y (CycRing.top (k + 1)) = e at h2 ⊢
  calc a = (a + -d) + d := by lib_int
    _ = (c + -e) + d := by rw [h2]
    _ = c + (d + -e) := by lib_int

include hpr hg hℓ hN in
/-- **A·σ_(−1)A ≡ p^(ℓ−2) (mod N)** in ℤ[C_ℓ]: the hypothesis hA of WWbar.ww for the primary element A. -/
theorem abar_hA : ∃ sA : Int, ∀ b, gt LibInt.intR (k + 1)
      (gmul LibInt.intR (k + 1) (EisBridge.AA (gring LibInt.intR (k + 1)) j (CycPrim.chi (k + 1) j g) k)
        (StickBB.J (k + 1) (EisBridge.AA (gring LibInt.intR (k + 1)) j (CycPrim.chi (k + 1) j g) k))) b
      = LibRing.pw LibInt.intR (Int.ofNat (j + 1 + 1 + 1)) k * delta LibInt.intR b (ring (k + 1)).zero + sA := by
  have hq : CycRing.qmap LibInt.intR (k + 1)
      (gmul LibInt.intR (k + 1) (EisBridge.AA (gring LibInt.intR (k + 1)) j (CycPrim.chi (k + 1) j g) k)
        (StickBB.J (k + 1) (EisBridge.AA (gring LibInt.intR (k + 1)) j (CycPrim.chi (k + 1) j g) k)))
      = CycRing.qmap LibInt.intR (k + 1) (pw (gring LibInt.intR (k + 1))
          (Frobenius.nsm (gring LibInt.intR (k + 1)) (j + 1 + 1 + 1) (gring LibInt.intR (k + 1)).one) k) := by
    rw [CycRing.qmap_mul, q_A, q_JA j g hpr hg k t hN, CycAbar.A_norm j g hpr hg k t hℓ hN, NthEis.pp_nsm,
      ← q_nsm k (j + 1 + 1 + 1), CycUnit.qmap_pw]
  have hY := fun b => NsmCoef.gt_npw (k + 1) (Int.ofNat (j + 1 + 1 + 1)) _
    (fun y => NsmCoef.gt_nsm (k + 1) (j + 1 + 1 + 1) y) k b
  generalize Frobenius.pw (gring LibInt.intR (k + 1))
    (Frobenius.nsm (gring LibInt.intR (k + 1)) (j + 1 + 1 + 1) (gring LibInt.intR (k + 1)).one) k = Y at hq hY
  generalize gmul LibInt.intR (k + 1) (EisBridge.AA (gring LibInt.intR (k + 1)) j (CycPrim.chi (k + 1) j g) k)
    (StickBB.J (k + 1) (EisBridge.AA (gring LibInt.intR (k + 1)) j (CycPrim.chi (k + 1) j g) k)) = X at hq ⊢
  exact ⟨gt LibInt.intR (k + 1) X (CycRing.top (k + 1)) + -gt LibInt.intR (k + 1) Y (CycRing.top (k + 1)),
    fun b => by rw [red_eq k X Y hq b, hY b]⟩

end AbarGR

#print axioms AbarGR.hc_neg
#print axioms AbarGR.q_nsm
#print axioms AbarGR.q_chi
#print axioms AbarGR.q_A
#print axioms AbarGR.q_JA
#print axioms AbarGR.red_eq
#print axioms AbarGR.abar_hA
