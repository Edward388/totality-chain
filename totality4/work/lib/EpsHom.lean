/-
  lib/EpsHom.lean — T46 shared library (G1650): the augmentation ε : ℤ[ζ_ℓ] → K, ζ ↦ 1, for a ring K of characteristic ℓ
  (castN K ℓ = 0), and its kernel: ε(X) = 0 in a field of characteristic ℓ ⇒ X ∈ (1 − ζ).

    evS_one_const  Σ_{i<k} 1 = castN k
    eps_root       Φ_ℓ(1) = ℓ = 0 in K
    eps, eps_hom   ε = evaluation at 1, a ring homomorphism
    eps_val        ε(X) = castZ (Σ_i x_i)
    geo_rel        (1 − ζ)·(Σ_i x_i (1 + … + ζ^(i−1))) = Σ_i x_i − X
    eps_ker        ε(X) = 0 (prime characteristic ℓ) ⇒ X = (1 − ζ)·Y
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.NormOneMinus
import lib.IntDvdCast
import lib.VandEval
import lib.TraceGal

namespace LibEpsHom
open DetChain LibRing LibTPoly LibKumFrob LibMonicQuot LibPhiRed LibQuotEval LibHeckeHom LibSum LibSemi LibRootUnity

section Gen
variable {R : Type} (K : CRing R)

theorem evS_one_const : ∀ k, evS K (castZ K) K.one (fun _ => (1 : Int)) k = castN K k
  | 0 => rfl
  | k + 1 => by
    show K.add (evS K (castZ K) K.one (fun _ => (1 : Int)) k) (K.mul (K.add K.one K.zero) (pw K K.one k)) = K.add K.one (castN K k)
    rw [evS_one_const k, LibFermat.pw_one]
    generalize castN K k = c; lib_ring

theorem eps_root (n : Nat) (hch : castN K (n + 2) = K.zero) :
    K.add (evS K (castZ K) K.one (phig n) (n + 1)) (pw K K.one (n + 1)) = K.zero := by
  have e1 : evS K (castZ K) K.one (phig n) (n + 1) = evS K (castZ K) K.one (fun _ => (1 : Int)) (n + 1) :=
    evS_ext_lt K _ _ K.one (n + 1) (fun i hi => phig_one n i (Nat.le_of_lt_succ hi))
  rw [e1, evS_one_const, LibFermat.pw_one]
  rw [show K.add (castN K (n + 1)) K.one = castN K (n + 2) by
    show _ = K.add K.one (castN K (n + 1)); generalize castN K (n + 1) = c; lib_ring, hch]

/-- ε = evaluation at ζ = 1 -/
def eps (n : Nat) : TP Int n → R := redP K n K.one

theorem eps_hom (n : Nat) (hch : castN K (n + 2) = K.zero) : IsHom (phiR n) K (eps K n) :=
  evq_hom LibInt.intR K (castZ K) (castZ_hom K) K.one n (phig n) (phig_supp n) (eps_root K n hch)

theorem eps_val (n : Nat) (X : TP Int n) :
    eps K n X = castZ K (sum (toSemi LibInt.intR) (coeff LibInt.intR n X) (rng (n + 1))) := by
  show evS K (castZ K) K.one (coeff LibInt.intR n X) (n + 1) = _
  rw [LibVandEval.evS_sum K (castZ K) K.one, LibCastZ.castZ_sum]
  apply sum_ext (toSemi K); intro k
  show K.mul (castZ K (coeff LibInt.intR n X k)) (pw K K.one k) = castZ K (coeff LibInt.intR n X k)
  rw [LibFermat.pw_one]; generalize castZ K (coeff LibInt.intR n X k) = u; lib_ring

end Gen

section Phi
variable (n : Nat)

theorem term_i (c : Int) (i : Nat) :
    (phiR n).mul (LibNormOneMinus.oneSubT n) ((phiR n).mul (mono LibInt.intR n 0 c) (geoS (phiR n) (tt LibInt.intR n) i))
      = (phiR n).add (mono LibInt.intR n 0 c) ((phiR n).neg ((phiR n).mul (mono LibInt.intR n 0 c) (pw (phiR n) (tt LibInt.intR n) i))) := by
  have g := geo_mul (phiR n) (tt LibInt.intR n) i
  have e : (phiR n).mul (LibNormOneMinus.oneSubT n) ((phiR n).mul (mono LibInt.intR n 0 c) (geoS (phiR n) (tt LibInt.intR n) i))
      = (phiR n).mul (mono LibInt.intR n 0 c) ((phiR n).neg ((phiR n).mul (sub (phiR n) (tt LibInt.intR n) (phiR n).one) (geoS (phiR n) (tt LibInt.intR n) i))) := by
    show (phiR n).mul ((phiR n).add (phiR n).one ((phiR n).neg (tt LibInt.intR n))) _ = _
    generalize mono LibInt.intR n 0 c = m; generalize geoS (phiR n) (tt LibInt.intR n) i = u; generalize tt LibInt.intR n = x
    unfold sub; lib_ring
  rw [e, g]
  show (phiR n).mul (mono LibInt.intR n 0 c) ((phiR n).neg ((phiR n).add (pw (phiR n) (tt LibInt.intR n) i) ((phiR n).neg (phiR n).one))) = _
  generalize mono LibInt.intR n 0 c = m; generalize pw (phiR n) (tt LibInt.intR n) i = u; lib_ring

theorem geo_rel (hn : 1 ≤ n) (X : TP Int n) :
    (phiR n).mul (LibNormOneMinus.oneSubT n) (sum (toSemi (phiR n)) (fun i => (phiR n).mul (mono LibInt.intR n 0 (coeff LibInt.intR n X i))
        (geoS (phiR n) (tt LibInt.intR n) i)) (rng (n + 1)))
      = (phiR n).add (mono LibInt.intR n 0 (sum (toSemi LibInt.intR) (coeff LibInt.intR n X) (rng (n + 1)))) ((phiR n).neg X) := by
  refine (mul_sum (toSemi (phiR n)) _ _ _).trans ?_
  refine (sum_ext (toSemi (phiR n)) _ _ (fun i => term_i n (coeff LibInt.intR n X i) i) _).trans ?_
  refine (sum_add (toSemi (phiR n)) _ _ _).trans ?_
  have h1 := (LibNormHom.hom_sum LibInt.intR (phiR n) (fun a => mono LibInt.intR n 0 a)
    (LibNormHom.c0_hom LibInt.intR n (phig n) (phig_supp n)) (coeff LibInt.intR n X) (rng (n + 1))).symm
  have h2 := (LibSum.sum_neg (phiR n) (fun i => (phiR n).mul (mono LibInt.intR n 0 (coeff LibInt.intR n X i)) (pw (phiR n) (tt LibInt.intR n) i)) (rng (n + 1))).trans
    (congrArg (phiR n).neg (LibQNorm.decomp_sum LibInt.intR n (phig n) (phig_supp n) hn X).symm)
  exact congr (congrArg (phiR n).add h1) h2

/-- **ker ε = (1 − ζ).** -/
theorem eps_ker (hn : 1 ≤ n) {T : Type} (G : LibKumTower.FFData T) (hpG : G.p1 + 1 = n + 2) (X : TP Int n)
    (h : eps G.K n X = G.K.zero) : ∃ Y : TP Int n, X = (phiR n).mul (LibNormOneMinus.oneSubT n) Y := by
  rw [eps_val] at h
  obtain ⟨c, hc⟩ := LibIntDvdCast.castZ_zero_dvd G.K G.p1 G.hp G.hch G.one_ne _ h
  rw [hpG] at hc
  obtain ⟨β, hβ⟩ := LibNormOneMinus.one_sub_t_dvd n hn
  refine ⟨(phiR n).add ((phiR n).mul β (mono LibInt.intR n 0 c))
    ((phiR n).neg (sum (toSemi (phiR n)) (fun i => (phiR n).mul (mono LibInt.intR n 0 (coeff LibInt.intR n X i))
        (geoS (phiR n) (tt LibInt.intR n) i)) (rng (n + 1)))), ?_⟩
  have e : (phiR n).mul (LibNormOneMinus.oneSubT n) ((phiR n).add ((phiR n).mul β (mono LibInt.intR n 0 c))
      ((phiR n).neg (sum (toSemi (phiR n)) (fun i => (phiR n).mul (mono LibInt.intR n 0 (coeff LibInt.intR n X i))
        (geoS (phiR n) (tt LibInt.intR n) i)) (rng (n + 1)))))
      = (phiR n).add ((phiR n).mul ((phiR n).mul (LibNormOneMinus.oneSubT n) β) (mono LibInt.intR n 0 c))
          ((phiR n).neg ((phiR n).mul (LibNormOneMinus.oneSubT n) (sum (toSemi (phiR n)) (fun i => (phiR n).mul (mono LibInt.intR n 0 (coeff LibInt.intR n X i))
            (geoS (phiR n) (tt LibInt.intR n) i)) (rng (n + 1))))) := by
    generalize LibNormOneMinus.oneSubT n = o; generalize mono LibInt.intR n 0 c = m
    generalize sum (toSemi (phiR n)) (fun i => (phiR n).mul (mono LibInt.intR n 0 (coeff LibInt.intR n X i))
        (geoS (phiR n) (tt LibInt.intR n) i)) (rng (n + 1)) = s
    lib_ring
  rw [e, hβ, geo_rel n hn X,
    show (phiR n).mul (mono LibInt.intR n 0 (Int.ofNat (n + 2))) (mono LibInt.intR n 0 c) = mono LibInt.intR n 0 (LibInt.intR.mul (Int.ofNat (n + 2)) c)
      from LibNormAdj.mono_mul LibInt.intR n (phig n) (phig_supp n) _ _, hc,
    show LibInt.intR.mul (Int.ofNat (n + 2)) c = LibInt.intR.mul c (Int.ofNat (n + 2)) from LibInt.intR.mul_comm _ _]
  generalize mono LibInt.intR n 0 (LibInt.intR.mul c (Int.ofNat (n + 2))) = m
  lib_ring

end Phi

end LibEpsHom

#print axioms LibEpsHom.evS_one_const
#print axioms LibEpsHom.eps_root
#print axioms LibEpsHom.eps_hom
#print axioms LibEpsHom.eps_val
#print axioms LibEpsHom.term_i
#print axioms LibEpsHom.geo_rel
#print axioms LibEpsHom.eps_ker
