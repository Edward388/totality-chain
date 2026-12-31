/-
  bsd/WAssocPf.lean — BSD goal T39F-E1e-3d-9 (associativity of the chord-tangent law on E(K)): window 1's
  associativity of the short-form law for all points (lang/ChordGroupAssocAll.assoc_full, through the byte copy
  in lib_shared) moves to the general Weierstrass law by lang/WeierBridge.weier_assoc (y -> y + (a1 x + a3)/2,
  with 1/2 in K = Q[t]/(g)). The non-singularity hypothesis of assoc_full is the discriminant: a point of the short
  curve with 2y = 0 and dg(x) = 0 moves back to a point of E with s = 2Y + a1 x + a3 = 0 and Fx = 0, and then
  -64 Delta = alpha F + beta s + gamma Fx (bsd/Tors9D.disc_tors) gives Delta = 0, against disc E /= 0. Every
  projective point of E(K) in any representative goes to a point of the law (on_toP). This proves the open
  statement AssocRed.WAssoc, and with AssocRed.clause3_of clause 3 of the trivial torsor in the revised form.
    w_short, s_short, f_short   the shifted point satisfies F = 0, s = 0, Fx = 0 (over any commutative ring)
    on_w                        F(x, y) = 0 gives the curve equation of lang/WeierBridge.OnW
    tors_false                  F = s = Fx = 0 at a point of K^2 contradicts Delta /= 0
    two_nz, half_mul            2 /= 0 in K and its inverse
    hns_k                       the non-singularity hypothesis of assoc_full for the shifted short curve
    on_toP                      toP of a projective point of E(K) lies on the curve (OnW)
    w_assoc                     AssocRed.WAssoc
    clause3_w                   clause 3 of the trivial torsor (revised form AssocRed.clause3P)
  Lean 4 core plus bsd/AssocRed, bsd/DiscK, lang/ChordGroupAssocAll. Proofs by hand.
-/
import bsd.AssocRed
import bsd.DiscK
import lang.ChordGroupAssocAll

namespace WAssocPf
open LibRat Open.RQ Open.BSDF Contrib.Edward388.T39FE3 KPoly KRed KRem KRing KCRing DetChain KEval LibRing KInt

section Gen
variable {R : Type} (K : CRing R)

/-- **The shifted point satisfies F = 0.** -/
theorem w_short (a1 a2 a3 a4 a6 i x y : R) (hy : K.mul y y = ChordThird.gc K (K.add a2 (K.mul (K.mul a1 i) (K.mul a1 i))) (K.add a4 (K.add (K.mul (K.mul a1 i) (K.mul a3 i)) (K.mul (K.mul a1 i) (K.mul a3 i)))) (K.add a6 (K.mul (K.mul a3 i) (K.mul a3 i))) x)
    (hi : K.mul i (K.add K.one K.one) = K.one) : Z3Aff6.wF K a1 a2 a3 a4 a6 x (K.add y (K.neg (K.add (K.mul (K.mul a1 i) x) (K.mul a3 i)))) = K.zero := by
  have hy2 : K.mul y y = (K.add (K.add (K.add (K.mul x (K.mul x x)) (K.mul (K.add a2 (K.mul (K.mul a1 i) (K.mul a1 i))) (K.mul x x))) (K.mul (K.add a4 (K.add (K.mul (K.mul a1 i) (K.mul a3 i)) (K.mul (K.mul a1 i) (K.mul a3 i)))) x)) (K.add a6 (K.mul (K.mul a3 i) (K.mul a3 i)))) := hy
  have k : Z3Aff6.wF K a1 a2 a3 a4 a6 x (K.add y (K.neg (K.add (K.mul (K.mul a1 i) x) (K.mul a3 i))))
      = K.add (K.add (K.mul y y) (K.neg (K.add (K.add (K.add (K.mul x (K.mul x x)) (K.mul (K.add a2 (K.mul (K.mul a1 i) (K.mul a1 i))) (K.mul x x))) (K.mul (K.add a4 (K.add (K.mul (K.mul a1 i) (K.mul a3 i)) (K.mul (K.mul a1 i) (K.mul a3 i)))) x)) (K.add a6 (K.mul (K.mul a3 i) (K.mul a3 i)))))) (K.mul (K.mul (K.add y (K.neg (K.add (K.mul (K.mul a1 i) x) (K.mul a3 i)))) (K.add (K.mul a1 x) a3)) (K.add K.one (K.neg (K.mul i (K.add K.one K.one))))) := by
    unfold Z3Aff6.wF
    lib_ring
  rw [k, hy2, hi]
  lib_ring

/-- **The shifted point satisfies s = 0.** -/
theorem s_short (a1 a3 i x y : R) (h2 : K.add y y = K.zero) (hi : K.mul i (K.add K.one K.one) = K.one) :
    Tors9.sT K x (K.add y (K.neg (K.add (K.mul (K.mul a1 i) x) (K.mul a3 i)))) a1 a3 = K.zero := by
  have k : Tors9.sT K x (K.add y (K.neg (K.add (K.mul (K.mul a1 i) x) (K.mul a3 i)))) a1 a3 = K.add (K.add y y) (K.mul (K.add (K.mul a1 x) a3) (K.add K.one (K.neg (K.mul i (K.add K.one K.one))))) := by
    unfold Tors9.sT
    lib_ring
  rw [k, h2, hi]
  lib_ring

/-- **The shifted point satisfies Fx = 0.** -/
theorem f_short (a1 a2 a3 a4 i x y : R) (h2 : K.add y y = K.zero)
    (hd : TangentThird.dg K (K.add a2 (K.mul (K.mul a1 i) (K.mul a1 i))) (K.add a4 (K.add (K.mul (K.mul a1 i) (K.mul a3 i)) (K.mul (K.mul a1 i) (K.mul a3 i)))) x = K.zero) (hi : K.mul i (K.add K.one K.one) = K.one) :
    Tors9.fxT K x (K.add y (K.neg (K.add (K.mul (K.mul a1 i) x) (K.mul a3 i)))) a1 a2 a4 = K.zero := by
  have hd2 : (K.add (K.add (K.mul (K.add (K.add K.one K.one) K.one) (K.mul x x)) (K.mul (K.add K.one K.one) (K.mul (K.add a2 (K.mul (K.mul a1 i) (K.mul a1 i))) x))) (K.add a4 (K.add (K.mul (K.mul a1 i) (K.mul a3 i)) (K.mul (K.mul a1 i) (K.mul a3 i))))) = K.zero := hd
  have k : Tors9.fxT K x (K.add y (K.neg (K.add (K.mul (K.mul a1 i) x) (K.mul a3 i)))) a1 a2 a4
      = K.add (K.add (K.add (K.add (K.mul (K.add (K.add K.one K.one) K.one) (K.mul x x)) (K.mul (K.add K.one K.one) (K.mul (K.add a2 (K.mul (K.mul a1 i) (K.mul a1 i))) x))) (K.add a4 (K.add (K.mul (K.mul a1 i) (K.mul a3 i)) (K.mul (K.mul a1 i) (K.mul a3 i))))) (K.neg (K.mul a1 (K.mul i (K.add y y))))) (K.mul (K.add (K.mul a1 (K.add (K.mul (K.mul a1 i) x) (K.mul a3 i))) (K.neg (K.mul a1 y))) (K.add K.one (K.neg (K.mul i (K.add K.one K.one))))) := by
    unfold Tors9.fxT
    rw [show castZ K 3 = K.add K.one (K.add K.one (K.add K.one K.zero)) from rfl,
      show castZ K 2 = K.add K.one (K.add K.one K.zero) from rfl]
    lib_ring
  rw [k, hd2, h2, hi]
  lib_ring

/-- **F(x, y) = 0 gives the curve equation of OnW.** -/
theorem on_w (b0 b1 b2 b3 b4 x y : R) (h : Z3Aff6.wF K b0 b1 b2 b3 b4 x y = K.zero) :
    K.add (K.add (K.mul y y) (K.mul (K.mul b0 x) y)) (K.mul b2 y) = ChordThird.gc K b1 b3 b4 x := by
  have k : K.add (K.add (K.mul y y) (K.mul (K.mul b0 x) y)) (K.mul b2 y)
      = K.add (ChordThird.gc K b1 b3 b4 x) (Z3Aff6.wF K b0 b1 b2 b3 b4 x y) := by
    unfold ChordThird.gc Z3Aff6.wF
    lib_ring
  rw [k, h]
  generalize ChordThird.gc K b1 b3 b4 x = G
  lib_ring

end Gen

section
variable (g : QP) (n : Nat) (hg : g.length = n + 1) (hg1 : coef g n = oneQ)

local notation "KR" => kRing g n hg hg1

/-- **F = s = Fx = 0 at a point of K^2 contradicts Delta /= 0.** -/
theorem tors_false (hnf : NF g) (hone : kone g ≠ []) (b0 b1 b2 b3 b4 : Kt g)
    (hD : (Tors9.deltaT KR b0 b1 b2 b3 b4).1 ≠ []) (x y : Kt g)
    (hw : Z3Aff6.wF KR b0 b1 b2 b3 b4 x y = CRing.zero KR) (hs : Tors9.sT KR x y b0 b2 = CRing.zero KR)
    (hf : Tors9.fxT KR x y b0 b1 b3 = CRing.zero KR) : False := by
  have e := Tors9.disc_tors KR x y b0 b1 b2 b3 b4
  rw [hw, hs, hf] at e
  have e2 : CRing.mul KR (castZ KR (-64)) (Tors9.deltaT KR b0 b1 b2 b3 b4) = CRing.zero KR :=
    e.trans (by lib_ring)
  exact MapsDiag.mul_nz g n hg hg1 hnf _ _ (Tors9K.castZ_nz g n hg hg1 hone (-64) (fun h => Int.noConfusion h)) hD
    (congrArg Subtype.val e2)

/-- **2 /= 0 in K.** -/
theorem two_nz (hone : kone g ≠ []) : (CRing.add KR (CRing.one KR) (CRing.one KR)).1 ≠ [] := by
  have e : CRing.add KR (CRing.one KR) (CRing.one KR) = castZ KR 2 := by
    show _ = CRing.add KR (CRing.one KR) (CRing.add KR (CRing.one KR) (CRing.zero KR))
    lib_ring
  rw [e]
  exact Tors9K.castZ_nz g n hg hg1 hone 2 (fun h => Int.noConfusion h (fun h' => Nat.noConfusion h'))

/-- **1/2 times 2 is 1 in K.** -/
theorem half_mul (hnf : NF g) (hone : kone g ≠ []) :
    CRing.mul KR ((KFD.kFD g n hg hg1 hnf hone).inv (CRing.add KR (CRing.one KR) (CRing.one KR)))
      (CRing.add KR (CRing.one KR) (CRing.one KR)) = CRing.one KR :=
  (KFD.kFD g n hg hg1 hnf hone).hi _ (CovAA.isz_f g n hg hg1 (KFD.kFD g n hg hg1 hnf hone) _ (two_nz g n hg hg1 hone))

include hg hg1 in
/-- **The non-singularity hypothesis of assoc_full for the shifted short curve.** -/
theorem hns_k (hnf : NF g) (hone : kone g ≠ []) (b0 b1 b2 b3 b4 i : Kt g)
    (hD : (Tors9.deltaT KR b0 b1 b2 b3 b4).1 ≠ []) (hi : CRing.mul KR i (CRing.add KR (CRing.one KR) (CRing.one KR)) = CRing.one KR) :
    ∀ x y : Kt g, CRing.mul KR y y = ChordThird.gc KR (CRing.add KR b1 (CRing.mul KR (CRing.mul KR b0 i) (CRing.mul KR b0 i))) (CRing.add KR b3 (CRing.add KR (CRing.mul KR (CRing.mul KR b0 i) (CRing.mul KR b2 i)) (CRing.mul KR (CRing.mul KR b0 i) (CRing.mul KR b2 i)))) (CRing.add KR b4 (CRing.mul KR (CRing.mul KR b2 i) (CRing.mul KR b2 i))) x →
      (KFD.kFD g n hg hg1 hnf hone).isz (CRing.add KR y y) = true →
      (KFD.kFD g n hg hg1 hnf hone).isz (TangentThird.dg KR (CRing.add KR b1 (CRing.mul KR (CRing.mul KR b0 i) (CRing.mul KR b0 i))) (CRing.add KR b3 (CRing.add KR (CRing.mul KR (CRing.mul KR b0 i) (CRing.mul KR b2 i)) (CRing.mul KR (CRing.mul KR b0 i) (CRing.mul KR b2 i)))) x) = false := by
  intro x y hy h2
  cases hb : (KFD.kFD g n hg hg1 hnf hone).isz (TangentThird.dg KR (CRing.add KR b1 (CRing.mul KR (CRing.mul KR b0 i) (CRing.mul KR b0 i))) (CRing.add KR b3 (CRing.add KR (CRing.mul KR (CRing.mul KR b0 i) (CRing.mul KR b2 i)) (CRing.mul KR (CRing.mul KR b0 i) (CRing.mul KR b2 i)))) x) with
  | false => rfl
  | true =>
    exfalso
    have y2 := (KFD.kFD g n hg hg1 hnf hone).hz _ h2
    have d0 := (KFD.kFD g n hg hg1 hnf hone).hz _ hb
    exact tors_false g n hg hg1 hnf hone b0 b1 b2 b3 b4 hD x _
      (w_short KR b0 b1 b2 b3 b4 i x y hy hi) (s_short KR b0 b2 i x y y2 hi) (f_short KR b0 b1 b2 b3 i x y y2 d0 hi)

include hg hg1 in
/-- **toP of a projective point of E(K) lies on the curve.** -/
theorem on_toP (hnf : NF g) (hone : kone g ≠ []) (E : WCurve) (X Y Z : Kt g) (hP : PtE g E [X.1, Y.1, Z.1]) :
    WeierBridge.OnW KR (kofIntK g n hg hg1 (LawTup9.aρ E 0)) (kofIntK g n hg hg1 (LawTup9.aρ E 1))
      (kofIntK g n hg hg1 (LawTup9.aρ E 2)) (kofIntK g n hg hg1 (LawTup9.aρ E 3)) (kofIntK g n hg hg1 (LawTup9.aρ E 4))
      (ToPG.toP KR (KFD.kFD g n hg hg1 hnf hone) X Y Z) := by
  cases hZ : Z.1 with
  | nil =>
    have z0 : Z = CRing.zero KR := Subtype.ext hZ
    rw [z0, CovP.toP_O g n hg hg1 (KFD.kFD g n hg hg1 hnf hone) X Y]
    exact True.intro
  | cons a l =>
    have hZn : Z.1 ≠ [] := by
      rw [hZ]
      exact fun h => nomatch h
    obtain ⟨x, y, hx, hy, eX, eY, h1⟩ := AffPt.aff_pt g n hg hg1 hnf E X.1 Y.1 Z.1 hP hZn
    have eXK : X = CRing.mul KR Z ⟨x, hx⟩ := Subtype.ext eX
    have eYK : Y = CRing.mul KR Z ⟨y, hy⟩ := Subtype.ext eY
    rw [CovAA.toP_aff g n hg hg1 (KFD.kFD g n hg hg1 hnf hone) X Y Z hZn, eXK, eYK,
      CovAA.div_eq g n hg hg1 (KFD.kFD g n hg hg1 hnf hone) Z ⟨x, hx⟩ hZn,
      CovAA.div_eq g n hg hg1 (KFD.kFD g n hg hg1 hnf hone) Z ⟨y, hy⟩ hZn]
    exact on_w KR _ _ _ _ _ _ _ (Z3Aff6.on_curve g n hg hg1 E ⟨x, hx⟩ ⟨y, hy⟩ h1)

include hg hg1 in
/-- **The chord-tangent law of E is associative on E(K) (the open statement AssocRed.WAssoc).** -/
theorem w_assoc (hnf : NF g) (hone : kone g ≠ []) (E : WCurve) (hd : disc E ≠ 0) :
    AssocRed.WAssoc g n hg hg1 hnf hone E := by
  intro X1 Y1 Z1 X2 Y2 Z2 X3 Y3 Z3 hP1 hP2 hP3
  exact WeierBridge.weier_assoc KR (KFD.kFD g n hg hg1 hnf hone)
    (kofIntK g n hg hg1 (LawTup9.aρ E 0)) (kofIntK g n hg hg1 (LawTup9.aρ E 1)) (kofIntK g n hg hg1 (LawTup9.aρ E 2))
    (kofIntK g n hg hg1 (LawTup9.aρ E 3)) (kofIntK g n hg hg1 (LawTup9.aρ E 4))
    ((KFD.kFD g n hg hg1 hnf hone).inv (CRing.add KR (CRing.one KR) (CRing.one KR))) (half_mul g n hg hg1 hnf hone)
    (fun P Q S hP hQ hS => ChordGroupAssocAll.assoc_full KR (KFD.kFD g n hg hg1 hnf hone) _ _ _
      (hns_k g n hg hg1 hnf hone _ _ _ _ _ _ (DiscK.delta_nz g n hg hg1 hone E hd) (half_mul g n hg hg1 hnf hone))
      P Q S hP hQ hS)
    _ _ _ (on_toP g n hg hg1 hnf hone E X1 Y1 Z1 hP1) (on_toP g n hg hg1 hnf hone E X2 Y2 Z2 hP2)
    (on_toP g n hg hg1 hnf hone E X3 Y3 Z3 hP3)

include hg hg1 in
/-- **Clause 3 of the trivial torsor in the revised form.** -/
theorem clause3_w (hnf : NF g) (hone : kone g ≠ []) (E : WCurve) (hd : disc E ≠ 0) :
    ∀ P Q R c w1 w2, PtE g E P → PtE g E Q → PtE g E R → PtX g (TrivAct.trivT E).n (TrivAct.trivT E).eqs c →
      PtX g (TrivAct.trivT E).n (TrivAct.trivT E).eqs w1 →
      AddRelK g E P Q R → MapsToR g (TrivAct.trivT E).mu (Q ++ c) w1 → MapsToR g (TrivAct.trivT E).mu (P ++ w1) w2 →
      MapsToR g (TrivAct.trivT E).mu (R ++ c) w2 :=
  AssocRed.clause3_of g n hg hg1 hnf hone E hd (w_assoc g n hg hg1 hnf hone E hd)

end

end WAssocPf

#print axioms WAssocPf.w_short
#print axioms WAssocPf.s_short
#print axioms WAssocPf.f_short
#print axioms WAssocPf.on_w
#print axioms WAssocPf.tors_false
#print axioms WAssocPf.two_nz
#print axioms WAssocPf.half_mul
#print axioms WAssocPf.hns_k
#print axioms WAssocPf.on_toP
#print axioms WAssocPf.w_assoc
#print axioms WAssocPf.clause3_w
