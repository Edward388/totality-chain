/-
  lang/PolCoord — K0[x] as a coordinate system over S[x] (Trager norms, LGL P2d-0, T4). For a ring S with a zero
  test, G = h ++ [1] monic of degree m = h.length and K0 = S[y]/(G) with θ the class of y (lang/PolQuotZ,
  lang/AdjRootZ), the polynomial ring K0[x] (any zero test on K0) is a coordinate system of rank m over S[x]
  (lang/NormAbs): ι maps coefficients through S → K0, the element is the constant θ, and coord_i takes the i-th
  coordinate (lang/MulMat.coord) of every coefficient. Hence the Trager norm N(g) ∈ S[x] of g ∈ K0[x] is
  multiplicative, g divides ι(N(g)) in K0[x], and N(ι c) = c^m (lang/NormAbs).
    coef_mapf, liftH                       ι : S[x] → K0[x] as a ring map
    coordP, coef_coordP, ml_scal           coordinates of polynomials; coordP(ι(c) w) = c · coordP w
    ssum_congr, coef_ssum, ext_pol         Σ ι(f_s) θ^s computed coefficientwise
    polCS                                  the coordinate system
    pw_ext, mk_uv, coordP_pw               coord_i(θ^j) = δ_ij for j < m
    norm_mul_p, norm_dvd_p, norm_scalar_p  the three norm laws for K0[x]
  Lean 4 core plus lang/NormAbs and lang/FactorRoot; proofs by hand, no axioms.
-/
import lang.NormAbs
import lang.FactorRoot

namespace PolCoord

open DetChain
open DetN (shc)
open Found.Mot55 (RHom)
open Found.Mot57 (coef Ext ext_refl ext_symm ext_trans trim_nil)
open Found.Mot58 (addR negR scal mulR coef_add coef_neg coef_scal add_congr mul_congr_l mul_congr_r)
open Found.Mot60 (ZTest PolT mk polRing mk_eq mk_val ext_mk)
open FactorRoot (coef_mapH map_ext map_addR map_mulR)
open PolQuotZ (QT qRing)
open AdjRootZ (iota theta)
open MulMat (coord coord_add coord_scal coord_zero)
open DetMulN (uv)

variable {R : Type} (K : CRing R) (Z : ZTest K) (h : List R) (Zq : ZTest (qRing K Z h))

/-- coefficients of a mapped list, for a map sending zero to zero. -/
theorem coef_mapf {T U : Type} (L : CRing T) (M : CRing U) (f : T → U) (f0 : f L.zero = M.zero) :
    ∀ (l : List T) (i : Nat), coef M (l.map f) i = f (coef L l i)
  | [], _ => f0.symm
  | _ :: _, 0 => rfl
  | _ :: l, i + 1 => coef_mapf L M f f0 l i

/-- equality of trimmed polynomials from equal coefficients. -/
theorem ext_pol {T : Type} (L : CRing T) (ZL : ZTest L) (x y : PolT L ZL) (e : Ext L x.1 y.1) : x = y :=
  (mk_val L ZL x).symm.trans ((mk_eq L ZL _ _ e).trans (mk_val L ZL y))

/-- **ι : S[x] → K0[x]**, coefficientwise. -/
def liftH : RHom (polRing K Z) (polRing (qRing K Z h) Zq) where
  f p := mk (qRing K Z h) Zq (p.1.map (iota K Z h).f)
  add p q := mk_eq (qRing K Z h) Zq _ _
    (ext_trans _ _ _ _ (map_ext K (qRing K Z h) (iota K Z h) _ _ (ext_mk K Z _))
      (ext_trans _ _ _ _ (map_addR K (qRing K Z h) (iota K Z h) p.1 q.1)
        (add_congr _ _ _ _ _ (ext_symm _ _ _ (ext_mk _ Zq _)) (ext_symm _ _ _ (ext_mk _ Zq _)))))
  mul p q := mk_eq (qRing K Z h) Zq _ _
    (ext_trans _ _ _ _ (map_ext K (qRing K Z h) (iota K Z h) _ _ (ext_mk K Z _))
      (ext_trans _ _ _ _ (map_mulR K (qRing K Z h) (iota K Z h) q.1 p.1)
        (ext_trans _ _ _ _ (mul_congr_l _ _ _ _ (ext_symm _ _ _ (ext_mk _ Zq _)))
          (mul_congr_r _ _ _ (ext_symm _ _ _ (ext_mk _ Zq _)) _))))
  neg p := mk_eq (qRing K Z h) Zq _ _ (fun i => by
    show coef (qRing K Z h) ((mk K Z (negR K p.1)).1.map (iota K Z h).f) i
      = coef (qRing K Z h) (negR (qRing K Z h) (mk (qRing K Z h) Zq (p.1.map (iota K Z h).f)).1) i
    rw [coef_mapH K (qRing K Z h) (iota K Z h), ext_mk K Z _ i, coef_neg K p.1 i, (iota K Z h).neg,
      coef_neg (qRing K Z h), ext_mk (qRing K Z h) Zq _ i, coef_mapH K (qRing K Z h) (iota K Z h)])
  zero := rfl
  one := mk_eq (qRing K Z h) Zq _ _ (fun i => by
    show coef (qRing K Z h) ((mk K Z [K.one]).1.map (iota K Z h).f) i = coef (qRing K Z h) [(qRing K Z h).one] i
    rw [coef_mapH K (qRing K Z h) (iota K Z h), ext_mk K Z _ i]
    cases i with
    | zero => exact (iota K Z h).one
    | succ _ => exact (iota K Z h).zero)

/-- the i-th coordinate of a polynomial over K0, coefficientwise. -/
def coordP (i : Nat) (g : PolT (qRing K Z h) Zq) : PolT K Z := mk K Z (g.1.map (coord K Z h i))

theorem coef_coordP (i : Nat) (g : PolT (qRing K Z h) Zq) (j : Nat) :
    coef K (coordP K Z h Zq i g).1 j = coord K Z h i (coef (qRing K Z h) g.1 j) :=
  (ext_mk K Z _ j).trans (coef_mapf (qRing K Z h) K (coord K Z h i) (coord_zero K Z h i) g.1 j)

theorem ml_scal (i : Nat) (q : List (QT K Z h)) : ∀ p : List R,
    Ext K ((mulR (qRing K Z h) (p.map (iota K Z h).f) q).map (coord K Z h i)) (mulR K p (q.map (coord K Z h i)))
  | [] => fun _ => rfl
  | a :: p => fun j => by
    show coef K ((addR (qRing K Z h) (scal (qRing K Z h) ((iota K Z h).f a) q)
        ((qRing K Z h).zero :: mulR (qRing K Z h) (p.map (iota K Z h).f) q)).map (coord K Z h i)) j
      = coef K (addR K (scal K a (q.map (coord K Z h i))) (K.zero :: mulR K p (q.map (coord K Z h i)))) j
    rw [coef_mapf (qRing K Z h) K (coord K Z h i) (coord_zero K Z h i), coef_add, coef_add, coef_scal, coef_scal,
      coord_add, coord_scal, coef_mapf (qRing K Z h) K (coord K Z h i) (coord_zero K Z h i)]
    cases j with
    | zero =>
      show K.add _ (coord K Z h i (qRing K Z h).zero) = K.add _ K.zero
      rw [coord_zero]
    | succ j =>
      show K.add _ (coord K Z h i (coef (qRing K Z h) (mulR (qRing K Z h) (p.map (iota K Z h).f) q) j))
        = K.add _ (coef K (mulR K p (q.map (coord K Z h i))) j)
      rw [← ml_scal i q p j, coef_mapf (qRing K Z h) K (coord K Z h i) (coord_zero K Z h i)]

theorem ssum_congr : ∀ (t : Nat) (f g : Nat → R),
    (∀ s, f s = g s) → MulMat.Ssum K Z h t f = MulMat.Ssum K Z h t g
  | 0, _, _, _ => rfl
  | t + 1, f, g, hfg => by
    show (qRing K Z h).add ((iota K Z h).f (f 0)) ((qRing K Z h).mul (theta K Z h) (MulMat.Ssum K Z h t (shc f)))
      = (qRing K Z h).add ((iota K Z h).f (g 0)) ((qRing K Z h).mul (theta K Z h) (MulMat.Ssum K Z h t (shc g)))
    rw [hfg 0, ssum_congr t (shc f) (shc g) (fun s => hfg (s + 1))]

/-- the constant θ in K0[x]. -/
def thetaP : PolT (qRing K Z h) Zq := mk (qRing K Z h) Zq [theta K Z h]

theorem coef_thetaP_mul (X : PolT (qRing K Z h) Zq) (j : Nat) :
    coef (qRing K Z h) ((polRing (qRing K Z h) Zq).mul (thetaP K Z h Zq) X).1 j
      = (qRing K Z h).mul (theta K Z h) (coef (qRing K Z h) X.1 j) := by
  show coef (qRing K Z h) (mk (qRing K Z h) Zq (mulR (qRing K Z h) (mk (qRing K Z h) Zq [theta K Z h]).1 X.1)).1 j = _
  rw [ext_mk (qRing K Z h) Zq _ j, mul_congr_l (qRing K Z h) X.1 _ _ (ext_mk (qRing K Z h) Zq _) j]
  show coef (qRing K Z h) (addR (qRing K Z h) (scal (qRing K Z h) (theta K Z h) X.1)
    [(qRing K Z h).zero]) j = _
  rw [coef_add, coef_scal]
  have z : coef (qRing K Z h) [(qRing K Z h).zero] j = (qRing K Z h).zero := by
    cases j with
    | zero => rfl
    | succ _ => rfl
  rw [z, (qRing K Z h).add_comm, (qRing K Z h).zero_add]

theorem coef_ssum (j : Nat) : ∀ (t : Nat) (f : Nat → PolT K Z),
    coef (qRing K Z h) (NormAbs.Ssum (polRing (qRing K Z h) Zq) (liftH K Z h Zq).f (thetaP K Z h Zq) t f).1 j
      = MulMat.Ssum K Z h t (fun s => coef K (f s).1 j)
  | 0, _ => rfl
  | t + 1, f => by
    show coef (qRing K Z h) (mk (qRing K Z h) Zq (addR (qRing K Z h) ((liftH K Z h Zq).f (f 0)).1
        ((polRing (qRing K Z h) Zq).mul (thetaP K Z h Zq)
          (NormAbs.Ssum (polRing (qRing K Z h) Zq) (liftH K Z h Zq).f (thetaP K Z h Zq) t (shc f))).1)).1 j
      = (qRing K Z h).add ((iota K Z h).f (coef K (f 0).1 j))
          ((qRing K Z h).mul (theta K Z h) (MulMat.Ssum K Z h t (shc (fun s => coef K (f s).1 j))))
    rw [ext_mk (qRing K Z h) Zq _ j, coef_add, coef_thetaP_mul, coef_ssum j t (shc f)]
    show (qRing K Z h).add (coef (qRing K Z h) (mk (qRing K Z h) Zq ((f 0).1.map (iota K Z h).f)).1 j) _ = _
    rw [ext_mk (qRing K Z h) Zq _ j, coef_mapH K (qRing K Z h) (iota K Z h)]
    rfl

/-- **K0[x] is a coordinate system of rank m over S[x].** -/
def polCS : NormAbs.CoordSys (polRing K Z) (polRing (qRing K Z h) Zq) where
  ι := liftH K Z h Zq
  θ := thetaP K Z h Zq
  m := h.length
  coord := coordP K Z h Zq
  c_add i a b := ext_pol K Z _ _ (fun j => by
    show coef K (coordP K Z h Zq i (mk (qRing K Z h) Zq (addR (qRing K Z h) a.1 b.1))).1 j
      = coef K (mk K Z (addR K (coordP K Z h Zq i a).1 (coordP K Z h Zq i b).1)).1 j
    rw [coef_coordP, ext_mk (qRing K Z h) Zq _ j, coef_add, coord_add, ext_mk K Z _ j, coef_add,
      coef_coordP, coef_coordP])
  c_scal i c w := ext_pol K Z _ _ (fun j => by
    show coef K (coordP K Z h Zq i (mk (qRing K Z h) Zq (mulR (qRing K Z h)
        (mk (qRing K Z h) Zq (c.1.map (iota K Z h).f)).1 w.1))).1 j
      = coef K (mk K Z (mulR K c.1 (mk K Z (w.1.map (coord K Z h i))).1)).1 j
    rw [coef_coordP, ext_mk (qRing K Z h) Zq _ j,
      mul_congr_l (qRing K Z h) w.1 _ _ (ext_mk (qRing K Z h) Zq _) j,
      ← coef_mapf (qRing K Z h) K (coord K Z h i) (coord_zero K Z h i), ml_scal K Z h i w.1 c.1 j,
      ext_mk K Z _ j, mul_congr_r K _ _ (ext_mk K Z (w.1.map (coord K Z h i))) c.1 j])
  expand z := ext_pol (qRing K Z h) Zq _ _ (fun j => by
    rw [coef_ssum, ssum_congr K Z h h.length _
      (fun s => coord K Z h s (coef (qRing K Z h) z.1 j)) (fun s => coef_coordP K Z h Zq s z j)]
    exact MulMat.expand K Z h (coef (qRing K Z h) z.1 j))

theorem pw_ext : ∀ j : Nat,
    Ext (qRing K Z h) (NormDvd.pw (polRing (qRing K Z h) Zq) (thetaP K Z h Zq) j).1 [MulMat.pwQ K Z h j]
  | 0 => ext_mk (qRing K Z h) Zq _
  | j + 1 => fun i => by
    have e : NormDvd.pw (polRing (qRing K Z h) Zq) (thetaP K Z h Zq) (j + 1)
        = (polRing (qRing K Z h) Zq).mul (thetaP K Z h Zq) (NormDvd.pw (polRing (qRing K Z h) Zq) (thetaP K Z h Zq) j) :=
      (polRing (qRing K Z h) Zq).mul_comm _ _
    rw [e, coef_thetaP_mul, pw_ext j i]
    cases i with
    | zero => exact (qRing K Z h).mul_comm (theta K Z h) (MulMat.pwQ K Z h j)
    | succ _ => exact mul_zero (qRing K Z h) (theta K Z h)

theorem mk_zero1 : mk K Z [K.zero] = (polRing K Z).zero :=
  Subtype.ext (trim_nil K Z.isZ Z.zero [K.zero] (fun i => match i with
    | 0 => rfl
    | _ + 1 => rfl))

theorem mk_uv : ∀ j i : Nat, mk K Z [uv K j i] = uv (polRing K Z) j i
  | 0, 0 => rfl
  | 0, _ + 1 => mk_zero1 K Z
  | _ + 1, 0 => mk_zero1 K Z
  | j + 1, i + 1 => mk_uv j i

/-- **coord_i(θ^j) = δ_ij** for j < m. -/
theorem coordP_pw (i j : Nat) (hj : j < h.length) :
    coordP K Z h Zq i (NormDvd.pw (polRing (qRing K Z h) Zq) (thetaP K Z h Zq) j) = uv (polRing K Z) j i := by
  rw [← mk_uv]
  show mk K Z ((NormDvd.pw (polRing (qRing K Z h) Zq) (thetaP K Z h Zq) j).1.map (coord K Z h i)) = _
  exact mk_eq K Z _ _ (fun k => by
    rw [coef_mapf (qRing K Z h) K (coord K Z h i) (coord_zero K Z h i), pw_ext K Z h Zq j k]
    cases k with
    | zero => exact NormScalar.coord_pw K Z h i j (Nat.succ_le_of_lt hj)
    | succ _ => exact coord_zero K Z h i)

/-- **N(g1 g2) = N(g2) N(g1)** for g1, g2 ∈ K0[x]. -/
theorem norm_mul_p (g1 g2 : PolT (qRing K Z h) Zq) :
    NormAbs.normA (polCS K Z h Zq) ((polRing (qRing K Z h) Zq).mul g1 g2)
      = (polRing K Z).mul (NormAbs.normA (polCS K Z h Zq) g2) (NormAbs.normA (polCS K Z h Zq) g1) :=
  NormAbs.norm_mul (polCS K Z h Zq) g1 g2

/-- **g divides ι(N(g))** in K0[x]. -/
theorem norm_dvd_p (m' : Nat) (hm : h.length = m' + 1) (g : PolT (qRing K Z h) Zq) :
    Exists fun W : PolT (qRing K Z h) Zq =>
      (liftH K Z h Zq).f (NormAbs.normA (polCS K Z h Zq) g) = (polRing (qRing K Z h) Zq).mul g W :=
  NormAbs.norm_dvd (polCS K Z h Zq) m' hm g

/-- **N(ι c) = c^m** for c ∈ S[x]. -/
theorem norm_scalar_p (c : PolT K Z) :
    NormAbs.normA (polCS K Z h Zq) ((liftH K Z h Zq).f c) = NormScalar.powK (polRing K Z) c h.length :=
  NormAbs.norm_scalar (polCS K Z h Zq) (fun i j hj => coordP_pw K Z h Zq i j hj) c

end PolCoord

#print axioms PolCoord.coef_mapf
#print axioms PolCoord.ext_pol
#print axioms PolCoord.liftH
#print axioms PolCoord.coef_coordP
#print axioms PolCoord.ml_scal
#print axioms PolCoord.ssum_congr
#print axioms PolCoord.coef_thetaP_mul
#print axioms PolCoord.coef_ssum
#print axioms PolCoord.polCS
#print axioms PolCoord.pw_ext
#print axioms PolCoord.mk_zero1
#print axioms PolCoord.mk_uv
#print axioms PolCoord.coordP_pw
#print axioms PolCoord.norm_mul_p
#print axioms PolCoord.norm_dvd_p
#print axioms PolCoord.norm_scalar_p
