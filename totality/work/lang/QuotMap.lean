/-
  lang/QuotMap — a ring map φ : K → L induces maps of polynomial rings and of quotients (Trager norms, LGL
  P2d-0, T4). For G = h ++ [1] monic of degree m and G' = φ(h) ++ [1]:
      polMapH φ : K[y] → L[y]   (coefficientwise),   φ(G) = G',
      quotMapH φ : K[y]/(G) → L[y]/(G'),   class of x ↦ class of φ(x),
  and the quotient map respects the coordinates and the root: coord'_i(ψ a) = φ(coord_i a), ψ(θ) = θ'.
    polMapH, pm_G, cg_map, quotMapH, psi_qred, coord_psi, psi_theta
  Lean 4 core plus lang/PolCoord; proofs by hand, no axioms.
-/
import lang.PolCoord

namespace QuotMap

open DetChain
open DetN (len_map')
open Found.Mot55 (RHom)
open Found.Mot57 (coef Ext ext_trans ext_symm)
open Found.Mot58 (negR coef_neg add_congr mul_congr_l mul_congr_r)
open Found.Mot60 (ZTest PolT mk polRing mk_eq mk_val ext_mk)
open FactorRoot (coef_mapH map_ext map_addR map_mulR)
open PolQuot (Cg cg_symm cg_trans cg_add cg_mul cg_refl len_trim)
open PolQuotZ (QT qRing qred qred_eq red red_cg red_short Gm)
open AdjRootZ (iota theta qred_add)
open MulMat (coord short)

variable {S T : Type} (K : CRing S) (Z : ZTest K) (L : CRing T) (ZL : ZTest L) (φ : RHom K L)

/-- **φ on polynomials**, coefficientwise. -/
def polMapH : RHom (polRing K Z) (polRing L ZL) where
  f p := mk L ZL (p.1.map φ.f)
  add p q := mk_eq L ZL _ _
    (ext_trans _ _ _ _ (map_ext K L φ _ _ (ext_mk K Z _))
      (ext_trans _ _ _ _ (map_addR K L φ p.1 q.1)
        (add_congr _ _ _ _ _ (ext_symm _ _ _ (ext_mk _ ZL _)) (ext_symm _ _ _ (ext_mk _ ZL _)))))
  mul p q := mk_eq L ZL _ _
    (ext_trans _ _ _ _ (map_ext K L φ _ _ (ext_mk K Z _))
      (ext_trans _ _ _ _ (map_mulR K L φ q.1 p.1)
        (ext_trans _ _ _ _ (mul_congr_l _ _ _ _ (ext_symm _ _ _ (ext_mk _ ZL _)))
          (mul_congr_r _ _ _ (ext_symm _ _ _ (ext_mk _ ZL _)) _))))
  neg p := mk_eq L ZL _ _ (fun i => by
    show coef L ((mk K Z (negR K p.1)).1.map φ.f) i = coef L (negR L (mk L ZL (p.1.map φ.f)).1) i
    rw [coef_mapH K L φ, ext_mk K Z _ i, coef_neg K p.1 i, φ.neg, coef_neg L, ext_mk L ZL _ i, coef_mapH K L φ])
  zero := rfl
  one := mk_eq L ZL _ _ (fun i => by
    show coef L ((mk K Z [K.one]).1.map φ.f) i = coef L [L.one] i
    rw [coef_mapH K L φ, ext_mk K Z _ i]
    cases i with
    | zero => exact φ.one
    | succ _ => exact φ.zero)

theorem map_G : ∀ h : List S, (h ++ [K.one]).map φ.f = h.map φ.f ++ [L.one]
  | [] => congrArg (fun u => [u]) φ.one
  | a :: t => congrArg (List.cons (φ.f a)) (map_G t)

/-- φ(G) = G'. -/
theorem pm_G (h : List S) : (polMapH K Z L ZL φ).f (Gm K Z h) = Gm L ZL (h.map φ.f) := by
  show mk L ZL ((mk K Z (h ++ [K.one])).1.map φ.f) = mk L ZL (h.map φ.f ++ [L.one])
  rw [← map_G K L φ h]
  exact mk_eq L ZL _ _ (map_ext K L φ _ _ (ext_mk K Z _))

theorem cg_map (h : List S) (x y : PolT K Z) (hc : Cg (polRing K Z) (Gm K Z h) x y) :
    Cg (polRing L ZL) (Gm L ZL (h.map φ.f)) ((polMapH K Z L ZL φ).f x) ((polMapH K Z L ZL φ).f y) := by
  cases hc with
  | intro s hs =>
    refine ⟨(polMapH K Z L ZL φ).f s, ?_⟩
    rw [hs, (polMapH K Z L ZL φ).add, (polMapH K Z L ZL φ).mul, pm_G]

variable (h : List S)

/-- **φ on quotients**: the class of x goes to the class of φ(x). -/
def psi (a : QT K Z h) : QT L ZL (h.map φ.f) := qred L ZL (h.map φ.f) ((polMapH K Z L ZL φ).f a.1)

theorem psi_qred (x : PolT K Z) :
    psi K Z L ZL φ h (qred K Z h x) = qred L ZL (h.map φ.f) ((polMapH K Z L ZL φ).f x) :=
  qred_eq L ZL (h.map φ.f) _ _ (cg_map K Z L ZL φ h _ _ (red_cg K Z h x))

def quotMapH : RHom (qRing K Z h) (qRing L ZL (h.map φ.f)) where
  f := psi K Z L ZL φ h
  add a b := (psi_qred K Z L ZL φ h _).trans ((congrArg (qred L ZL (h.map φ.f)) ((polMapH K Z L ZL φ).add a.1 b.1)).trans
    (qred_add L ZL (h.map φ.f) _ _))
  mul a b := (psi_qred K Z L ZL φ h _).trans ((congrArg (qred L ZL (h.map φ.f)) ((polMapH K Z L ZL φ).mul a.1 b.1)).trans
    (AdjRootZ.qred_mul L ZL (h.map φ.f) _ _))
  neg a := (psi_qred K Z L ZL φ h _).trans ((congrArg (qred L ZL (h.map φ.f)) ((polMapH K Z L ZL φ).neg a.1)).trans
    (AdjRootZ.qred_neg L ZL (h.map φ.f) _))
  zero := (psi_qred K Z L ZL φ h _).trans (congrArg (qred L ZL (h.map φ.f)) (polMapH K Z L ZL φ).zero)
  one := (psi_qred K Z L ZL φ h _).trans (congrArg (qred L ZL (h.map φ.f)) (polMapH K Z L ZL φ).one)

/-- **coord'_i(ψ a) = φ(coord_i a).** -/
theorem coord_psi (i : Nat) (a : QT K Z h) :
    coord L ZL (h.map φ.f) i (psi K Z L ZL φ h a) = φ.f (coord K Z h i a) := by
  have hs : ((polMapH K Z L ZL φ).f a.1).1.length ≤ (h.map φ.f).length :=
    Nat.le_trans (len_trim ZL.isZ _) (Nat.le_trans (Nat.le_of_eq (len_map' φ.f a.1.1))
      (Nat.le_trans (short K Z h a) (Nat.le_of_eq (len_map' φ.f h).symm)))
  show coef L (red L ZL (h.map φ.f) ((polMapH K Z L ZL φ).f a.1)).1 i = _
  rw [red_short L ZL (h.map φ.f) _ hs]
  show coef L (mk L ZL (a.1.1.map φ.f)).1 i = _
  rw [ext_mk L ZL _ i, coef_mapH K L φ]
  rfl

/-- **ψ(θ) = θ'.** -/
theorem psi_theta : psi K Z L ZL φ h (theta K Z h) = theta L ZL (h.map φ.f) := by
  show psi K Z L ZL φ h (qred K Z h (mk K Z [K.zero, K.one])) = qred L ZL (h.map φ.f) (mk L ZL [L.zero, L.one])
  rw [psi_qred]
  show qred L ZL (h.map φ.f) (mk L ZL ((mk K Z [K.zero, K.one]).1.map φ.f)) = _
  exact congrArg (qred L ZL (h.map φ.f)) (mk_eq L ZL _ _ (fun i => by
    rw [coef_mapH K L φ, ext_mk K Z _ i]
    match i with
    | 0 => exact φ.zero
    | 1 => exact φ.one
    | _ + 2 => exact φ.zero))

end QuotMap

#print axioms QuotMap.polMapH
#print axioms QuotMap.map_G
#print axioms QuotMap.pm_G
#print axioms QuotMap.cg_map
#print axioms QuotMap.psi_qred
#print axioms QuotMap.quotMapH
#print axioms QuotMap.coord_psi
#print axioms QuotMap.psi_theta
