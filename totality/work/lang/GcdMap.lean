/-
  lang/GcdMap — carrying divisibility and length from K[x] to T[x] along a ring map φ : K → T of fields
  (TowerExists step T4, primitive element). With K, T fields (lang/ResEuclid.FieldT, 1 ≠ 0 in T):
    map_dvd   g = d u in K[x]  ⇒  φ(g) = φ(d) φ(u) in T[x]                (lang/FactorRoot.map_mulR)
    phi_nz    isZ c = false in K  ⇒  φ(c) ≠ 0                            (φ(c⁻¹) φ(c) = 1)
    top_map   TopAt l n c  ⇒  TopAt (φ l) n (φ c)
    len_map   d trimmed and nonempty  ⇒  |trim (φ d)| = |d|                (lang/LinDiv.top_trim, PolyTop.top_unique)
  So the bound |trim φ(gcd)| ≤ 2 of lang/GcdLinT gives |gcd| ≤ 2 in K[x].
  Lean 4 core plus lang/GcdLinT and lang/FactorRoot; proofs by hand, no axioms.
-/
import lang.GcdLinT
import lang.FactorRoot

namespace GcdMap

open DetChain (CRing mul_zero)
open Found.Mot55 (RHom)
open Found.Mot57 (coef Ext ext_symm ext_trans)
open Found.Mot58 (mulR mul_congr_l mul_congr_r)
open Found.Mot60 (ZTest PolT mk polRing ext_mk mk_eq)
open ResEuclid (FieldT)
open PolyTop (TopAt top_ext top_unique)
open FactorRoot (coef_mapH map_ext map_mulR)

variable {S T : Type} (K : CRing S) (L : CRing T) (φ : RHom K L) (F : FieldT K) (FL : FieldT L)

/-- **divisibility is carried along φ**. -/
theorem map_dvd (g : List S) (d u : PolT K F.Z) (h : mk K F.Z g = (polRing K F.Z).mul d u) :
    mk L FL.Z (g.map φ.f) = (polRing L FL.Z).mul (mk L FL.Z (d.1.map φ.f)) (mk L FL.Z (u.1.map φ.f)) := by
  have hv : (mk K F.Z g).1 = (mk K F.Z (mulR K d.1 u.1)).1 := congrArg Subtype.val h
  apply mk_eq L FL.Z
  have e1 : Ext L (g.map φ.f) ((mk K F.Z g).1.map φ.f) := map_ext K L φ _ _ (ext_symm K _ _ (ext_mk K F.Z g))
  have e2 : Ext L ((mk K F.Z (mulR K d.1 u.1)).1.map φ.f) ((mulR K d.1 u.1).map φ.f) :=
    map_ext K L φ _ _ (ext_mk K F.Z _)
  have e3 : Ext L (mulR L (d.1.map φ.f) (u.1.map φ.f))
      (mulR L (mk L FL.Z (d.1.map φ.f)).1 (mk L FL.Z (u.1.map φ.f)).1) :=
    ext_trans L _ _ _ (mul_congr_l L _ _ _ (ext_symm L _ _ (ext_mk L FL.Z _)))
      (mul_congr_r L _ _ (ext_symm L _ _ (ext_mk L FL.Z _)) _)
  rw [hv] at e1
  exact ext_trans L _ _ _ e1 (ext_trans L _ _ _ e2 (ext_trans L _ _ _ (map_mulR K L φ u.1 d.1) e3))

/-- a nonzero coefficient stays nonzero. -/
theorem phi_nz (h10 : L.one = L.zero → False) (c : S) (hc : F.Z.isZ c = false) : φ.f c = L.zero → False :=
  fun h => h10 (by
    calc L.one = φ.f K.one := φ.one.symm
      _ = φ.f (K.mul (F.inv c) c) := by rw [F.inv_mul c hc]
      _ = L.mul (φ.f (F.inv c)) (φ.f c) := φ.mul _ _
      _ = L.zero := by rw [h]; exact mul_zero L _)

/-- tops are carried along φ. -/
theorem top_map (l : List S) (n : Nat) (c : S) (ht : TopAt K l n c) : TopAt L (l.map φ.f) n (φ.f c) :=
  And.intro ((coef_mapH K L φ l n).trans (congrArg φ.f ht.1))
    (fun m => (coef_mapH K L φ l (m + n + 1)).trans ((congrArg φ.f (ht.2 m)).trans φ.zero))

/-- **the length of a trimmed polynomial is kept by φ**. -/
theorem len_map (h10 : L.one = L.zero → False) (d : PolT K F.Z) (hd : d.1 = [] → False) :
    (mk L FL.Z (d.1.map φ.f)).1.length = d.1.length :=
  match LinDiv.top_trim K F d.1 d.2 hd with
  | ⟨n, c, hlen, ht, hc⟩ =>
    have hnz : φ.f c = L.zero → False := phi_nz K L φ F h10 c hc
    have ht' : TopAt L (mk L FL.Z (d.1.map φ.f)).1 n (φ.f c) :=
      top_ext L _ _ (ext_symm L _ _ (ext_mk L FL.Z _)) n (φ.f c) (top_map K L φ d.1 n c ht)
    have hne : (mk L FL.Z (d.1.map φ.f)).1 = [] → False := fun e => hnz (by
      have h1 := ht'.1
      rw [e] at h1
      exact h1.symm)
    match LinDiv.top_trim L FL (mk L FL.Z (d.1.map φ.f)).1 (mk L FL.Z (d.1.map φ.f)).2 hne with
    | ⟨n', c', hlen', ht'', hc'⟩ =>
      have e : n = n' := top_unique L _ n n' (φ.f c) c' ht' ht'' hnz (LinDiv.nz_of_false L FL h10 c' hc')
      by rw [hlen', ← e, hlen]

end GcdMap

#print axioms GcdMap.map_dvd
#print axioms GcdMap.phi_nz
#print axioms GcdMap.top_map
#print axioms GcdMap.len_map
