/-
  lang/LevelPick — the level factors G N, B N of lang/RootIdxV from the Hensel states, through a ring map (LGL
  P2d-0, T4, K7c, MG9d-3c-3h). For a state St at level k (lang/HenselDegSeq.DSt over S, g = G1 G2 + m^(k+1) e + H f)
  and a ring map φ : S → T with φ(H) = 0, write G = g1^φ ++ [1] and let B = firstN q d ++ [1] be the monic quotient of
  g^φ by G (lang/QuotTop), g^φ monic of degree d + deg G. Then at every point
      g^φ(x) = G(x) B(x) + φ(m)^(k+1) E                                                          (fac_level)
  (lang/LevelFacL.fac_map, lang/QuotTop.cof_monic_ev, lang/HqMap.pw_map), the factors have lengths deg G + 1 and
  d + 1 with top coefficient 1 (len_cap, coef_cap), and for k ≤ n the first factors of levels n and k agree modulo
  φ(m)^(k+1) at every point (compat_level, lang/LevelFac.compat_ev); a congruence modulo φ(m)^(A+B) is one modulo
  φ(m)^A (mod_low).
    len_cap, coef_cap, fac_level, compat_level, mod_low
  Lean 4 core plus lang/LevelFac, lang/LevelFacL, lang/QuotTop, lang/HqMap, lang/HenselCompat; proofs by hand
  (lib_ring), no axioms.
-/
import lang.LevelFac
import lang.LevelFacL
import lang.QuotTop
import lang.HqMap
import lang.HenselCompat
import lib.RingTac

namespace LevelPick

open DetChain LibRing
open LibPoly (ev)
open Found.Mot55 (RHom)
open Found.Mot57 (coef Ext)
open Found.Mot60 (ZTest)
open HenselDegSeq (DSt dSeq)
open MonicD (MonicD firstN)

theorem len_cap {T : Type} (c : T) : ∀ l : List T, (l ++ [c]).length = l.length + 1
  | [] => rfl
  | _ :: l => congrArg Nat.succ (len_cap c l)

theorem coef_cap {T : Type} (L : CRing T) (c : T) (l : List T) : coef L (l ++ [c]) l.length = c :=
  NormCoprime.coef_app_len L c l

/-- a congruence modulo λ^(A+B) is one modulo λ^A. -/
theorem mod_low {T : Type} (L : CRing T) (lam x y E : T) (A B : Nat) (h : y = L.add x (L.mul (pw L lam (A + B)) E)) :
    y = L.add x (L.mul (pw L lam A) (L.mul (pw L lam B) E)) := by
  rw [h, HenselCompat.pw_add L lam A B]
  lib_ring

section
variable {S T : Type} (K : CRing S) (L : CRing T) (φ : RHom K L) (Z : ZTest K)

/-- **at every point g^φ(x) = G(x) B(x) + φ(m)^(k+1) E with the monic quotient B.** -/
theorem fac_level {g a b : List S} {m H : S} {r k : Nat} (St : DSt K Z g a b m H r k) (hH : φ.f H = L.zero)
    (d : Nat) (hm : MonicD L (g.map φ.f) (d + (St.g1.map φ.f).length)) (x : T) :
    Exists fun E : T => ev L (g.map φ.f) x = L.add
      (L.mul (ev L (St.g1.map φ.f ++ [L.one]) x)
        (ev L (firstN L (MonicDiv.divM L (St.g1.map φ.f) (g.map φ.f)).1 d ++ [L.one]) x))
      (L.mul (pw L (φ.f m) (k + 1)) E) :=
  match QuotTop.cof_monic_ev L (φ.f (pw K m (k + 1))) x (St.g1.map φ.f) (St.G2.map φ.f) (St.e.map φ.f) (g.map φ.f) d hm
      (LevelFacL.fac_map K L φ Z St hH) with
  | ⟨E, hE⟩ => ⟨E, by
      rw [hE, HqMap.pw_map K L φ m (k + 1)]
      lib_ring⟩

/-- **for k ≤ n the first factors agree modulo φ(m)^(k+1) at every point.** -/
theorem compat_level {g a b : List S} {m H : S} {r : Nat} (S0 : DSt K Z g a b m H r 0) (k n : Nat) (hkn : k ≤ n)
    (x : T) :
    Exists fun E : T => ev L ((dSeq S0 n).g1.map φ.f ++ [L.one]) x
      = L.add (ev L ((dSeq S0 k).g1.map φ.f ++ [L.one]) x) (L.mul (pw L (φ.f m) (k + 1)) E) :=
  match LevelFac.compat_ev K L φ Z x S0 k n hkn with
  | ⟨E, hE⟩ => ⟨E, by
      rw [← φ.one, ← LayerRootSeq.map_app1 φ.f K.one (dSeq S0 n).g1, ← LayerRootSeq.map_app1 φ.f K.one (dSeq S0 k).g1,
        hE, HqMap.pw_map K L φ m (k + 1)]⟩

end

end LevelPick

#print axioms LevelPick.len_cap
#print axioms LevelPick.coef_cap
#print axioms LevelPick.mod_low
#print axioms LevelPick.fac_level
#print axioms LevelPick.compat_level
