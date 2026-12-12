/-
  lang/FactorRoot — roots of the Hensel factor are roots of g (TowerExists step T3 → tower). For a ring map
  φ : S → T (found/Mot55.RHom) and a state of the degree-preserving lifting at level k (lang/HenselDegSeq.DSt,
  g = G1 G2 + m^(k+1) e + H f), evaluation at s ∈ T gives
      G1(s) ≡ 0  (mod φ(m)^(k+1), φ(H))   ⇒   g(s) ≡ 0  (mod φ(m)^(k+1), φ(H)),
  so a root of the lifted first factor in any S-algebra (e.g. a level of the tower) is a root of g there.
    coef_mapH, map_addR, map_mulR      coefficients and list operations commute with φ
    EV, EV_mk, EV_add, EV_mul, EV_C    evaluation of polRing elements at s through φ
    alg_fr                             the ring identity of the conclusion
    factor_root                        the statement above
  Lean 4 core plus lang/HenselDegSeq, lang/RootScale and found/Mot55; proofs by hand (lib_ring), no axioms.
-/
import lang.HenselDegSeq
import lang.RootScale
import found.Mot55

namespace FactorRoot

open DetChain LibRing
open LibPoly (ev)
open Found.Mot55 (RHom)
open Found.Mot57 (coef Ext ext_symm ext_trans)
open Found.Mot58 (addR scal mulR coef_add coef_scal)
open Found.Mot60 (ZTest PolT mk polRing ext_mk)
open RootScale (ev_ext ev_addR ev_mulR)
open HenselDegSeq (DSt)

/-- X1 X2 + (P e + H f) with X1 = P A + H B is P (A X2 + e) + H (B X2 + f). -/
theorem alg_fr {T : Type} (L : CRing T) (X1 X2 P H A B E F : T) (h1 : X1 = L.add (L.mul P A) (L.mul H B)) :
    L.add (L.mul X1 X2) (L.add (L.mul P E) (L.mul H F))
      = L.add (L.mul P (L.add (L.mul A X2) E)) (L.mul H (L.add (L.mul B X2) F)) := by
  subst h1
  lib_ring

section
variable {S T : Type} (K : CRing S) (L : CRing T) (φ : RHom K L)

theorem coef_mapH : ∀ (l : List S) (i : Nat), coef L (l.map φ.f) i = φ.f (coef K l i)
  | [], _ => φ.zero.symm
  | _ :: _, 0 => rfl
  | _ :: l, i + 1 => coef_mapH l i

theorem map_ext (p q : List S) (h : Ext K p q) : Ext L (p.map φ.f) (q.map φ.f) := fun i => by
  rw [coef_mapH, coef_mapH, h i]

theorem map_addR (p q : List S) : Ext L ((addR K p q).map φ.f) (addR L (p.map φ.f) (q.map φ.f)) := fun i => by
  rw [coef_mapH, coef_add K p q, coef_add L (p.map φ.f) (q.map φ.f), φ.add, coef_mapH, coef_mapH]

theorem map_mulR (q : List S) : ∀ p : List S, Ext L ((mulR K p q).map φ.f) (mulR L (p.map φ.f) (q.map φ.f))
  | [] => fun _ => rfl
  | a :: p => fun i => by
    show coef L ((addR K (scal K a q) (K.zero :: mulR K p q)).map φ.f) i
      = coef L (addR L (scal L (φ.f a) (q.map φ.f)) (L.zero :: mulR L (p.map φ.f) (q.map φ.f))) i
    rw [coef_mapH, coef_add K, coef_add L, coef_scal K, coef_scal L, φ.add, φ.mul, coef_mapH]
    cases i with
    | zero =>
      show L.add _ (φ.f K.zero) = L.add _ L.zero
      rw [φ.zero]
    | succ j =>
      show L.add _ (φ.f (coef K (mulR K p q) j)) = L.add _ (coef L (mulR L (p.map φ.f) (q.map φ.f)) j)
      rw [← coef_mapH K L φ (mulR K p q) j, map_mulR q p j]

variable (Z : ZTest K) (s : T)

/-- evaluation of a polRing element at s through φ. -/
def EV (X : PolT K Z) : T := ev L (X.1.map φ.f) s

theorem EV_mk (l : List S) : EV K L φ Z s (mk K Z l) = ev L (l.map φ.f) s :=
  ev_ext L s _ _ (map_ext K L φ _ _ (ext_mk K Z l))

theorem EV_add (X Y : PolT K Z) :
    EV K L φ Z s ((polRing K Z).add X Y) = L.add (EV K L φ Z s X) (EV K L φ Z s Y) := by
  show EV K L φ Z s (mk K Z (addR K X.1 Y.1)) = _
  rw [EV_mk, ev_ext L s _ _ (map_addR K L φ X.1 Y.1), ev_addR]
  rfl

theorem EV_mul (X Y : PolT K Z) :
    EV K L φ Z s ((polRing K Z).mul X Y) = L.mul (EV K L φ Z s X) (EV K L φ Z s Y) := by
  show EV K L φ Z s (mk K Z (mulR K X.1 Y.1)) = _
  rw [EV_mk, ev_ext L s _ _ (map_mulR K L φ Y.1 X.1), ev_mulR]
  rfl

theorem EV_C (c : S) : EV K L φ Z s (mk K Z [c]) = φ.f c := by
  rw [EV_mk]
  show L.add (φ.f c) (L.mul s L.zero) = φ.f c
  lib_ring

/-- **roots of the lifted first factor are roots of g** (modulo φ(m)^(k+1), φ(H)). -/
theorem factor_root {g a b : List S} {m H : S} {r k : Nat} (St : DSt K Z g a b m H r k) (A B : T)
    (hr : ev L ((St.g1 ++ [K.one]).map φ.f) s = L.add (L.mul (φ.f (pw K m (k + 1))) A) (L.mul (φ.f H) B)) :
    Exists fun C : T => Exists fun D : T =>
      ev L (g.map φ.f) s = L.add (L.mul (φ.f (pw K m (k + 1))) C) (L.mul (φ.f H) D) :=
  ⟨L.add (L.mul A (EV K L φ Z s (mk K Z St.G2))) (EV K L φ Z s (mk K Z St.e)),
   L.add (L.mul B (EV K L φ Z s (mk K Z St.G2))) (EV K L φ Z s (mk K Z St.f)), by
    have h := congrArg (EV K L φ Z s) St.hg
    rw [EV_mk, EV_add, EV_mul, EV_add, EV_mul, EV_mul, EV_C, EV_C, EV_mk K L φ Z s (St.g1 ++ [K.one])] at h
    rw [h]
    exact alg_fr L _ _ _ _ _ _ _ _ hr⟩

end

end FactorRoot

#print axioms FactorRoot.alg_fr
#print axioms FactorRoot.coef_mapH
#print axioms FactorRoot.map_ext
#print axioms FactorRoot.map_addR
#print axioms FactorRoot.map_mulR
#print axioms FactorRoot.EV_mk
#print axioms FactorRoot.EV_add
#print axioms FactorRoot.EV_mul
#print axioms FactorRoot.EV_C
#print axioms FactorRoot.factor_root
