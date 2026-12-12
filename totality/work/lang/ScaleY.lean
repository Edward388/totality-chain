/-
  lang/ScaleY — the substitution y ↦ c y on coefficient lists (TowerExists step T3, rescaling a Newton-polygon slope):
      sc c (a0, a1, a2, …) = (a0, c a1, c² a2, …),
  a ring map: it respects coefficient equality, sums and products, so a factorisation g = G1 G2 rescales to
  g(c y) = G1(c y) G2(c y). With c = ℓ^s this moves the slope s of the Newton polygon to slope 0.
    sc, coef_sc        definition; coef (sc c p) i = c^i coef p i
    sc_congr, sc_add, sc_scal
    S_add, S_mul       additive and multiplicative in polRing (found/Mot60)
    S_fac              a factorisation rescales
  Lean 4 core plus lang/NewtonSplit; proofs by hand (lib_ring), no axioms.
-/
import lang.NewtonSplit

namespace ScaleY

open DetChain LibRing
open Found.Mot57 (coef Ext)
open Found.Mot58 (addR scal mulR coef_add coef_scal)
open Found.Mot60 (ZTest PolT mk polRing mk_eq ext_mk)
open HenselDeg (mk_add mk_mul mk_scal)

/-- A Sq + (0 + Y (C (Sp Sq))) = (A + Y (C Sp)) Sq. -/
theorem alg_sc {S : Type} (P : CRing S) (A Sq Y C Sp : S) :
    P.add (P.mul A Sq) (P.add P.zero (P.mul Y (P.mul C (P.mul Sp Sq)))) = P.mul (P.add A (P.mul Y (P.mul C Sp))) Sq := by
  lib_ring

section
variable {R : Type} (K : CRing R) (c : R)

/-- the substitution y ↦ c y. -/
def sc : List R → List R
  | [] => []
  | a :: p => a :: scal K c (sc p)

theorem coef_sc : ∀ (p : List R) (i : Nat), coef K (sc K c p) i = K.mul (pw K c i) (coef K p i)
  | [], i => by
    show K.zero = K.mul (pw K c i) K.zero
    lib_ring
  | a :: _, 0 => by
    show a = K.mul K.one a
    lib_ring
  | a :: p, i + 1 => by
    show coef K (scal K c (sc K c p)) i = K.mul (K.mul (pw K c i) c) (coef K p i)
    rw [coef_scal, coef_sc p i]
    lib_ring

theorem sc_congr (p q : List R) (h : Ext K p q) : Ext K (sc K c p) (sc K c q) := fun i => by
  rw [coef_sc, coef_sc, h i]

theorem sc_add (p q : List R) : Ext K (sc K c (addR K p q)) (addR K (sc K c p) (sc K c q)) := fun i => by
  rw [coef_sc, coef_add K p q, coef_add K (sc K c p) (sc K c q), coef_sc, coef_sc]
  lib_ring

theorem sc_scal (a : R) (q : List R) : Ext K (sc K c (scal K a q)) (scal K a (sc K c q)) := fun i => by
  rw [coef_sc, coef_scal K a q, coef_scal K a (sc K c q), coef_sc]
  lib_ring

variable (Z : ZTest K)

theorem S_add (p q : List R) :
    mk K Z (sc K c (addR K p q)) = (polRing K Z).add (mk K Z (sc K c p)) (mk K Z (sc K c q)) :=
  (mk_eq K Z _ _ (sc_add K c p q)).trans (mk_add K Z _ _)

/-- **the substitution is multiplicative**. -/
theorem S_mul : ∀ p q : List R,
    mk K Z (sc K c (mulR K p q)) = (polRing K Z).mul (mk K Z (sc K c p)) (mk K Z (sc K c q))
  | [], q => by
    rw [← mk_mul]
    rfl
  | a :: p, q => by
    calc mk K Z (sc K c (mulR K (a :: p) q))
        = mk K Z (sc K c (addR K (scal K a q) (K.zero :: mulR K p q))) := rfl
      _ = mk K Z (addR K (sc K c (scal K a q)) (sc K c (K.zero :: mulR K p q))) := mk_eq K Z _ _ (sc_add K c _ _)
      _ = (polRing K Z).add (mk K Z (sc K c (scal K a q))) (mk K Z (K.zero :: scal K c (sc K c (mulR K p q)))) :=
          mk_add K Z _ _
      _ = (polRing K Z).add (mk K Z (scal K a (sc K c q)))
            ((polRing K Z).add (mk K Z [K.zero])
              ((polRing K Z).mul (mk K Z [K.zero, K.one]) (mk K Z (scal K c (sc K c (mulR K p q)))))) := by
          rw [mk_eq K Z _ _ (sc_scal K c a q), NewtonSplit.split_l K Z K.zero (scal K c (sc K c (mulR K p q)))]
      _ = (polRing K Z).add ((polRing K Z).mul (mk K Z [a]) (mk K Z (sc K c q)))
            ((polRing K Z).add (polRing K Z).zero ((polRing K Z).mul (mk K Z [K.zero, K.one])
              ((polRing K Z).mul (mk K Z [c]) ((polRing K Z).mul (mk K Z (sc K c p)) (mk K Z (sc K c q)))))) := by
          rw [mk_scal K Z a, mk_scal K Z c, S_mul p q, NewtonSplit.C_zero K Z]
      _ = (polRing K Z).mul (mk K Z (sc K c (a :: p))) (mk K Z (sc K c q)) := by
          rw [show sc K c (a :: p) = a :: scal K c (sc K c p) from rfl,
            NewtonSplit.split_l K Z a (scal K c (sc K c p)), mk_scal K Z c]
          exact alg_sc (polRing K Z) _ _ _ _ _

/-- **a factorisation rescales**: g = G1 G2 ⇒ g(c y) = G1(c y) G2(c y). -/
theorem S_fac (g G1 G2 : List R) (h : Ext K g (mulR K G1 G2)) :
    mk K Z (sc K c g) = (polRing K Z).mul (mk K Z (sc K c G1)) (mk K Z (sc K c G2)) :=
  (mk_eq K Z _ _ (sc_congr K c _ _ h)).trans (S_mul K c Z G1 G2)

end

end ScaleY

#print axioms ScaleY.alg_sc
#print axioms ScaleY.coef_sc
#print axioms ScaleY.sc_congr
#print axioms ScaleY.sc_add
#print axioms ScaleY.sc_scal
#print axioms ScaleY.S_add
#print axioms ScaleY.S_mul
#print axioms ScaleY.S_fac
