/-
  lang/HenselLevel0 — the level-0 state of the degree-preserving Hensel lifting (lang/HenselDegSeq) from data over the
  residue field (TowerExists step T1, last link). For a reduction map Φ : S → F (lang/ResLiftE: section σ, kernel
  (m, H) by existence) and integer data g, G1 = g1 ++ [1], G2 over S with
      φ(g) = φ(G1) φ(G2)            and        a φ(G1) + b φ(G2) = 1          over F (coefficient lists),
  there is a state of HenselDegSeq.DSt at level 0 with Bezout pair (σ a, σ b); hence (dSeq) states at every level.
    ext_of_bez        a polRing identity a p + b q = 1 gives the coefficientwise form used by lift_bezout_ex
    kerFac            g − G1 G2 = m e + H f for some e, f
    level0            Nonempty (DSt … 0)
    levels            Nonempty (DSt … k) for every k
  Lean 4 core plus lang/ResLiftE and lang/HenselDegSeq; proofs by hand (lib_ring), no axioms.
-/
import lang.ResLiftE
import lang.HenselDegSeq

namespace HenselLevel0

open DetChain LibRing
open Found.Mot57 (coef Ext ext_symm ext_trans ext_refl)
open Found.Mot58 (addR negR scal mulR coef_add coef_neg)
open Found.Mot60 (ZTest PolT mk polRing mk_eq ext_mk mk_val)
open HenselDeg (mk_add mk_mul mk_scal ext_of_mk)
open ResLift (mk_neg)
open ResLiftE (RedMap coef_map map_mulR kerL_ex lift_bezout_ex)

/-- X − Y = Z ⇒ X = Y + Z. -/
theorem alg_sub {S : Type} (P : CRing S) (X Y W : S) (h : P.add X (P.neg Y) = W) : X = P.add Y W := by
  subst h
  lib_ring

/-- a polRing identity a p + b q = 1 as coefficient lists. -/
theorem ext_of_bez {F : Type} (K' : CRing F) (Z' : ZTest K') (a b : PolT K' Z') (p q : List F)
    (h : (polRing K' Z').add ((polRing K' Z').mul a (mk K' Z' p)) ((polRing K' Z').mul b (mk K' Z' q))
      = (polRing K' Z').one) :
    Ext K' (addR K' (mulR K' a.1 p) (mulR K' b.1 q)) [K'.one] := by
  apply ext_of_mk K' Z'
  rw [mk_add, mk_mul, mk_mul, mk_val, mk_val]
  exact h

section
variable {S F : Type} (K : CRing S) (K' : CRing F) (Φ : RedMap K K') (Z : ZTest K)

/-- **the factorisation modulo the kernel**: φ(g) = φ(G1) φ(G2) ⇒ g = G1 G2 + m e + H f. -/
theorem kerFac (g G1 G2 : List S) (hf : Ext K' (g.map Φ.φ) (mulR K' (G1.map Φ.φ) (G2.map Φ.φ))) :
    Exists fun e : List S => Exists fun f : List S =>
      mk K Z g = (polRing K Z).add ((polRing K Z).mul (mk K Z G1) (mk K Z G2))
        ((polRing K Z).add ((polRing K Z).mul (mk K Z [Φ.m]) (mk K Z e)) ((polRing K Z).mul (mk K Z [Φ.H]) (mk K Z f))) := by
  have hz : ∀ i, Φ.φ (coef K (addR K g (negR K (mulR K G1 G2))) i) = K'.zero := fun i => by
    rw [coef_add, coef_neg, Φ.map_add, Φ.map_neg, map_mulR K K' Φ G2, ← coef_map K K' Φ, hf i, K'.add_neg]
  obtain ⟨e, f, hk⟩ := kerL_ex K K' Φ _ hz
  refine ⟨e, f, alg_sub (polRing K Z) _ _ _ ?_⟩
  rw [← mk_scal, ← mk_scal, ← mk_add, ← mk_mul, ← mk_neg, ← mk_add]
  exact mk_eq K Z _ _ hk

/-- **the level-0 state** of the degree-preserving Hensel lifting. -/
theorem level0 (g g1 G2 : List S) (a b : List F)
    (hf : Ext K' (g.map Φ.φ) (mulR K' ((g1 ++ [K.one]).map Φ.φ) (G2.map Φ.φ)))
    (hB : Ext K' (addR K' (mulR K' a ((g1 ++ [K.one]).map Φ.φ)) (mulR K' b (G2.map Φ.φ))) [K'.one]) :
    Nonempty (HenselDegSeq.DSt K Z g (a.map Φ.σ) (b.map Φ.σ) Φ.m Φ.H g1.length 0) :=
  match kerFac K K' Φ Z g (g1 ++ [K.one]) G2 hf, lift_bezout_ex K K' Φ Z a b (g1 ++ [K.one]) G2 hB with
  | ⟨e, f, hg⟩, ⟨d, t, hb⟩ => ⟨{
      g1 := g1
      len := rfl
      G2 := G2
      e := e
      f := f
      d := d
      t := t
      hg := by
        have p1 : pw K Φ.m (0 + 1) = Φ.m := K.one_mul Φ.m
        rw [p1]
        exact hg
      hb := hb }⟩

/-- states at every level. -/
theorem levels (g g1 G2 : List S) (a b : List F)
    (hf : Ext K' (g.map Φ.φ) (mulR K' ((g1 ++ [K.one]).map Φ.φ) (G2.map Φ.φ)))
    (hB : Ext K' (addR K' (mulR K' a ((g1 ++ [K.one]).map Φ.φ)) (mulR K' b (G2.map Φ.φ))) [K'.one]) (k : Nat) :
    Nonempty (HenselDegSeq.DSt K Z g (a.map Φ.σ) (b.map Φ.σ) Φ.m Φ.H g1.length k) :=
  match level0 K K' Φ Z g g1 G2 a b hf hB with
  | ⟨S0⟩ => ⟨HenselDegSeq.dSeq S0 k⟩

end

end HenselLevel0

#print axioms HenselLevel0.alg_sub
#print axioms HenselLevel0.ext_of_bez
#print axioms HenselLevel0.kerFac
#print axioms HenselLevel0.level0
#print axioms HenselLevel0.levels
