/-
  lang/VertexLift — Hensel lifting at a vertex of the Newton polygon (TowerExists step T3). For a reduction map
  Φ : S → F (lang/ResLiftE) onto a field F (lang/ResEuclid.FieldT) and h over S whose reduction is
      φ(h) = y^r ū,        ū(0) ≠ 0,
  the Bezout pair of lang/NewtonSplit and lang/HenselLevel0 give, for every level k, a state of the degree-preserving
  Hensel lifting (lang/HenselDegSeq.DSt) with monic first factor of degree r lifting y^r. After the rescaling of
  lang/ScaleY this is the factor of g belonging to one slope; its roots give roots of g (lang/RootScale).
    len_rep, map_Y      |0^r| = r;  φ(0^r ++ [1]) = 0^r ++ [1]
    vertex_levels       ∃ a b, DSt (h, σ a, σ b, m, H, r) at level k, for every k
  Lean 4 core plus lang/NewtonSplit and lang/HenselLevel0; proofs by hand, no axioms.
-/
import lang.NewtonSplit
import lang.HenselLevel0

namespace VertexLift

open DetChain LibRing
open Found.Mot57 (Ext)
open Found.Mot58 (addR mulR)
open Found.Mot60 (ZTest PolT)
open ResLiftE (RedMap map_sec)
open ResEuclid (FieldT)

theorem len_rep {A : Type} (x : A) : ∀ r : Nat, (List.replicate r x).length = r
  | 0 => rfl
  | r + 1 => congrArg Nat.succ (len_rep x r)

section
variable {S F : Type} (K : CRing S) (K' : CRing F) (Φ : RedMap K K') (Z : ZTest K)

theorem map_Y : ∀ r : Nat, (List.replicate r K.zero ++ [K.one]).map Φ.φ = List.replicate r K'.zero ++ [K'.one]
  | 0 => by
    show [Φ.φ K.one] = [K'.one]
    rw [Φ.map_one]
  | r + 1 => by
    show Φ.φ K.zero :: (List.replicate r K.zero ++ [K.one]).map Φ.φ = K'.zero :: (List.replicate r K'.zero ++ [K'.one])
    rw [Φ.map_zero, map_Y r]

/-- **Hensel lifting at a vertex**: φ(h) = y^r ū with ū(0) ≠ 0 gives states with first factor of degree r. -/
theorem vertex_levels (Fd : FieldT K') (h : List S) (r : Nat) (u0 : F) (u' : List F) (h0 : Fd.Z.isZ u0 = false)
    (hf : Ext K' (h.map Φ.φ) (mulR K' (List.replicate r K'.zero ++ [K'.one]) (u0 :: u'))) (k : Nat) :
    Exists fun a : List F => Exists fun b : List F =>
      Nonempty (HenselDegSeq.DSt K Z h (a.map Φ.σ) (b.map Φ.σ) Φ.m Φ.H r k) :=
  match NewtonSplit.bez_y_ext K' Fd u0 u' h0 r with
  | ⟨a, b, hB⟩ =>
    have hf' : Ext K' (h.map Φ.φ) (mulR K' ((List.replicate r K.zero ++ [K.one]).map Φ.φ)
        (((u0 :: u').map Φ.σ).map Φ.φ)) := by
      rw [map_Y K K' Φ r, map_sec K K' Φ]
      exact hf
    have hB' : Ext K' (addR K' (mulR K' a.1 ((List.replicate r K.zero ++ [K.one]).map Φ.φ))
        (mulR K' b.1 (((u0 :: u').map Φ.σ).map Φ.φ))) [K'.one] := by
      rw [map_Y K K' Φ r, map_sec K K' Φ]
      exact hB
    have st := HenselLevel0.levels K K' Φ Z h (List.replicate r K.zero) ((u0 :: u').map Φ.σ) a.1 b.1 hf' hB' k
    ⟨a.1, b.1, by rw [len_rep] at st; exact st⟩

end

end VertexLift

#print axioms VertexLift.len_rep
#print axioms VertexLift.map_Y
#print axioms VertexLift.vertex_levels
