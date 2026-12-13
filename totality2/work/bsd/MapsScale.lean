/-
  bsd/MapsScale.lean — BSD goal T39F-E1c-4 (MapsTo does not depend on the representatives): if every tuple of a
  cover is bihomogeneous of some degree (d₁, d₂) in the first a variables and the rest, a cover sending the point
  (x, y) to w (stmt/bsdf/Sha.MapsTo) also sends (t·x, u·y) to w, for nonzero canonical t, u over an irreducible g.
  Values scale by s = t^d₁ u^d₂ ≠ 0 (bsd/ValScale, bsd/PowNz), nonzero vectors stay nonzero both ways
  (bsd/NzScale, [] · s = []) and PropK survives the scaling (bsd/PropScale).
    mem_map_inv, val_K, nz_back, maps_scale
  Lean 4 core plus bsd/ValScale, bsd/PropScale, bsd/NzScale, bsd/PowNz. Proofs by hand.
-/
import bsd.ValScale
import bsd.PropScale
import bsd.NzScale
import bsd.PowNz

namespace MapsScale
open LibRat Open.RQ Open.BSDF Contrib.Edward388.T39FE3 KPoly KRed KRem KRing KCRing DetChain KEval ValScale
  PropScale NzScale PowNz

theorem mem_map_inv {α β : Type} (f : α → β) (b : β) : ∀ v : List α, b ∈ v.map f → ∃ y, y ∈ v ∧ f y = b
  | [], h => nomatch h
  | x :: v, h => by
    cases h with
    | head => exact ⟨x, List.Mem.head _, rfl⟩
    | tail _ h' =>
      obtain ⟨y, hy, e⟩ := mem_map_inv f b v h'
      exact ⟨y, List.Mem.tail x hy, e⟩

section
variable (g : QP) (n : Nat) (hg : g.length = n + 1) (hg1 : coef g n = oneQ)

include hg hg1 in
/-- Values of a tuple at canonical points are canonical. -/
theorem val_K (X : List (Kt g)) : ∀ tup : List IPoly, ∀ a, a ∈ valAt g tup (X.map Subtype.val) → KElt g a
  | [], _, h => nomatch h
  | p :: tup, a, h => by
    cases h with
    | head =>
      have hk := (evalG (kRing g n hg hg1).add (kRing g n hg hg1).mul (kRing g n hg hg1).zero (kRing g n hg hg1).one
        (kofIntK g n hg hg1) p X).2
      rw [eval_val g n hg hg1 p X] at hk
      exact hk
    | tail _ h' => exact val_K X tup a h'

include hg hg1 in
theorem nz_back (s : QP) (v : List QP) (h : NzK (v.map (fun y => kmul g y s))) : NzK v := by
  obtain ⟨b, hb, hne⟩ := h
  obtain ⟨y, hy, e⟩ := mem_map_inv (fun y => kmul g y s) b v hb
  refine ⟨y, hy, fun hz => hne ?_⟩
  rw [← e]
  show kmul g y s = []
  rw [hz]
  exact nil_kmul g n hg hg1 s

include hg hg1 in
/-- **A cover of bihomogeneous tuples maps every representative of the point to w.** -/
theorem maps_scale (hnf : NF g) (t u : Kt g) (htn : t.1 ≠ []) (hun : u.1 ≠ []) (a : Nat) (X1 X2 : List (Kt g))
    (h1 : X1.length = a) (cover : List (List IPoly))
    (hdeg : ∀ tup, tup ∈ cover → ∃ d1 d2 : Nat, (∀ p, p ∈ tup → BiHomog a p d1 d2) ∧
      (∀ p, p ∈ tup → ∀ m, m ∈ p → m.2.length ≤ a + X2.length))
    (w : List QP) (h : MapsTo g cover ((X1 ++ X2).map Subtype.val) w) :
    MapsTo g cover (X1.map (fun x => kmul g t.1 x.1) ++ X2.map (fun x => kmul g u.1 x.1)) w := by
  obtain ⟨hw, ⟨tup0, ht0, hnz0⟩, hall⟩ := h
  refine ⟨hw, ?_, ?_⟩
  · obtain ⟨d1, d2, hH, hl⟩ := hdeg tup0 ht0
    refine ⟨tup0, ht0, ?_⟩
    rw [valAt_bi g n hg hg1 t u a d1 d2 X1 X2 h1 tup0 hH hl]
    exact nzk_scale g n hg hg1 hnf _ (kmul_K g n hg hg1 _ _) (s_nz g n hg hg1 hnf t.1 u.1 t.2 u.2 htn hun d1 d2) _
      (val_K g n hg hg1 (X1 ++ X2) tup0) hnz0
  · intro tup ht hnz
    obtain ⟨d1, d2, hH, hl⟩ := hdeg tup ht
    rw [valAt_bi g n hg hg1 t u a d1 d2 X1 X2 h1 tup hH hl] at hnz ⊢
    exact prop_scale_l g n hg hg1 _ _ w (hall tup ht (nz_back g n hg hg1 _ _ hnz))

end

end MapsScale

#print axioms MapsScale.mem_map_inv
#print axioms MapsScale.val_K
#print axioms MapsScale.nz_back
#print axioms MapsScale.maps_scale
