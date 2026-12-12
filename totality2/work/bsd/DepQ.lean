/-
  bsd/DepQ.lean — T39 (goal G289f-4h-5g2, tool): the dependency input of Rank3FinalN.rank_le3N for an image V of
  order 32 (rank 3 with E[2]) that need not be the graph of a function of the first coordinate (curves whose first
  coordinates have fewer bits than V). A map q : V → F₂³, additive on V, whose zeros in V are exactly the classes of
  E[2], makes any four elements of V dependent modulo E[2] (bsd/Dep4.dep: four vectors of F₂³ are dependent).
    t3x, sel3               xor on F₂³, selection
    q_sel                   q of a selected pair
    q_sum4                  q of a subset sum of four pairs of V is the subset sum of the q values
    dep_q                   the statement used by rank_le3N
  Lean 4 core plus bsd/DepGraph.
-/
import bsd.DepGraph

namespace DepQ
open DetChain PtClsN Rank3FinalN Dep4 StepN DepGraph

def t3x (u v : T3) : T3 := ⟨Bool.xor u.x v.x, Bool.xor u.y v.y, Bool.xor u.z v.z⟩

def sel3 (e : Bool) (u : T3) : T3 :=
  match e with
  | true => u
  | false => ⟨false, false, false⟩

theorem q_sel (ps : List Nat) (q : CL → CL → T3) (hq0 : q (zc ps) (zc ps) = ⟨false, false, false⟩) (e : Bool)
    (β β' : CL) : q (selC ps e β) (selC ps e β') = sel3 e (q β β') := by
  cases e with
  | true => rfl
  | false => exact hq0

theorem comb_sel (e1 e2 e3 e4 : Bool) (u1 u2 u3 u4 : T3) :
    t3x (t3x (sel3 e1 u1) (sel3 e2 u2)) (t3x (sel3 e3 u3) (sel3 e4 u4)) =
      ⟨comb ⟨e1, e2, e3, e4⟩ u1.x u2.x u3.x u4.x, comb ⟨e1, e2, e3, e4⟩ u1.y u2.y u3.y u4.y,
        comb ⟨e1, e2, e3, e4⟩ u1.z u2.z u3.z u4.z⟩ := by
  cases e1 <;> cases e2 <;> cases e3 <;> cases e4 <;> rfl

theorem q_sum4 (ps : List Nat) (inV : CL → CL → Bool) (hz : inV (zc ps) (zc ps) = true)
    (hcl : ∀ β β' γ γ' : CL, inV β β' = true → inV γ γ' = true → inV (cxor β γ) (cxor β' γ') = true)
    (q : CL → CL → T3) (hq0 : q (zc ps) (zc ps) = ⟨false, false, false⟩)
    (hlin : ∀ β β' γ γ' : CL, inV β β' = true → inV γ γ' = true →
      q (cxor β γ) (cxor β' γ') = t3x (q β β') (q γ γ'))
    (c : E4) (β1 β2 β3 β4 β1' β2' β3' β4' : CL) (h1 : inV β1 β1' = true) (h2 : inV β2 β2' = true)
    (h3 : inV β3 β3' = true) (h4 : inV β4 β4' = true) :
    q (sum4C ps c β1 β2 β3 β4) (sum4C ps c β1' β2' β3' β4') =
      ⟨comb c (q β1 β1').x (q β2 β2').x (q β3 β3').x (q β4 β4').x,
        comb c (q β1 β1').y (q β2 β2').y (q β3 β3').y (q β4 β4').y,
        comb c (q β1 β1').z (q β2 β2').z (q β3 β3').z (q β4 β4').z⟩ := by
  have s1 := sel_inV ps inV hz c.e1 _ _ h1
  have s2 := sel_inV ps inV hz c.e2 _ _ h2
  have s3 := sel_inV ps inV hz c.e3 _ _ h3
  have s4 := sel_inV ps inV hz c.e4 _ _ h4
  have e : q (sum4C ps c β1 β2 β3 β4) (sum4C ps c β1' β2' β3' β4') =
      t3x (t3x (q (selC ps c.e1 β1) (selC ps c.e1 β1')) (q (selC ps c.e2 β2) (selC ps c.e2 β2')))
        (t3x (q (selC ps c.e3 β3) (selC ps c.e3 β3')) (q (selC ps c.e4 β4) (selC ps c.e4 β4'))) := by
    show q (cxor (cxor (selC ps c.e1 β1) (selC ps c.e2 β2)) (cxor (selC ps c.e3 β3) (selC ps c.e4 β4)))
      (cxor (cxor (selC ps c.e1 β1') (selC ps c.e2 β2')) (cxor (selC ps c.e3 β3') (selC ps c.e4 β4'))) = _
    rw [hlin _ _ _ _ (hcl _ _ _ _ s1 s2) (hcl _ _ _ _ s3 s4), hlin _ _ _ _ s1 s2, hlin _ _ _ _ s3 s4]
  rw [e, q_sel ps q hq0, q_sel ps q hq0, q_sel ps q hq0, q_sel ps q hq0]
  cases c with
  | mk e1 e2 e3 e4 => exact comb_sel e1 e2 e3 e4 _ _ _ _

/-- **The dependency input of rank_le3N from an additive q : V → F₂³ with kernel E[2].** -/
theorem dep_q (ps : List Nat) (n : LibRat.Q) (D : TorData n ps) (inV : CL → CL → Bool)
    (hz : inV (zc ps) (zc ps) = true)
    (hcl : ∀ β β' γ γ' : CL, inV β β' = true → inV γ γ' = true → inV (cxor β γ) (cxor β' γ') = true)
    (q : CL → CL → T3) (hq0 : q (zc ps) (zc ps) = ⟨false, false, false⟩)
    (hlin : ∀ β β' γ γ' : CL, inV β β' = true → inV γ γ' = true →
      q (cxor β γ) (cxor β' γ') = t3x (q β β') (q γ γ'))
    (hker : ∀ β β' : CL, inV β β' = true → q β β' = ⟨false, false, false⟩ →
      ∃ s t : Bool, β = tcA ps D s t ∧ β' = tcB ps D s t)
    (β1 β2 β3 β4 β1' β2' β3' β4' : CL) (h1 : inV β1 β1' = true) (h2 : inV β2 β2' = true)
    (h3 : inV β3 β3' = true) (h4 : inV β4 β4' = true) :
    ∃ c : E4, nz c = true ∧ ∃ s t : Bool,
      sum4C ps c β1 β2 β3 β4 = tcA ps D s t ∧ sum4C ps c β1' β2' β3' β4' = tcB ps D s t := by
  obtain ⟨c, hg⟩ := dep (q β1 β1') (q β2 β2') (q β3 β3') (q β4 β4')
  have h123 := and_left hg
  have hzz := not_true (and_right hg)
  have h12 := and_left h123
  have hy := not_true (and_right h123)
  have hn := and_left h12
  have hx := not_true (and_right h12)
  have hs : inV (sum4C ps c β1 β2 β3 β4) (sum4C ps c β1' β2' β3' β4') = true :=
    hcl _ _ _ _ (hcl _ _ _ _ (sel_inV ps inV hz _ _ _ h1) (sel_inV ps inV hz _ _ _ h2))
      (hcl _ _ _ _ (sel_inV ps inV hz _ _ _ h3) (sel_inV ps inV hz _ _ _ h4))
  have hq := q_sum4 ps inV hz hcl q hq0 hlin c β1 β2 β3 β4 β1' β2' β3' β4' h1 h2 h3 h4
  rw [hx, hy, hzz] at hq
  obtain ⟨s, t, ea, eb⟩ := hker _ _ hs hq
  exact ⟨c, hn, s, t, ea, eb⟩

end DepQ

#print axioms DepQ.q_sel
#print axioms DepQ.comb_sel
#print axioms DepQ.q_sum4
#print axioms DepQ.dep_q
