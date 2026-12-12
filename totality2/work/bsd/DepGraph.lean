/-
  bsd/DepGraph.lean — T39 (goal G289f-4h-5e2, tool): the dependency input of Rank3FinalN.rank_le3N for a set V of
  classes over four primes that is closed under ⊕ and is the graph of a function (the second coordinate is determined
  by the first), when the classes of E[2] have first coordinates (1, 0000) and (0, 1111) (2 ∣ n, ps the primes of n).
    toC, len4', shape, ps4, sum4C_toC   list classes ↔ B5 (bsd/B5), four-element lists
    dep1                      any four first coordinates have a nonempty subset sum (s, t, t, t, t) (bsd/Dep4.dep_B5)
    wf_sel, wf_sum4, sel_inV   well-formedness and V-membership of subset sums
    dep_graph                  the statement used by rank_le3N
  Lean 4 core plus bsd/Rank3FinalN, bsd/Dep4.
-/
import bsd.Rank3FinalN
import bsd.Dep4

namespace DepGraph
open DetChain B5S PtClsN Rank3FinalN Dep4 StepN

def toC (β : B5) : CL := ⟨β.s, [β.a, β.b, β.c, β.d]⟩

theorem len4' : ∀ b : List Bool, b.length = 4 → ∃ b0 b1 b2 b3 : Bool, b = [b0, b1, b2, b3]
  | [b0, b1, b2, b3], _ => ⟨b0, b1, b2, b3, rfl⟩
  | [], h => Nat.noConfusion h
  | [_], h => Nat.noConfusion (Nat.succ.inj h)
  | [_, _], h => Nat.noConfusion (Nat.succ.inj (Nat.succ.inj h))
  | [_, _, _], h => Nat.noConfusion (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj h)))
  | _ :: _ :: _ :: _ :: _ :: _, h => Nat.noConfusion (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj h))))

theorem shape (ps : List Nat) (hl : ps.length = 4) (β : CL) (w : WF ps β) : ∃ B : B5, β = toC B := by
  cases β with
  | mk s b =>
    obtain ⟨b0, b1, b2, b3, e⟩ := len4' b (w.trans hl)
    subst e
    exact ⟨⟨s, b0, b1, b2, b3⟩, rfl⟩

theorem ps4 : ∀ ps : List Nat, ps.length = 4 → ∃ a b c d : Nat, ps = [a, b, c, d]
  | [a, b, c, d], _ => ⟨a, b, c, d, rfl⟩
  | [], h => Nat.noConfusion h
  | [_], h => Nat.noConfusion (Nat.succ.inj h)
  | [_, _], h => Nat.noConfusion (Nat.succ.inj (Nat.succ.inj h))
  | [_, _, _], h => Nat.noConfusion (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj h)))
  | _ :: _ :: _ :: _ :: _ :: _, h => Nat.noConfusion (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj h))))

theorem sum4C_toC (ps : List Nat) (hl : ps.length = 4) (c : E4) (B1 B2 B3 B4 : B5) :
    sum4C ps c (toC B1) (toC B2) (toC B3) (toC B4) = toC (sum4 c B1 B2 B3 B4) := by
  obtain ⟨a, b, c', d, e⟩ := ps4 ps hl
  subst e
  cases c with
  | mk e1 e2 e3 e4 => cases e1 <;> cases e2 <;> cases e3 <;> cases e4 <;> rfl

/-- **First coordinates of four classes are dependent modulo E[2].** -/
theorem dep1 (ps : List Nat) (hl : ps.length = 4) (β1 β2 β3 β4 : CL) (w1 : WF ps β1) (w2 : WF ps β2)
    (w3 : WF ps β3) (w4 : WF ps β4) :
    ∃ c : E4, nz c = true ∧ ∃ s t : Bool, sum4C ps c β1 β2 β3 β4 = ⟨s, [t, t, t, t]⟩ := by
  obtain ⟨B1, e1⟩ := shape ps hl β1 w1
  obtain ⟨B2, e2⟩ := shape ps hl β2 w2
  obtain ⟨B3, e3⟩ := shape ps hl β3 w3
  obtain ⟨B4, e4⟩ := shape ps hl β4 w4
  subst e1; subst e2; subst e3; subst e4
  obtain ⟨c, hn, s, t, e⟩ := dep_B5 B1 B2 B3 B4
  refine ⟨c, hn, s, t, ?_⟩
  rw [sum4C_toC ps hl, e]
  rfl

theorem wf_sel (ps : List Nat) (e : Bool) (β : CL) (w : WF ps β) : WF ps (selC ps e β) := by
  cases e with
  | true => exact w
  | false => exact wf_zc ps

theorem wf_sum4 (ps : List Nat) (c : E4) (β1 β2 β3 β4 : CL) (w1 : WF ps β1) (w2 : WF ps β2)
    (w3 : WF ps β3) (w4 : WF ps β4) : WF ps (sum4C ps c β1 β2 β3 β4) :=
  wf_cxor ps _ _ (wf_cxor ps _ _ (wf_sel ps _ _ w1) (wf_sel ps _ _ w2))
    (wf_cxor ps _ _ (wf_sel ps _ _ w3) (wf_sel ps _ _ w4))

theorem sel_inV (ps : List Nat) (inV : CL → CL → Bool) (hz : inV (zc ps) (zc ps) = true) (e : Bool) (β β' : CL)
    (h : inV β β' = true) : inV (selC ps e β) (selC ps e β') = true := by
  cases e with
  | true => exact h
  | false => exact hz

/-- **The dependency input of rank_le3N for a closed graph V.** -/
theorem dep_graph (ps : List Nat) (hl : ps.length = 4) (n : LibRat.Q) (D : TorData n ps) (inV : CL → CL → Bool)
    (hz : inV (zc ps) (zc ps) = true)
    (hwf : ∀ β β' : CL, inV β β' = true → WF ps β ∧ WF ps β')
    (hcl : ∀ β β' γ γ' : CL, inV β β' = true → inV γ γ' = true → inV (cxor β γ) (cxor β' γ') = true)
    (hfun : ∀ β β1 β2 : CL, inV β β1 = true → inV β β2 = true → β1 = β2)
    (vtor : ∀ s t : Bool, inV (tcA ps D s t) (tcB ps D s t) = true)
    (hT : ∀ s t : Bool, tcA ps D s t = ⟨s, [t, t, t, t]⟩)
    (β1 β2 β3 β4 β1' β2' β3' β4' : CL) (h1 : inV β1 β1' = true) (h2 : inV β2 β2' = true)
    (h3 : inV β3 β3' = true) (h4 : inV β4 β4' = true) :
    ∃ c : E4, nz c = true ∧ ∃ s t : Bool,
      sum4C ps c β1 β2 β3 β4 = tcA ps D s t ∧ sum4C ps c β1' β2' β3' β4' = tcB ps D s t := by
  obtain ⟨c, hn, s, t, e⟩ := dep1 ps hl β1 β2 β3 β4 (hwf _ _ h1).1 (hwf _ _ h2).1 (hwf _ _ h3).1 (hwf _ _ h4).1
  refine ⟨c, hn, s, t, e.trans (hT s t).symm, ?_⟩
  have hs : inV (sum4C ps c β1 β2 β3 β4) (sum4C ps c β1' β2' β3' β4') = true :=
    hcl _ _ _ _ (hcl _ _ _ _ (sel_inV ps inV hz _ _ _ h1) (sel_inV ps inV hz _ _ _ h2))
      (hcl _ _ _ _ (sel_inV ps inV hz _ _ _ h3) (sel_inV ps inV hz _ _ _ h4))
  rw [e, ← hT s t] at hs
  exact hfun _ _ _ hs (vtor s t)

end DepGraph

#print axioms DepGraph.len4'
#print axioms DepGraph.shape
#print axioms DepGraph.ps4
#print axioms DepGraph.sum4C_toC
#print axioms DepGraph.dep1
#print axioms DepGraph.wf_sel
#print axioms DepGraph.wf_sum4
#print axioms DepGraph.sel_inV
#print axioms DepGraph.dep_graph
