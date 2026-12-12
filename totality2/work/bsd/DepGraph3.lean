/-
  bsd/DepGraph3.lean — T39 (goal G289f-4h-5g1, tool): the dependency input of Rank3FinalN.rank_le3N over three primes
  (ps of length 3), for a set V of classes closed under ⊕ that is the graph of a function, when the classes of E[2]
  have first coordinates (1, 000) and (0, 111). The first coordinates modulo E[2] form F₂²; a class (s, a, b, c) is
  read as the B5 class (s, a, b, c, a), so bsd/Dep4.dep_B5 applies unchanged.
    toC3, len3', shape3, ps3, sum4C_toC3   list classes ↔ B5 with the last bit repeated
    dep1_3                     any four first coordinates have a nonempty subset sum (s, t, t, t)
    dep_graph3                 the statement used by rank_le3N
  Lean 4 core plus bsd/DepGraph.
-/
import bsd.DepGraph

namespace DepGraph3
open DetChain B5S PtClsN Rank3FinalN Dep4 StepN DepGraph

def toC3 (β : B5) : CL := ⟨β.s, [β.a, β.b, β.c]⟩

theorem len3' : ∀ b : List Bool, b.length = 3 → ∃ b0 b1 b2 : Bool, b = [b0, b1, b2]
  | [b0, b1, b2], _ => ⟨b0, b1, b2, rfl⟩
  | [], h => Nat.noConfusion h
  | [_], h => Nat.noConfusion (Nat.succ.inj h)
  | [_, _], h => Nat.noConfusion (Nat.succ.inj (Nat.succ.inj h))
  | _ :: _ :: _ :: _ :: _, h => Nat.noConfusion (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj h)))

theorem shape3 (ps : List Nat) (hl : ps.length = 3) (β : CL) (w : WF ps β) : ∃ B : B5, β = toC3 B := by
  cases β with
  | mk s b =>
    obtain ⟨b0, b1, b2, e⟩ := len3' b (w.trans hl)
    subst e
    exact ⟨⟨s, b0, b1, b2, b0⟩, rfl⟩

theorem ps3 : ∀ ps : List Nat, ps.length = 3 → ∃ a b c : Nat, ps = [a, b, c]
  | [a, b, c], _ => ⟨a, b, c, rfl⟩
  | [], h => Nat.noConfusion h
  | [_], h => Nat.noConfusion (Nat.succ.inj h)
  | [_, _], h => Nat.noConfusion (Nat.succ.inj (Nat.succ.inj h))
  | _ :: _ :: _ :: _ :: _, h => Nat.noConfusion (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj h)))

theorem sum4C_toC3 (ps : List Nat) (hl : ps.length = 3) (c : E4) (B1 B2 B3 B4 : B5) :
    sum4C ps c (toC3 B1) (toC3 B2) (toC3 B3) (toC3 B4) = toC3 (sum4 c B1 B2 B3 B4) := by
  obtain ⟨a, b, c', e⟩ := ps3 ps hl
  subst e
  cases c with
  | mk e1 e2 e3 e4 => cases e1 <;> cases e2 <;> cases e3 <;> cases e4 <;> rfl

/-- **First coordinates of four classes are dependent modulo E[2] (three primes).** -/
theorem dep1_3 (ps : List Nat) (hl : ps.length = 3) (β1 β2 β3 β4 : CL) (w1 : WF ps β1) (w2 : WF ps β2)
    (w3 : WF ps β3) (w4 : WF ps β4) :
    ∃ c : E4, nz c = true ∧ ∃ s t : Bool, sum4C ps c β1 β2 β3 β4 = ⟨s, [t, t, t]⟩ := by
  obtain ⟨B1, e1⟩ := shape3 ps hl β1 w1
  obtain ⟨B2, e2⟩ := shape3 ps hl β2 w2
  obtain ⟨B3, e3⟩ := shape3 ps hl β3 w3
  obtain ⟨B4, e4⟩ := shape3 ps hl β4 w4
  subst e1; subst e2; subst e3; subst e4
  obtain ⟨c, hn, s, t, e⟩ := dep_B5 B1 B2 B3 B4
  refine ⟨c, hn, s, t, ?_⟩
  rw [sum4C_toC3 ps hl, e]
  rfl

/-- **The dependency input of rank_le3N for a closed graph V, three primes.** -/
theorem dep_graph3 (ps : List Nat) (hl : ps.length = 3) (n : LibRat.Q) (D : TorData n ps) (inV : CL → CL → Bool)
    (hz : inV (zc ps) (zc ps) = true)
    (hwf : ∀ β β' : CL, inV β β' = true → WF ps β ∧ WF ps β')
    (hcl : ∀ β β' γ γ' : CL, inV β β' = true → inV γ γ' = true → inV (cxor β γ) (cxor β' γ') = true)
    (hfun : ∀ β β1 β2 : CL, inV β β1 = true → inV β β2 = true → β1 = β2)
    (vtor : ∀ s t : Bool, inV (tcA ps D s t) (tcB ps D s t) = true)
    (hT : ∀ s t : Bool, tcA ps D s t = ⟨s, [t, t, t]⟩)
    (β1 β2 β3 β4 β1' β2' β3' β4' : CL) (h1 : inV β1 β1' = true) (h2 : inV β2 β2' = true)
    (h3 : inV β3 β3' = true) (h4 : inV β4 β4' = true) :
    ∃ c : E4, nz c = true ∧ ∃ s t : Bool,
      sum4C ps c β1 β2 β3 β4 = tcA ps D s t ∧ sum4C ps c β1' β2' β3' β4' = tcB ps D s t := by
  obtain ⟨c, hn, s, t, e⟩ := dep1_3 ps hl β1 β2 β3 β4 (hwf _ _ h1).1 (hwf _ _ h2).1 (hwf _ _ h3).1 (hwf _ _ h4).1
  refine ⟨c, hn, s, t, e.trans (hT s t).symm, ?_⟩
  have hs : inV (sum4C ps c β1 β2 β3 β4) (sum4C ps c β1' β2' β3' β4') = true :=
    hcl _ _ _ _ (hcl _ _ _ _ (sel_inV ps inV hz _ _ _ h1) (sel_inV ps inV hz _ _ _ h2))
      (hcl _ _ _ _ (sel_inV ps inV hz _ _ _ h3) (sel_inV ps inV hz _ _ _ h4))
  rw [e, ← hT s t] at hs
  exact hfun _ _ _ hs (vtor s t)

end DepGraph3

#print axioms DepGraph3.len3'
#print axioms DepGraph3.shape3
#print axioms DepGraph3.ps3
#print axioms DepGraph3.sum4C_toC3
#print axioms DepGraph3.dep1_3
#print axioms DepGraph3.dep_graph3
