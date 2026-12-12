/-
  bsd/VList.lean — T39 (goal G289f-4h-5e2, tool): a set V of classes given as an explicit list of pairs, and the
  properties used by DepGraph.dep_graph proved from Boolean checks over the list (rfl at each instance):
    any_ex, all_app        List.any / List.all by hand (no decidability instances)
    inVL                   membership, with the four-bit guard (so V-membership gives well-formed classes)
    mem_of_inVL, wf_of_inVL
    cl_chk, cl_of_chk      closure under ⊕ from a check over all pairs of the list
    fn_chk, fn_of_chk      "graph of a function" from a check over all pairs of the list
  Lean 4 core plus bsd/TP1254 (beqB, beqL, beqCL), bsd/Clear1254 (beqCL_eq), bsd/DepGraph.
-/
import bsd.Clear1254
import bsd.DepGraph

namespace VList
open PtClsN TP1254 Clear1254

theorem any_ex {α : Type} (f : α → Bool) : ∀ l : List α, l.any f = true → ∃ x, x ∈ l ∧ f x = true
  | [], h => Bool.noConfusion h
  | a :: l, h => by
    cases hf : f a with
    | true => exact ⟨a, List.Mem.head l, hf⟩
    | false =>
      have h' : l.any f = true := by
        have e : (a :: l).any f = (f a || l.any f) := rfl
        rw [e, hf] at h; exact h
      obtain ⟨x, hx, fx⟩ := any_ex f l h'
      exact ⟨x, List.Mem.tail a hx, fx⟩

theorem all_app {α : Type} (f : α → Bool) : ∀ l : List α, l.all f = true → ∀ x, x ∈ l → f x = true
  | [], _, _, hx => nomatch hx
  | a :: l, h, x, hx => by
    have e : (a :: l).all f = (f a && l.all f) := rfl
    rw [e] at h
    cases hx with
    | head => exact SqUniqueL.and_l h
    | tail _ hx' => exact all_app f l (SqUniqueL.and_r h) x hx'

def is4 : List Bool → Bool
  | [_, _, _, _] => true
  | [] => false
  | [_] => false
  | [_, _] => false
  | [_, _, _] => false
  | _ :: _ :: _ :: _ :: _ :: _ => false

theorem is4_len : ∀ l : List Bool, is4 l = true → l.length = 4
  | [_, _, _, _], _ => rfl
  | [], h => Bool.noConfusion h
  | [_], h => Bool.noConfusion h
  | [_, _], h => Bool.noConfusion h
  | [_, _, _], h => Bool.noConfusion h
  | _ :: _ :: _ :: _ :: _ :: _, h => Bool.noConfusion h

def inVL (V : List (CL × CL)) (β β' : CL) : Bool :=
  (is4 β.b && is4 β'.b) && V.any (fun p => beqCL p.1 β && beqCL p.2 β')

theorem mem_of_inVL (V : List (CL × CL)) (β β' : CL) (h : inVL V β β' = true) : (β, β') ∈ V := by
  obtain ⟨q, hq, hb⟩ := any_ex _ V (SqUniqueL.and_r h)
  have e1 := beqCL_eq _ _ (SqUniqueL.and_l hb)
  have e2 := beqCL_eq _ _ (SqUniqueL.and_r hb)
  cases q with
  | mk a b => rw [← e1, ← e2]; exact hq

theorem wf_of_inVL (ps : List Nat) (hl : ps.length = 4) (V : List (CL × CL)) (β β' : CL) (h : inVL V β β' = true) :
    WF ps β ∧ WF ps β' :=
  ⟨(is4_len _ (SqUniqueL.and_l (SqUniqueL.and_l h))).trans hl.symm,
   (is4_len _ (SqUniqueL.and_r (SqUniqueL.and_l h))).trans hl.symm⟩

def cl_chk (V : List (CL × CL)) : Bool := V.all (fun p => V.all (fun q => inVL V (cxor p.1 q.1) (cxor p.2 q.2)))

theorem cl_of_chk (V : List (CL × CL)) (hc : cl_chk V = true) (β β' γ γ' : CL) (h1 : inVL V β β' = true)
    (h2 : inVL V γ γ' = true) : inVL V (cxor β γ) (cxor β' γ') = true :=
  all_app _ V (all_app _ V hc _ (mem_of_inVL V β β' h1)) _ (mem_of_inVL V γ γ' h2)

def fn_chk (V : List (CL × CL)) : Bool := V.all (fun p => V.all (fun q => !(beqCL p.1 q.1) || beqCL p.2 q.2))

theorem fn_of_chk (V : List (CL × CL)) (hc : fn_chk V = true) (β β1 β2 : CL) (h1 : inVL V β β1 = true)
    (h2 : inVL V β β2 = true) : β1 = β2 := by
  have h := all_app _ V (all_app _ V hc _ (mem_of_inVL V β β1 h1)) _ (mem_of_inVL V β β2 h2)
  have hb : beqCL β β = true := by
    cases β with
    | mk s b =>
      have r : ∀ l : List Bool, beqL l l = true := by
        intro l
        induction l with
        | nil => rfl
        | cons a l ih => cases a <;> exact ih
      cases s <;> exact r b
  have h' : (!(beqCL β β) || beqCL β1 β2) = true := h
  rw [hb] at h'
  exact beqCL_eq _ _ h'

end VList

#print axioms VList.any_ex
#print axioms VList.all_app
#print axioms VList.is4_len
#print axioms VList.mem_of_inVL
#print axioms VList.wf_of_inVL
#print axioms VList.cl_of_chk
#print axioms VList.fn_of_chk
