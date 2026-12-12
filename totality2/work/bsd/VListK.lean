/-
  bsd/VListK.lean — T39 (goal G289f-4h-5g3, tool): a set V of classes over k primes given as an explicit list of pairs,
  with its own Boolean comparisons (so instances share one set of constants), and the inputs of bsd/DepQ.dep_q proved
  from Boolean checks over the list (rfl at each instance):
    beqB, beqL, beqCL, beqL_eq, beqCL_eq, beq_refl   comparison of classes
    isLen, isLen_len        the length guard (V-membership gives classes with k bits)
    inVK, mem_of_inVK, wf_of_inVK, cl_chk, cl_of_chk
    beqT, beqT_eq, lin_chk, lin_of_chk      q additive on V from a check over all pairs of the list
    ker_chk, ker_of_chk     zeros of q in V are torsion classes, from a check over the list
  Lean 4 core plus bsd/DepQ.
-/
import bsd.DepQ

namespace VListK
open DetChain PtClsN Dep4 DepQ

theorem and_l : ∀ {a b : Bool}, (a && b) = true → a = true
  | true, _, _ => rfl
  | false, _, h => Bool.noConfusion h

theorem and_r : ∀ {a b : Bool}, (a && b) = true → b = true
  | _, true, _ => rfl
  | true, false, h => Bool.noConfusion h
  | false, false, h => Bool.noConfusion h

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
    | head => exact and_l h
    | tail _ hx' => exact all_app f l (and_r h) x hx'

def beqB : Bool → Bool → Bool
  | true, true => true
  | true, false => false
  | false, true => false
  | false, false => true

theorem beqB_eq : ∀ a b : Bool, beqB a b = true → a = b
  | true, true, _ => rfl
  | true, false, h => Bool.noConfusion h
  | false, true, h => Bool.noConfusion h
  | false, false, _ => rfl

def beqL : List Bool → List Bool → Bool
  | [], [] => true
  | [], _ :: _ => false
  | _ :: _, [] => false
  | a :: l, b :: m => beqB a b && beqL l m

theorem beqL_eq : ∀ a b : List Bool, beqL a b = true → a = b
  | [], [], _ => rfl
  | [], _ :: _, h => Bool.noConfusion h
  | _ :: _, [], h => Bool.noConfusion h
  | x :: l, y :: m, h => by
    have h1 : beqB x y = true := and_l h
    have h2 : beqL l m = true := and_r h
    rw [beqB_eq x y h1, beqL_eq l m h2]

def beqCL (c d : CL) : Bool := beqB c.s d.s && beqL c.b d.b

theorem beqCL_eq (c d : CL) (h : beqCL c d = true) : c = d := by
  cases c with
  | mk s b =>
    cases d with
    | mk s' b' =>
      have h1 : beqB s s' = true := and_l h
      have h2 : beqL b b' = true := and_r h
      rw [beqB_eq s s' h1, beqL_eq b b' h2]

def isLen : Nat → List Bool → Bool
  | 0, [] => true
  | 0, _ :: _ => false
  | _ + 1, [] => false
  | k + 1, _ :: l => isLen k l

theorem isLen_len : ∀ (k : Nat) (l : List Bool), isLen k l = true → l.length = k
  | 0, [], _ => rfl
  | 0, _ :: _, h => Bool.noConfusion h
  | _ + 1, [], h => Bool.noConfusion h
  | k + 1, _ :: l, h => congrArg Nat.succ (isLen_len k l h)

def inVK (k : Nat) (V : List (CL × CL)) (β β' : CL) : Bool :=
  (isLen k β.b && isLen k β'.b) && V.any (fun p => beqCL p.1 β && beqCL p.2 β')

theorem mem_of_inVK (k : Nat) (V : List (CL × CL)) (β β' : CL) (h : inVK k V β β' = true) : (β, β') ∈ V := by
  obtain ⟨q, hq, hb⟩ := any_ex _ V (and_r h)
  have e1 := beqCL_eq _ _ (and_l hb)
  have e2 := beqCL_eq _ _ (and_r hb)
  cases q with
  | mk a b => rw [← e1, ← e2]; exact hq

theorem wf_of_inVK (k : Nat) (ps : List Nat) (hl : ps.length = k) (V : List (CL × CL)) (β β' : CL)
    (h : inVK k V β β' = true) : WF ps β ∧ WF ps β' :=
  ⟨(isLen_len k _ (and_l (and_l h))).trans hl.symm, (isLen_len k _ (and_r (and_l h))).trans hl.symm⟩

def cl_chk (k : Nat) (V : List (CL × CL)) : Bool :=
  V.all (fun p => V.all (fun q => inVK k V (cxor p.1 q.1) (cxor p.2 q.2)))

theorem cl_of_chk (k : Nat) (V : List (CL × CL)) (hc : cl_chk k V = true) (β β' γ γ' : CL)
    (h1 : inVK k V β β' = true) (h2 : inVK k V γ γ' = true) : inVK k V (cxor β γ) (cxor β' γ') = true :=
  all_app _ V (all_app _ V hc _ (mem_of_inVK k V β β' h1)) _ (mem_of_inVK k V γ γ' h2)

def beqT (u v : T3) : Bool := beqB u.x v.x && beqB u.y v.y && beqB u.z v.z

theorem beqT_eq (u v : T3) (h : beqT u v = true) : u = v := by
  cases u with
  | mk a b c =>
    cases v with
    | mk a' b' c' =>
      rw [beqB_eq a a' (and_l (and_l h)), beqB_eq b b' (and_r (and_l h)), beqB_eq c c' (and_r h)]

def lin_chk (V : List (CL × CL)) (q : CL → CL → T3) : Bool :=
  V.all (fun p => V.all (fun r => beqT (q (cxor p.1 r.1) (cxor p.2 r.2)) (t3x (q p.1 p.2) (q r.1 r.2))))

theorem lin_of_chk (k : Nat) (V : List (CL × CL)) (q : CL → CL → T3) (hc : lin_chk V q = true) (β β' γ γ' : CL)
    (h1 : inVK k V β β' = true) (h2 : inVK k V γ γ' = true) :
    q (cxor β γ) (cxor β' γ') = t3x (q β β') (q γ γ') :=
  beqT_eq _ _ (all_app _ V (all_app _ V hc _ (mem_of_inVK k V β β' h1)) _ (mem_of_inVK k V γ γ' h2))

def isZ (u : T3) : Bool := !u.x && !u.y && !u.z

theorem isZ_of (u : T3) (h : u = ⟨false, false, false⟩) : isZ u = true := by rw [h]; rfl

def torM (A B : Bool → Bool → CL) (p : CL × CL) : Bool :=
  (beqCL p.1 (A false false) && beqCL p.2 (B false false)) || (beqCL p.1 (A true false) && beqCL p.2 (B true false)) ||
  (beqCL p.1 (A false true) && beqCL p.2 (B false true)) || (beqCL p.1 (A true true) && beqCL p.2 (B true true))

def ker_chk (V : List (CL × CL)) (q : CL → CL → T3) (A B : Bool → Bool → CL) : Bool :=
  V.all (fun p => !(isZ (q p.1 p.2)) || torM A B p)

theorem or_cases : ∀ {a b : Bool}, (a || b) = true → a = true ∨ b = true
  | true, _, _ => Or.inl rfl
  | false, true, _ => Or.inr rfl
  | false, false, h => Bool.noConfusion h

theorem tor_ex (A B : Bool → Bool → CL) (β β' : CL) (h : torM A B (β, β') = true) :
    ∃ s t : Bool, β = A s t ∧ β' = B s t := by
  cases or_cases h with
  | inr h4 => exact ⟨true, true, beqCL_eq _ _ (and_l h4), beqCL_eq _ _ (and_r h4)⟩
  | inl h' =>
    cases or_cases h' with
    | inr h3 => exact ⟨false, true, beqCL_eq _ _ (and_l h3), beqCL_eq _ _ (and_r h3)⟩
    | inl h'' =>
      cases or_cases h'' with
      | inr h2 => exact ⟨true, false, beqCL_eq _ _ (and_l h2), beqCL_eq _ _ (and_r h2)⟩
      | inl h1 => exact ⟨false, false, beqCL_eq _ _ (and_l h1), beqCL_eq _ _ (and_r h1)⟩

theorem ker_of_chk (k : Nat) (V : List (CL × CL)) (q : CL → CL → T3) (A B : Bool → Bool → CL)
    (hc : ker_chk V q A B = true) (β β' : CL) (h : inVK k V β β' = true) (hq : q β β' = ⟨false, false, false⟩) :
    ∃ s t : Bool, β = A s t ∧ β' = B s t := by
  have e := all_app _ V hc _ (mem_of_inVK k V β β' h)
  have e' : (!(isZ (q β β')) || torM A B (β, β')) = true := e
  rw [isZ_of _ hq] at e'
  exact tor_ex A B β β' e'

end VListK

#print axioms VListK.and_l
#print axioms VListK.and_r
#print axioms VListK.any_ex
#print axioms VListK.all_app
#print axioms VListK.beqB_eq
#print axioms VListK.beqL_eq
#print axioms VListK.beqCL_eq
#print axioms VListK.isLen_len
#print axioms VListK.mem_of_inVK
#print axioms VListK.wf_of_inVK
#print axioms VListK.cl_of_chk
#print axioms VListK.beqT_eq
#print axioms VListK.lin_of_chk
#print axioms VListK.isZ_of
#print axioms VListK.or_cases
#print axioms VListK.tor_ex
#print axioms VListK.ker_of_chk
