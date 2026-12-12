/-
  bsd/VLin.lean — T39 (goal G289e-7a): the classes in V are determined by their first halves through the linear map
      L(s, a, b, c, d) = (s, s ⊕ b, s ⊕ a ⊕ b, s ⊕ b ⊕ d, s ⊕ c ⊕ d)          (bsd/VSet)
  so the dependency of four first halves modulo E[2] (bsd/Dep4) lifts to the full 10-bit classes:
    inV_snd     inV β β′ ⇒ β′ = L β
    vsnd_xor    L (β ⊕ γ) = L β ⊕ L γ                      (all 2¹⁰ cases, rfl)
    vsnd_sum    L commutes with subset sums
    dep_V       for any four classes (β_j, β′_j) ∈ V some nonempty subset sum is
                ((s, t, t, t, t), (s, s ⊕ t, s, s, s)) = s·δ(T0) ⊕ t·δ(T1), a class of E[2]
  Lean 4 core plus bsd/Dep4.
-/
import bsd.Dep4

namespace VLin
open B5S Dep4

/-- the second half of a class in V -/
def vsnd (β : B5) : B5 :=
  ⟨β.s, Bool.xor β.s β.b, Bool.xor β.s (Bool.xor β.a β.b), Bool.xor β.s (Bool.xor β.b β.d),
    Bool.xor β.s (Bool.xor β.c β.d)⟩

theorem inV_snd (β β' : B5)
    (h : VSet.inV β.s β.a β.b β.c β.d β'.s β'.a β'.b β'.c β'.d = true) : β' = vsnd β := by
  have h4 := and_left h
  have hd := beqB_eq (and_right h)
  have h3 := and_left h4
  have hc := beqB_eq (and_right h4)
  have h2 := and_left h3
  have hb := beqB_eq (and_right h3)
  have hs := beqB_eq (and_left h2)
  have ha := beqB_eq (and_right h2)
  calc β' = ⟨β'.s, β'.a, β'.b, β'.c, β'.d⟩ := rfl
    _ = ⟨β.s, xor β.s β.b, xor β.s (xor β.a β.b), xor β.s (xor β.b β.d), xor β.s (xor β.c β.d)⟩ := by
        rw [hs, ha, hb, hc, hd]
    _ = vsnd β := rfl

def fld5 (β γ : B5) : Bool :=
  VSet.beqB β.s γ.s && VSet.beqB β.a γ.a && VSet.beqB β.b γ.b && VSet.beqB β.c γ.c && VSet.beqB β.d γ.d

theorem eq_of_fld5 (β γ : B5) (h : fld5 β γ = true) : β = γ := by
  have h4 := and_left h
  have hd := beqB_eq (and_right h)
  have h3 := and_left h4
  have hc := beqB_eq (and_right h4)
  have h2 := and_left h3
  have hb := beqB_eq (and_right h3)
  have hs := beqB_eq (and_left h2)
  have ha := beqB_eq (and_right h2)
  calc β = ⟨β.s, β.a, β.b, β.c, β.d⟩ := rfl
    _ = ⟨γ.s, γ.a, γ.b, γ.c, γ.d⟩ := by rw [hs, ha, hb, hc, hd]

def xorChk : Bool :=
  VSet.all2 fun s1 => VSet.all2 fun a1 => VSet.all2 fun b1 => VSet.all2 fun c1 => VSet.all2 fun d1 =>
  VSet.all2 fun s2 => VSet.all2 fun a2 => VSet.all2 fun b2 => VSet.all2 fun c2 => VSet.all2 fun d2 =>
    fld5 (vsnd ((⟨s1, a1, b1, c1, d1⟩ : B5).xor ⟨s2, a2, b2, c2, d2⟩))
      ((vsnd ⟨s1, a1, b1, c1, d1⟩).xor (vsnd ⟨s2, a2, b2, c2, d2⟩))

theorem xorChk_true : xorChk = true := rfl

/-- L is linear -/
theorem vsnd_xor (β γ : B5) : vsnd (β.xor γ) = (vsnd β).xor (vsnd γ) := by
  cases β with
  | mk s1 a1 b1 c1 d1 =>
    cases γ with
    | mk s2 a2 b2 c2 d2 =>
      exact eq_of_fld5 _ _ (all2_app _ (all2_app _ (all2_app _ (all2_app _ (all2_app _ (all2_app _ (all2_app _
        (all2_app _ (all2_app _ (all2_app _ xorChk_true s1) a1) b1) c1) d1) s2) a2) b2) c2) d2)

theorem vsnd_sel (e : Bool) (β : B5) : vsnd (selB e β) = selB e (vsnd β) := by
  cases e with
  | true => rfl
  | false => rfl

theorem vsnd_sum (c : E4) (β1 β2 β3 β4 : B5) :
    vsnd (sum4 c β1 β2 β3 β4) = sum4 c (vsnd β1) (vsnd β2) (vsnd β3) (vsnd β4) := by
  unfold sum4
  rw [vsnd_xor, vsnd_xor, vsnd_xor, vsnd_sel, vsnd_sel, vsnd_sel, vsnd_sel]

theorem vsnd_tor (s t : Bool) : vsnd ⟨s, t, t, t, t⟩ = ⟨s, Bool.xor s t, s, s, s⟩ := by
  cases s <;> cases t <;> rfl

/-- **Four classes in V are dependent modulo the classes of E[2].** -/
theorem dep_V (β1 β2 β3 β4 β1' β2' β3' β4' : B5)
    (h1 : VSet.inV β1.s β1.a β1.b β1.c β1.d β1'.s β1'.a β1'.b β1'.c β1'.d = true)
    (h2 : VSet.inV β2.s β2.a β2.b β2.c β2.d β2'.s β2'.a β2'.b β2'.c β2'.d = true)
    (h3 : VSet.inV β3.s β3.a β3.b β3.c β3.d β3'.s β3'.a β3'.b β3'.c β3'.d = true)
    (h4 : VSet.inV β4.s β4.a β4.b β4.c β4.d β4'.s β4'.a β4'.b β4'.c β4'.d = true) :
    ∃ c : E4, nz c = true ∧ ∃ s t : Bool,
      sum4 c β1 β2 β3 β4 = ⟨s, t, t, t, t⟩ ∧ sum4 c β1' β2' β3' β4' = ⟨s, Bool.xor s t, s, s, s⟩ := by
  obtain ⟨c, hn, s, t, hst⟩ := dep_B5 β1 β2 β3 β4
  refine ⟨c, hn, s, t, hst, ?_⟩
  rw [inV_snd β1 β1' h1, inV_snd β2 β2' h2, inV_snd β3 β3' h3, inV_snd β4 β4' h4, ← vsnd_sum, hst]
  exact vsnd_tor s t

end VLin

#print axioms VLin.inV_snd
#print axioms VLin.eq_of_fld5
#print axioms VLin.xorChk_true
#print axioms VLin.vsnd_xor
#print axioms VLin.vsnd_sel
#print axioms VLin.vsnd_sum
#print axioms VLin.vsnd_tor
#print axioms VLin.dep_V
