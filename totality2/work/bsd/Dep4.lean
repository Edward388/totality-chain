/-
  bsd/Dep4.lean — T39 (goal G289e-7a): the descent classes modulo the classes of E[2] form a group of order 8, so any
  four classes are dependent there.  On the first halves (bits of x: sign, 2, 3, 73, 97) the classes of E[2] are
  0, T0 = (1,0,0,0,0), T1 = (0,1,1,1,1) and T0 ⊕ T1; the map q(s, a, b, c, d) = (a ⊕ b, a ⊕ c, a ⊕ d) has exactly
  these as kernel.
    dep         any four vectors of F₂³ have a nonempty subset with zero sum (all 2¹² cases, rfl, with a chooser)
    sum_a…sum_d the bits of the subset sum of four B5 classes
    lin         the subset sum commutes with xor of two coordinates
    dep_B5      for any four classes β₁…β₄ some nonempty subset sum is (s, t, t, t, t), i.e. s·T0 ⊕ t·T1
  Lean 4 core plus bsd/B5, bsd/VSet.
-/
import bsd.B5
import bsd.VSet

namespace Dep4
open B5S

theorem and_left : ∀ {a b : Bool}, (a && b) = true → a = true
  | true, _, _ => rfl
  | false, _, h => Bool.noConfusion h

theorem and_right : ∀ {a b : Bool}, (a && b) = true → b = true
  | _, true, _ => rfl
  | true, false, h => Bool.noConfusion h
  | false, false, h => Bool.noConfusion h

theorem not_true : ∀ {a : Bool}, (!a) = true → a = false
  | false, _ => rfl
  | true, h => Bool.noConfusion h

theorem xor_false : ∀ {a b : Bool}, Bool.xor a b = false → b = a
  | true, true, _ => rfl
  | false, false, _ => rfl
  | true, false, h => Bool.noConfusion h
  | false, true, h => Bool.noConfusion h

theorem all2_app (f : Bool → Bool) (h : VSet.all2 f = true) : ∀ b, f b = true
  | true => and_left h
  | false => and_right h

/-- a vector of F₂³ -/
structure T3 where
  x : Bool
  y : Bool
  z : Bool

/-- a subset of {1, 2, 3, 4} -/
structure E4 where
  e1 : Bool
  e2 : Bool
  e3 : Bool
  e4 : Bool

def comb (c : E4) (x1 x2 x3 x4 : Bool) : Bool :=
  Bool.xor (Bool.xor (c.e1 && x1) (c.e2 && x2)) (Bool.xor (c.e3 && x3) (c.e4 && x4))

def nz (c : E4) : Bool := c.e1 || c.e2 || c.e3 || c.e4

def good (c : E4) (u1 u2 u3 u4 : T3) : Bool :=
  nz c && !(comb c u1.x u2.x u3.x u4.x) && !(comb c u1.y u2.y u3.y u4.y) && !(comb c u1.z u2.z u3.z u4.z)

def tryE (c : E4) (u1 u2 u3 u4 : T3) (k : E4) : E4 :=
  match good c u1 u2 u3 u4 with
  | true => c
  | false => k

/-- the first nonempty subset with zero sum (in a fixed order of the 15 subsets) -/
def pick (u1 u2 u3 u4 : T3) : E4 :=
  tryE ⟨true, false, false, false⟩ u1 u2 u3 u4 <| tryE ⟨false, true, false, false⟩ u1 u2 u3 u4 <|
  tryE ⟨false, false, true, false⟩ u1 u2 u3 u4 <| tryE ⟨false, false, false, true⟩ u1 u2 u3 u4 <|
  tryE ⟨true, true, false, false⟩ u1 u2 u3 u4 <| tryE ⟨true, false, true, false⟩ u1 u2 u3 u4 <|
  tryE ⟨true, false, false, true⟩ u1 u2 u3 u4 <| tryE ⟨false, true, true, false⟩ u1 u2 u3 u4 <|
  tryE ⟨false, true, false, true⟩ u1 u2 u3 u4 <| tryE ⟨false, false, true, true⟩ u1 u2 u3 u4 <|
  tryE ⟨true, true, true, false⟩ u1 u2 u3 u4 <| tryE ⟨true, true, false, true⟩ u1 u2 u3 u4 <|
  tryE ⟨true, false, true, true⟩ u1 u2 u3 u4 <| tryE ⟨false, true, true, true⟩ u1 u2 u3 u4 <|
  ⟨true, true, true, true⟩

def allT3 (f : T3 → Bool) : Bool :=
  VSet.all2 fun x => VSet.all2 fun y => VSet.all2 fun z => f ⟨x, y, z⟩

theorem allT3_app (f : T3 → Bool) (h : allT3 f = true) : ∀ u, f u = true
  | ⟨x, y, z⟩ => all2_app _ (all2_app _ (all2_app _ h x) y) z

def depChk : Bool :=
  allT3 fun u1 => allT3 fun u2 => allT3 fun u3 => allT3 fun u4 => good (pick u1 u2 u3 u4) u1 u2 u3 u4

theorem depChk_true : depChk = true := rfl

/-- **Four vectors of F₂³ are dependent.** -/
theorem dep (u1 u2 u3 u4 : T3) : ∃ c : E4, good c u1 u2 u3 u4 = true :=
  ⟨pick u1 u2 u3 u4, allT3_app _ (allT3_app _ (allT3_app _ (allT3_app _ depChk_true u1) u2) u3) u4⟩

def linChk : Bool :=
  VSet.all2 fun e1 => VSet.all2 fun e2 => VSet.all2 fun e3 => VSet.all2 fun e4 =>
  VSet.all2 fun a1 => VSet.all2 fun a2 => VSet.all2 fun a3 => VSet.all2 fun a4 =>
  VSet.all2 fun b1 => VSet.all2 fun b2 => VSet.all2 fun b3 => VSet.all2 fun b4 =>
    VSet.beqB (Bool.xor (comb ⟨e1, e2, e3, e4⟩ a1 a2 a3 a4) (comb ⟨e1, e2, e3, e4⟩ b1 b2 b3 b4))
      (comb ⟨e1, e2, e3, e4⟩ (Bool.xor a1 b1) (Bool.xor a2 b2) (Bool.xor a3 b3) (Bool.xor a4 b4))

theorem linChk_true : linChk = true := rfl

theorem beqB_eq : ∀ {a b : Bool}, VSet.beqB a b = true → a = b
  | true, true, _ => rfl
  | false, false, _ => rfl
  | true, false, h => Bool.noConfusion h
  | false, true, h => Bool.noConfusion h

/-- the subset sum commutes with xor of two coordinates -/
theorem lin (c : E4) (a1 a2 a3 a4 b1 b2 b3 b4 : Bool) :
    Bool.xor (comb c a1 a2 a3 a4) (comb c b1 b2 b3 b4)
      = comb c (Bool.xor a1 b1) (Bool.xor a2 b2) (Bool.xor a3 b3) (Bool.xor a4 b4) := by
  cases c with
  | mk e1 e2 e3 e4 =>
    exact beqB_eq (all2_app _ (all2_app _ (all2_app _ (all2_app _ (all2_app _ (all2_app _ (all2_app _ (all2_app _
      (all2_app _ (all2_app _ (all2_app _ (all2_app _ linChk_true e1) e2) e3) e4) a1) a2) a3) a4) b1) b2) b3) b4)

def zB : B5 := ⟨false, false, false, false, false⟩

def selB (e : Bool) (β : B5) : B5 :=
  match e with
  | true => β
  | false => zB

def sum4 (c : E4) (β1 β2 β3 β4 : B5) : B5 :=
  ((selB c.e1 β1).xor (selB c.e2 β2)).xor ((selB c.e3 β3).xor (selB c.e4 β4))

theorem sum_a (c : E4) (β1 β2 β3 β4 : B5) : (sum4 c β1 β2 β3 β4).a = comb c β1.a β2.a β3.a β4.a := by
  cases c with
  | mk e1 e2 e3 e4 => cases e1 <;> cases e2 <;> cases e3 <;> cases e4 <;> rfl

theorem sum_b (c : E4) (β1 β2 β3 β4 : B5) : (sum4 c β1 β2 β3 β4).b = comb c β1.b β2.b β3.b β4.b := by
  cases c with
  | mk e1 e2 e3 e4 => cases e1 <;> cases e2 <;> cases e3 <;> cases e4 <;> rfl

theorem sum_c (c : E4) (β1 β2 β3 β4 : B5) : (sum4 c β1 β2 β3 β4).c = comb c β1.c β2.c β3.c β4.c := by
  cases c with
  | mk e1 e2 e3 e4 => cases e1 <;> cases e2 <;> cases e3 <;> cases e4 <;> rfl

theorem sum_d (c : E4) (β1 β2 β3 β4 : B5) : (sum4 c β1 β2 β3 β4).d = comb c β1.d β2.d β3.d β4.d := by
  cases c with
  | mk e1 e2 e3 e4 => cases e1 <;> cases e2 <;> cases e3 <;> cases e4 <;> rfl

/-- the quotient map B5 → F₂³ with kernel {0, T0, T1, T0 ⊕ T1} (first halves) -/
def q (β : B5) : T3 := ⟨Bool.xor β.a β.b, Bool.xor β.a β.c, Bool.xor β.a β.d⟩

/-- **Four descent classes are dependent modulo E[2].** For any β₁…β₄ some nonempty subset sum is
    (s, t, t, t, t) = s·T0 ⊕ t·T1. -/
theorem dep_B5 (β1 β2 β3 β4 : B5) :
    ∃ c : E4, nz c = true ∧ ∃ s t : Bool, sum4 c β1 β2 β3 β4 = ⟨s, t, t, t, t⟩ := by
  obtain ⟨c, hg⟩ := dep (q β1) (q β2) (q β3) (q β4)
  have h123 := and_left hg
  have hz := not_true (and_right hg)
  have h12 := and_left h123
  have hy := not_true (and_right h123)
  have hn := and_left h12
  have hx := not_true (and_right h12)
  refine ⟨c, hn, (sum4 c β1 β2 β3 β4).s, (sum4 c β1 β2 β3 β4).a, ?_⟩
  have eb : Bool.xor (sum4 c β1 β2 β3 β4).a (sum4 c β1 β2 β3 β4).b = false := by
    rw [sum_a, sum_b, lin]; exact hx
  have ec : Bool.xor (sum4 c β1 β2 β3 β4).a (sum4 c β1 β2 β3 β4).c = false := by
    rw [sum_a, sum_c, lin]; exact hy
  have ed : Bool.xor (sum4 c β1 β2 β3 β4).a (sum4 c β1 β2 β3 β4).d = false := by
    rw [sum_a, sum_d, lin]; exact hz
  have hb := xor_false eb
  have hc := xor_false ec
  have hd := xor_false ed
  generalize sum4 c β1 β2 β3 β4 = γ at hb hc hd ⊢
  calc γ = ⟨γ.s, γ.a, γ.b, γ.c, γ.d⟩ := rfl
    _ = ⟨γ.s, γ.a, γ.a, γ.a, γ.a⟩ := by rw [hb, hc, hd]

end Dep4

#print axioms Dep4.and_left
#print axioms Dep4.and_right
#print axioms Dep4.not_true
#print axioms Dep4.xor_false
#print axioms Dep4.all2_app
#print axioms Dep4.allT3_app
#print axioms Dep4.depChk_true
#print axioms Dep4.dep
#print axioms Dep4.linChk_true
#print axioms Dep4.beqB_eq
#print axioms Dep4.lin
#print axioms Dep4.sum_a
#print axioms Dep4.sum_b
#print axioms Dep4.sum_c
#print axioms Dep4.sum_d
#print axioms Dep4.dep_B5
