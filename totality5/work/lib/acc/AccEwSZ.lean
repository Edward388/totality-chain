/-
  lib/acc/AccEwSZ.lean — T46 shared library, P vs NP cell 4 (A3-EW), attack A4e groundwork: the Schwartz–Zippel /
  DeMillo–Lipton bound over F_2. The F_2-degree of a Boolean function on ell bits is defined by the split on the first
  bit, f = f0 ⊕ x·(f0 ⊕ f1): DegB (ell+1) d f says f0 has degree ≤ d and the derivative f0 ⊕ f1 has degree ≤ d − 1
  (is zero when d = 0). Zero tests are finite searches.
    sh, dx, DegB, Ext, Zero       first-bit restriction, derivative, degree, agreement on ell-bit words
    deg_ext, deg_zero, deg_mono, deg_xor    degree is extensional, holds for zero, is monotone and closed under ⊕
    cnt_ext, cnt_cube_succ        counts on the cube
    sz_f2                         DegB ell d f and f true somewhere on ell bits ⇒ 2^ell ≤ 2^d · #{x : f x = true}
  So a nonzero function of degree d accepts at least a 2^(−d) fraction: degree ≤ 2 functions are dense (AccEwHit)
  and the greedy hitting set of AccEwGreedy applies to them.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccEwGreedyCost

namespace LibAccEwSZ
open LibAccEwSplit LibAccEwHit LibAccEwAvg

def sh (b : Bool) (f : List Bool → Bool) : List Bool → Bool := fun x => f (b :: x)
def dx (f : List Bool → Bool) : List Bool → Bool := fun x => xor (f (false :: x)) (f (true :: x))

def Zero (ell : Nat) (f : List Bool → Bool) : Prop := ∀ x : List Bool, x.length = ell → f x = false
def Ext (ell : Nat) (f g : List Bool → Bool) : Prop := ∀ x : List Bool, x.length = ell → f x = g x

/-- F_2-degree at most d on ell bits. -/
def DegB : Nat → Nat → (List Bool → Bool) → Prop
  | 0, _, _ => True
  | ell + 1, 0, f => DegB ell 0 (sh false f) ∧ Zero ell (dx f)
  | ell + 1, d + 1, f => DegB ell (d + 1) (sh false f) ∧ DegB ell d (dx f)

theorem ext_sh (ell : Nat) (b : Bool) (f g : List Bool → Bool) (h : Ext (ell + 1) f g) : Ext ell (sh b f) (sh b g) :=
  fun x hx => h (b :: x) (congrArg (· + 1) hx)

theorem ext_dx (ell : Nat) (f g : List Bool → Bool) (h : Ext (ell + 1) f g) : Ext ell (dx f) (dx g) :=
  fun x hx => by
    show xor (f (false :: x)) (f (true :: x)) = xor (g (false :: x)) (g (true :: x))
    rw [h (false :: x) (congrArg (· + 1) hx), h (true :: x) (congrArg (· + 1) hx)]

theorem zero_ext (ell : Nat) (f g : List Bool → Bool) (h : Ext ell f g) (hz : Zero ell f) : Zero ell g :=
  fun x hx => (h x hx).symm.trans (hz x hx)

theorem deg_ext : ∀ (ell d : Nat) (f g : List Bool → Bool), Ext ell f g → DegB ell d f → DegB ell d g
  | 0, _, _, _, _, _ => trivial
  | ell + 1, 0, f, g, h, ⟨h0, hz⟩ =>
    ⟨deg_ext ell 0 _ _ (ext_sh ell false f g h) h0, zero_ext ell _ _ (ext_dx ell f g h) hz⟩
  | ell + 1, d + 1, f, g, h, ⟨h0, h1⟩ =>
    ⟨deg_ext ell (d + 1) _ _ (ext_sh ell false f g h) h0, deg_ext ell d _ _ (ext_dx ell f g h) h1⟩

theorem zero_sh (ell : Nat) (b : Bool) (f : List Bool → Bool) (h : Zero (ell + 1) f) : Zero ell (sh b f) :=
  fun x hx => h (b :: x) (congrArg (· + 1) hx)

theorem zero_dx (ell : Nat) (f : List Bool → Bool) (h : Zero (ell + 1) f) : Zero ell (dx f) :=
  fun x hx => by
    show xor (f (false :: x)) (f (true :: x)) = false
    rw [h (false :: x) (congrArg (· + 1) hx), h (true :: x) (congrArg (· + 1) hx)]
    rfl

theorem deg_zero : ∀ (ell d : Nat) (f : List Bool → Bool), Zero ell f → DegB ell d f
  | 0, _, _, _ => trivial
  | ell + 1, 0, f, h => ⟨deg_zero ell 0 _ (zero_sh ell false f h), zero_dx ell f h⟩
  | ell + 1, d + 1, f, h => ⟨deg_zero ell (d + 1) _ (zero_sh ell false f h), deg_zero ell d _ (zero_dx ell f h)⟩

theorem deg_mono : ∀ (ell d : Nat) (f : List Bool → Bool), DegB ell d f → DegB ell (d + 1) f
  | 0, _, _, _ => trivial
  | ell + 1, 0, _, ⟨h0, hz⟩ => ⟨deg_mono ell 0 _ h0, deg_zero ell 0 _ hz⟩
  | ell + 1, d + 1, _, ⟨h0, h1⟩ => ⟨deg_mono ell (d + 1) _ h0, deg_mono ell d _ h1⟩

def xorF (f g : List Bool → Bool) : List Bool → Bool := fun x => xor (f x) (g x)

theorem xor4 (a b c d : Bool) : xor (xor a b) (xor c d) = xor (xor a c) (xor b d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

theorem dx_xor (ell : Nat) (f g : List Bool → Bool) : Ext ell (xorF (dx f) (dx g)) (dx (xorF f g)) :=
  fun x _ => by
    show xor (xor (f (false :: x)) (f (true :: x))) (xor (g (false :: x)) (g (true :: x))) =
      xor (xor (f (false :: x)) (g (false :: x))) (xor (f (true :: x)) (g (true :: x)))
    exact xor4 _ _ _ _

theorem zero_xor (ell : Nat) (f g : List Bool → Bool) (hf : Zero ell f) (hg : Zero ell g) : Zero ell (xorF f g) :=
  fun x hx => by
    show xor (f x) (g x) = false
    rw [hf x hx, hg x hx]; rfl

theorem deg_xor : ∀ (ell d : Nat) (f g : List Bool → Bool), DegB ell d f → DegB ell d g → DegB ell d (xorF f g)
  | 0, _, _, _, _, _ => trivial
  | ell + 1, 0, f, g, ⟨f0, fz⟩, ⟨g0, gz⟩ =>
    ⟨deg_xor ell 0 _ _ f0 g0, zero_ext ell _ _ (dx_xor ell f g) (zero_xor ell _ _ fz gz)⟩
  | ell + 1, d + 1, f, g, ⟨f0, f1⟩, ⟨g0, g1⟩ =>
    ⟨deg_xor ell (d + 1) _ _ f0 g0, deg_ext ell d _ _ (dx_xor ell f g) (deg_xor ell d _ _ f1 g1)⟩

/-- f1 = f0 ⊕ dx f. -/
theorem sh_true (ell : Nat) (f : List Bool → Bool) : Ext ell (xorF (sh false f) (dx f)) (sh true f) :=
  fun x _ => by
    show xor (f (false :: x)) (xor (f (false :: x)) (f (true :: x))) = f (true :: x)
    cases f (false :: x) <;> cases f (true :: x) <;> rfl

theorem deg_sh_true (ell d : Nat) (f : List Bool → Bool) (h : DegB (ell + 1) (d + 1) f) : DegB ell (d + 1) (sh true f) :=
  deg_ext ell (d + 1) _ _ (sh_true ell f) (deg_xor ell (d + 1) _ _ h.1 (deg_mono ell d _ h.2))

/-- counts. -/
theorem cnt_app (f : List Bool → Bool) : ∀ a b : List (List Bool), cntT f (a ++ b) = cntT f a + cntT f b
  | [], b => (Nat.zero_add _).symm
  | w :: a, b => by
    show cntT f (a ++ b) + (match f w with | true => 1 | false => 0) =
      cntT f a + (match f w with | true => 1 | false => 0) + cntT f b
    rw [cnt_app f a b]
    generalize (match f w with | true => 1 | false => 0) = m
    generalize cntT f a = A; generalize cntT f b = B
    lib_nat

theorem cnt_consL (f : List Bool → Bool) (b : Bool) : ∀ l, cntT f (consL b l) = cntT (sh b f) l
  | [] => rfl
  | w :: l => by
    show cntT f (consL b l) + (match f (b :: w) with | true => 1 | false => 0) =
      cntT (sh b f) l + (match f (b :: w) with | true => 1 | false => 0)
    rw [cnt_consL f b l]

theorem cnt_cube_succ (f : List Bool → Bool) (ell : Nat) :
    cntT f (cube (ell + 1)) = cntT (sh false f) (cube ell) + cntT (sh true f) (cube ell) := by
  show cntT f (consL false (cube ell) ++ consL true (cube ell)) = _
  rw [cnt_app, cnt_consL, cnt_consL]

theorem cnt_ext_l (f g : List Bool → Bool) (ell : Nat) (h : Ext ell f g) : ∀ ws, AllLen ell ws → cntT f ws = cntT g ws
  | [], _ => rfl
  | w :: ws, ⟨hw, hs⟩ => by
    show cntT f ws + (match f w with | true => 1 | false => 0) = cntT g ws + (match g w with | true => 1 | false => 0)
    rw [cnt_ext_l f g ell h ws hs, h w hw]

theorem cnt_ext (f g : List Bool → Bool) (ell : Nat) (h : Ext ell f g) : cntT f (cube ell) = cntT g (cube ell) :=
  cnt_ext_l f g ell h (cube ell) (all_cube ell)

theorem any_ext (f g : List Bool → Bool) (ell : Nat) (h : Ext ell f g) (ha : anyB f (cube ell) = true) :
    anyB g (cube ell) = true := by
  have ⟨x, hx, hf⟩ := of_any ell f ha
  exact any_of ell g x hx ((h x hx).symm.trans hf)

theorem any_split (f : List Bool → Bool) (ell : Nat) (h : anyB f (cube (ell + 1)) = true) :
    anyB (sh false f) (cube ell) = true ∨ anyB (sh true f) (cube ell) = true := by
  have ⟨x, hx, hf⟩ := of_any (ell + 1) f h
  match x, hx with
  | false :: y, hy => exact Or.inl (any_of ell _ y (Nat.succ.inj hy) hf)
  | true :: y, hy => exact Or.inr (any_of ell _ y (Nat.succ.inj hy) hf)

theorem xor_false_l (f g : List Bool → Bool) (ell : Nat) (hz : Zero ell f) : Ext ell (xorF f g) g :=
  fun x hx => by show xor (f x) (g x) = g x; rw [hz x hx]; cases g x <;> rfl

theorem xor_false_r (f g : List Bool → Bool) (ell : Nat) (hz : Zero ell g) : Ext ell (xorF f g) f :=
  fun x hx => by show xor (f x) (g x) = f x; rw [hz x hx]; cases f x <;> rfl

theorem dx_ext_r (f : List Bool → Bool) (ell : Nat) (hz : Zero ell (sh false f)) : Ext ell (dx f) (sh true f) :=
  xor_false_l (sh false f) (sh true f) ell hz

theorem dx_ext_l (f : List Bool → Bool) (ell : Nat) (hz : Zero ell (sh true f)) : Ext ell (dx f) (sh false f) :=
  xor_false_r (sh false f) (sh true f) ell hz

theorem zero_of_any (f : List Bool → Bool) (ell : Nat) (h : anyB f (cube ell) = false) : Zero ell f :=
  fun x hx => not_any ell f h x hx

theorem dx_zero_ext (f : List Bool → Bool) (ell : Nat) (hz : Zero ell (dx f)) : Ext ell (sh true f) (sh false f) :=
  fun x hx => by
    have e := hz x hx
    show f (true :: x) = f (false :: x)
    revert e
    show xor (f (false :: x)) (f (true :: x)) = false → f (true :: x) = f (false :: x)
    cases f (false :: x) <;> cases f (true :: x) <;> intro e <;> first | rfl | exact Bool.noConfusion e

theorem pow_succ2 (d : Nat) : 2 ^ (d + 1) = 2 ^ d * 2 := rfl

/-- **Schwartz–Zippel over F_2.** -/
theorem sz_f2 : ∀ (ell d : Nat) (f : List Bool → Bool), DegB ell d f → anyB f (cube ell) = true →
    2 ^ ell ≤ 2 ^ d * cntT f (cube ell)
  | 0, d, f, _, ha => by
    have hf : f [] = true := by
      cases h : f [] with
      | true => rfl
      | false =>
        have e : anyB f (cube 0) = (f [] || false) := rfl
        rw [e, h] at ha; exact Bool.noConfusion ha
    show 1 ≤ 2 ^ d * (0 + (match f [] with | true => 1 | false => 0))
    rw [hf]
    exact Nat.le_trans (LibAccSatParam.one_le_two_pow d) (Nat.le_of_eq (Nat.mul_one _).symm)
  | ell + 1, 0, f, ⟨h0, hz⟩, ha => by
    rw [cnt_cube_succ]
    have e1 := dx_zero_ext f ell hz
    rw [cnt_ext _ _ ell e1]
    have ha0 : anyB (sh false f) (cube ell) = true := by
      cases any_split f ell ha with
      | inl h => exact h
      | inr h => exact any_ext _ _ ell e1 h
    have ih := sz_f2 ell 0 _ h0 ha0
    show 2 ^ ell * 2 ≤ 1 * (cntT (sh false f) (cube ell) + cntT (sh false f) (cube ell))
    rw [Nat.one_mul]
    rw [Nat.one_mul] at ih
    have : 2 ^ ell * 2 = 2 ^ ell + 2 ^ ell := by generalize 2 ^ ell = P; lib_nat
    rw [this]
    exact Nat.add_le_add ih ih
  | ell + 1, d + 1, f, hd, ha => by
    rw [cnt_cube_succ]
    have h0 := hd.1
    have h1 := deg_sh_true ell d f hd
    have hdx := hd.2
    cases hA : anyB (sh false f) (cube ell) with
    | true =>
      cases hB : anyB (sh true f) (cube ell) with
      | true =>
        have i0 := sz_f2 ell (d + 1) _ h0 hA
        have i1 := sz_f2 ell (d + 1) _ h1 hB
        rw [show 2 ^ (ell + 1) = 2 ^ ell + 2 ^ ell by show 2 ^ ell * 2 = _; generalize 2 ^ ell = P; lib_nat, Nat.mul_add]
        exact Nat.add_le_add i0 i1
      | false =>
        have e := dx_ext_l f ell (zero_of_any _ ell hB)
        have idx := sz_f2 ell d _ hdx (any_ext _ _ ell (fun x hx => (e x hx).symm) hA)
        rw [cnt_ext _ _ ell e] at idx
        rw [show 2 ^ (ell + 1) = 2 * 2 ^ ell by show 2 ^ ell * 2 = _; exact Nat.mul_comm _ _, pow_succ2]
        refine Nat.le_trans (Nat.mul_le_mul_left 2 idx) ?_
        refine Nat.le_trans (Nat.le_of_eq ?_) (Nat.mul_le_mul_left _ (Nat.le_add_right _ (cntT (sh true f) (cube ell))))
        generalize 2 ^ d = P; generalize cntT (sh false f) (cube ell) = c; lib_nat
    | false =>
      have hB : anyB (sh true f) (cube ell) = true := by
        cases any_split f ell ha with
        | inl h => rw [hA] at h; exact Bool.noConfusion h
        | inr h => exact h
      have e := dx_ext_r f ell (zero_of_any _ ell hA)
      have idx := sz_f2 ell d _ hdx (any_ext _ _ ell (fun x hx => (e x hx).symm) hB)
      rw [cnt_ext _ _ ell e] at idx
      rw [show 2 ^ (ell + 1) = 2 * 2 ^ ell by show 2 ^ ell * 2 = _; exact Nat.mul_comm _ _, pow_succ2]
      refine Nat.le_trans (Nat.mul_le_mul_left 2 idx) ?_
      refine Nat.le_trans (Nat.le_of_eq ?_) (Nat.mul_le_mul_left _ (Nat.le_add_left _ (cntT (sh false f) (cube ell))))
      generalize 2 ^ d = P; generalize cntT (sh true f) (cube ell) = c; lib_nat

end LibAccEwSZ

#print axioms LibAccEwSZ.ext_sh
#print axioms LibAccEwSZ.ext_dx
#print axioms LibAccEwSZ.zero_ext
#print axioms LibAccEwSZ.deg_ext
#print axioms LibAccEwSZ.zero_sh
#print axioms LibAccEwSZ.zero_dx
#print axioms LibAccEwSZ.deg_zero
#print axioms LibAccEwSZ.deg_mono
#print axioms LibAccEwSZ.xor4
#print axioms LibAccEwSZ.dx_xor
#print axioms LibAccEwSZ.zero_xor
#print axioms LibAccEwSZ.deg_xor
#print axioms LibAccEwSZ.sh_true
#print axioms LibAccEwSZ.deg_sh_true
#print axioms LibAccEwSZ.cnt_app
#print axioms LibAccEwSZ.cnt_consL
#print axioms LibAccEwSZ.cnt_cube_succ
#print axioms LibAccEwSZ.cnt_ext_l
#print axioms LibAccEwSZ.cnt_ext
#print axioms LibAccEwSZ.any_ext
#print axioms LibAccEwSZ.any_split
#print axioms LibAccEwSZ.xor_false_l
#print axioms LibAccEwSZ.xor_false_r
#print axioms LibAccEwSZ.dx_ext_r
#print axioms LibAccEwSZ.dx_ext_l
#print axioms LibAccEwSZ.zero_of_any
#print axioms LibAccEwSZ.dx_zero_ext
#print axioms LibAccEwSZ.pow_succ2
#print axioms LibAccEwSZ.sz_f2
