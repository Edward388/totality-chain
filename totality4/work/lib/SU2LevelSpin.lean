/-
  lib/SU2LevelSpin.lean — T46 shared library: the level 2 count of genus g is the number of even quadratic forms
  (spin structures of Arf invariant 0) on a 2g-dimensional space over the field with two elements.
    sp g           all lists of g pairs of bits (vectors of length 2g)
    qf s v         Σ (x_i y_i + a_i x_i + b_i y_i) mod 2 for s = (a_i, b_i), v = (x_i, y_i)
    arf s          Σ a_i b_i mod 2
    zeros          the form s has Hp 2 g 0 0 zeros if arf s = 0 and Hp 2 g 2 0 zeros if arf s = 1
    even_forms     #{s : arf s = 0} = Zg 2 g;   odd_forms   #{s : arf s = 1} = Hp 2 g 2 0
    zeros_even     2 #{v : qf s v = 0} = 4^g + 2^g for arf s = 0;   zeros_odd   ... + 2^g = 4^g for arf s = 1
    spin_check     spot checks
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.SU2LevelLow

namespace LibSU2LevelSpin
open LibSU2LevelHandle LibSU2LevelLow

def cnt {A : Type} (p : A → Bool) : List A → Nat
  | [] => 0
  | a :: l => cond (p a) 1 0 + cnt p l

theorem cnt_app {A : Type} (p : A → Bool) : ∀ l m : List A, cnt p (l ++ m) = cnt p l + cnt p m
  | [], m => (Nat.zero_add _).symm
  | a :: l, m => by show cond (p a) 1 0 + cnt p (l ++ m) = cond (p a) 1 0 + cnt p l + cnt p m; rw [cnt_app p l m, Nat.add_assoc]

theorem cnt_map {A B : Type} (p : B → Bool) (f : A → B) : ∀ l : List A, cnt p (l.map f) = cnt (fun a => p (f a)) l
  | [] => rfl
  | a :: l => congrArg (cond (p (f a)) 1 0 + ·) (cnt_map p f l)

theorem cnt_congr {A : Type} (p q : A → Bool) (h : ∀ a, p a = q a) : ∀ l, cnt p l = cnt q l
  | [] => rfl
  | a :: l => by show cond (p a) 1 0 + cnt p l = cond (q a) 1 0 + cnt q l; rw [h a, cnt_congr p q h l]

/-- Sum of two bits. -/
def ad2 : Bool → Bool → Bool
  | true => fun b => !b
  | false => fun b => b

abbrev Pr := Bool × Bool

/-- All vectors of length 2g, as lists of g pairs. -/
def sp : Nat → List (List Pr)
  | 0 => [[]]
  | g + 1 => (sp g).map (fun v => (false, false) :: v) ++ ((sp g).map (fun v => (true, false) :: v)
      ++ ((sp g).map (fun v => (false, true) :: v) ++ (sp g).map (fun v => (true, true) :: v)))

def qf : List Pr → List Pr → Bool
  | [] => fun _ => false
  | (a, b) :: s => fun v => match v with
    | [] => false
    | (x, y) :: v => ad2 (ad2 (x && y) (ad2 (a && x) (b && y))) (qf s v)

def arf : List Pr → Bool
  | [] => false
  | (a, b) :: s => ad2 (a && b) (arf s)

theorem cnt_sp (p : List Pr → Bool) (g : Nat) : cnt p (sp (g + 1)) = cnt (fun v => p ((false, false) :: v)) (sp g)
    + (cnt (fun v => p ((true, false) :: v)) (sp g) + (cnt (fun v => p ((false, true) :: v)) (sp g) + cnt (fun v => p ((true, true) :: v)) (sp g))) := by
  show cnt p (_ ++ (_ ++ (_ ++ _))) = _
  rw [cnt_app, cnt_app, cnt_app, cnt_map, cnt_map, cnt_map, cnt_map]

theorem not_not' (b : Bool) : (!(!b)) = b := by cases b <;> rfl

/-- **Zeros and ones of every quadratic form.** -/
theorem zeros : ∀ s : List Pr,
    cnt (fun v => !(qf s v)) (sp s.length) = cond (arf s) (Hp 2 s.length 2 0) (Hp 2 s.length 0 0) ∧
    cnt (fun v => qf s v) (sp s.length) = cond (arf s) (Hp 2 s.length 0 0) (Hp 2 s.length 2 0)
  | [] => ⟨rfl, rfl⟩
  | (a, b) :: s => by
    have ih := zeros s
    have st := two_step s.length
    have nn : cnt (fun v => !(!(qf s v))) (sp s.length) = cnt (fun v => qf s v) (sp s.length) :=
      cnt_congr _ _ (fun v => not_not' (qf s v)) _
    show cnt _ (sp (s.length + 1)) = cond _ (Hp 2 (s.length + 1) 2 0) (Hp 2 (s.length + 1) 0 0) ∧
      cnt _ (sp (s.length + 1)) = cond _ (Hp 2 (s.length + 1) 0 0) (Hp 2 (s.length + 1) 2 0)
    rw [cnt_sp, cnt_sp, st.1, st.2]
    have i1 := ih.1; have i2 := ih.2
    generalize Hp 2 s.length 0 0 = x at i1 i2 ⊢; generalize Hp 2 s.length 2 0 = y at i1 i2 ⊢
    cases a <;> cases b
    · show cnt (fun v => !(qf s v)) _ + (cnt (fun v => !(qf s v)) _ + (cnt (fun v => !(qf s v)) _ + cnt (fun v => !(!(qf s v))) _)) = cond (arf s) _ _ ∧
        cnt (fun v => qf s v) _ + (cnt (fun v => qf s v) _ + (cnt (fun v => qf s v) _ + cnt (fun v => !(qf s v)) _)) = cond (arf s) _ _
      rw [nn, i1, i2]; cases arf s <;> (dsimp only [cond, Bool.not_true, Bool.not_false, not]; exact ⟨by lib_nat, by lib_nat⟩)
    · show cnt (fun v => !(qf s v)) _ + (cnt (fun v => !(qf s v)) _ + (cnt (fun v => !(!(qf s v))) _ + cnt (fun v => !(qf s v)) _)) = cond (arf s) _ _ ∧
        cnt (fun v => qf s v) _ + (cnt (fun v => qf s v) _ + (cnt (fun v => !(qf s v)) _ + cnt (fun v => qf s v) _)) = cond (arf s) _ _
      rw [nn, i1, i2]; cases arf s <;> (dsimp only [cond, Bool.not_true, Bool.not_false, not]; exact ⟨by lib_nat, by lib_nat⟩)
    · show cnt (fun v => !(qf s v)) _ + (cnt (fun v => !(!(qf s v))) _ + (cnt (fun v => !(qf s v)) _ + cnt (fun v => !(qf s v)) _)) = cond (arf s) _ _ ∧
        cnt (fun v => qf s v) _ + (cnt (fun v => !(qf s v)) _ + (cnt (fun v => qf s v) _ + cnt (fun v => qf s v) _)) = cond (arf s) _ _
      rw [nn, i1, i2]; cases arf s <;> (dsimp only [cond, Bool.not_true, Bool.not_false, not]; exact ⟨by lib_nat, by lib_nat⟩)
    · show cnt (fun v => !(qf s v)) _ + (cnt (fun v => !(!(qf s v))) _ + (cnt (fun v => !(!(qf s v))) _ + cnt (fun v => !(!(qf s v))) _)) = cond (!(arf s)) _ _ ∧
        cnt (fun v => qf s v) _ + (cnt (fun v => !(qf s v)) _ + (cnt (fun v => !(qf s v)) _ + cnt (fun v => !(qf s v)) _)) = cond (!(arf s)) _ _
      rw [nn, i1, i2]; cases arf s <;> (dsimp only [cond, Bool.not_true, Bool.not_false, not]; exact ⟨by lib_nat, by lib_nat⟩)

theorem forms : ∀ g, cnt (fun s => !(arf s)) (sp g) = Hp 2 g 0 0 ∧ cnt arf (sp g) = Hp 2 g 2 0
  | 0 => ⟨rfl, rfl⟩
  | g + 1 => by
    have ih := forms g
    have nn : cnt (fun v => !(!(arf v))) (sp g) = cnt arf (sp g) := cnt_congr _ _ (fun v => not_not' (arf v)) _
    rw [cnt_sp, cnt_sp, (two_step g).1, (two_step g).2]
    show cnt (fun s => !(arf s)) _ + (cnt (fun s => !(arf s)) _ + (cnt (fun s => !(arf s)) _ + cnt (fun s => !(!(arf s))) _)) = _ ∧
      cnt arf _ + (cnt arf _ + (cnt arf _ + cnt (fun s => !(arf s)) _)) = _
    rw [nn, ih.1, ih.2]; exact ⟨by lib_nat, by lib_nat⟩

/-- **The level 2 count is the number of even spin structures.** -/
theorem even_forms (g : Nat) : cnt (fun s => !(arf s)) (sp g) = Zg 2 g := (forms g).1

theorem odd_forms (g : Nat) : cnt arf (sp g) = Hp 2 g 2 0 := (forms g).2

/-- **An even form has 2^(g-1) (2^g + 1) zeros.** -/
theorem zeros_even (s : List Pr) (h : arf s = false) :
    cnt (fun v => !(qf s v)) (sp s.length) + cnt (fun v => !(qf s v)) (sp s.length) = 4 ^ s.length + 2 ^ s.length := by
  rw [(zeros s).1, h]; exact Zg_two s.length

/-- **An odd form has 2^(g-1) (2^g - 1) zeros.** -/
theorem zeros_odd (s : List Pr) (h : arf s = true) :
    cnt (fun v => !(qf s v)) (sp s.length) + cnt (fun v => !(qf s v)) (sp s.length) + 2 ^ s.length = 4 ^ s.length := by
  rw [(zeros s).1, h, ← two_sum s.length, two_diff s.length]
  show Hp 2 s.length 2 0 + Hp 2 s.length 2 0 + _ = _
  generalize Hp 2 s.length 2 0 = y; generalize 2 ^ s.length = p; lib_nat

/-- **Spot checks.** -/
theorem spin_check : cnt (fun s => !(arf s)) (sp 2) = 10 ∧ cnt arf (sp 2) = 6 ∧
    cnt (fun v => !(qf [(true, true), (false, false)] v)) (sp 2) = 6 := by decide

end LibSU2LevelSpin

#print axioms LibSU2LevelSpin.cnt_app
#print axioms LibSU2LevelSpin.cnt_map
#print axioms LibSU2LevelSpin.cnt_congr
#print axioms LibSU2LevelSpin.cnt_sp
#print axioms LibSU2LevelSpin.not_not'
#print axioms LibSU2LevelSpin.zeros
#print axioms LibSU2LevelSpin.forms
#print axioms LibSU2LevelSpin.even_forms
#print axioms LibSU2LevelSpin.odd_forms
#print axioms LibSU2LevelSpin.zeros_even
#print axioms LibSU2LevelSpin.zeros_odd
#print axioms LibSU2LevelSpin.spin_check
