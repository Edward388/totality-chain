/-
  lib/acc/AccEwDegOps.lean — T46 shared library, P vs NP cell 4 (A3-EW), step A5d2 (Razborov–Smolensky over F_2 in
  the AF form of window 5): the F_2-degree (AccEwSZ.DegB, defined by the first-bit split) of the gate operations.
    constF, deg_const        constants have degree 0
    projB, deg_proj          a coordinate has degree 1
    deg_le                   d ≤ e ⇒ degree d implies degree e
    notF, deg_not            negation keeps the degree
    andF, dx_and, deg_and    product rule dx (f g) = dx f · sh₁ g ⊕ sh₀ f · dx g, so deg (f g) ≤ deg f + deg g
    deg_sh_any               shifting the first bit to 1 keeps the degree
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccEwPrune

namespace LibAccEwDegOps
open LibAccEwSplit LibAccEwHit LibAccEwSZ

def constF (b : Bool) : List Bool → Bool := fun _ => b

theorem deg_const (b : Bool) : ∀ ell, DegB ell 0 (constF b)
  | 0 => trivial
  | ell + 1 => ⟨deg_const b ell, fun x _ => by show xor b b = false; cases b <;> rfl⟩

/-- the i-th coordinate (false past the end). -/
def projB : Nat → List Bool → Bool
  | _, [] => false
  | 0, b :: _ => b
  | i + 1, _ :: x => projB i x

theorem deg_proj : ∀ ell i, DegB ell 1 (projB i)
  | 0, _ => trivial
  | ell + 1, 0 => ⟨deg_zero ell 1 _ (fun _ _ => rfl), deg_ext ell 0 (constF true) _ (fun _ _ => rfl) (deg_const true ell)⟩
  | ell + 1, i + 1 => ⟨deg_ext ell 1 (projB i) _ (fun _ _ => rfl) (deg_proj ell i),
      deg_zero ell 0 _ (fun x _ => by show xor (projB i x) (projB i x) = false; cases projB i x <;> rfl)⟩

theorem deg_le (ell d : Nat) (f : List Bool → Bool) (h : DegB ell d f) : ∀ k, DegB ell (d + k) f
  | 0 => h
  | k + 1 => deg_mono ell (d + k) f (deg_le ell d f h k)

def notF (f : List Bool → Bool) : List Bool → Bool := fun x => !f x

theorem deg_not (ell d : Nat) (f : List Bool → Bool) (h : DegB ell d f) : DegB ell d (notF f) := by
  have h2 : DegB ell d (constF true) := by
    have := deg_le ell 0 (constF true) (deg_const true ell) d
    rw [Nat.zero_add] at this; exact this
  exact deg_ext ell d _ _ (fun x _ => by show xor (f x) true = !f x; cases f x <;> rfl) (deg_xor ell d f _ h h2)

def andF (f g : List Bool → Bool) : List Bool → Bool := fun x => f x && g x

theorem dx_and (ell : Nat) (f g : List Bool → Bool) :
    Ext ell (xorF (andF (dx f) (sh true g)) (andF (sh false f) (dx g))) (dx (andF f g)) := fun x _ => by
  show xor (xor (f (false :: x)) (f (true :: x)) && g (true :: x)) (f (false :: x) && xor (g (false :: x)) (g (true :: x))) =
    xor (f (false :: x) && g (false :: x)) (f (true :: x) && g (true :: x))
  cases f (false :: x) <;> cases f (true :: x) <;> cases g (false :: x) <;> cases g (true :: x) <;> rfl

theorem zero_andl (ell : Nat) (f g : List Bool → Bool) (h : Zero ell f) : Zero ell (andF f g) :=
  fun x hx => by show (f x && g x) = false; rw [h x hx]; rfl

theorem zero_andr (ell : Nat) (f g : List Bool → Bool) (h : Zero ell g) : Zero ell (andF f g) :=
  fun x hx => by show (f x && g x) = false; rw [h x hx]; cases f x <;> rfl

theorem deg_sh_any (ell e : Nat) (g : List Bool → Bool) (h : DegB (ell + 1) e g) : DegB ell e (sh true g) :=
  match e, h with
  | 0, h => deg_ext ell 0 _ _ (fun x hx => ((dx_zero_ext g ell h.2) x hx).symm) h.1
  | e + 1, h => deg_sh_true ell e g h

/-- **Product rule: degrees add.** -/
theorem deg_and : ∀ (ell d e : Nat) (f g : List Bool → Bool), DegB ell d f → DegB ell e g → DegB ell (d + e) (andF f g)
  | 0, _, _, _, _, _, _ => trivial
  | ell + 1, 0, 0, f, g, hf, hg => by
    show DegB ell 0 (sh false (andF f g)) ∧ Zero ell (dx (andF f g))
    refine ⟨deg_ext ell 0 (andF (sh false f) (sh false g)) _ (fun _ _ => rfl) (deg_and ell 0 0 _ _ hf.1 hg.1), ?_⟩
    exact zero_ext ell _ _ (dx_and ell f g) (zero_xor ell _ _ (zero_andl ell _ _ hf.2) (zero_andr ell _ _ hg.2))
  | ell + 1, d + 1, 0, f, g, hf, hg => by
    show DegB ell (d + 1) (sh false (andF f g)) ∧ DegB ell d (dx (andF f g))
    refine ⟨deg_ext ell (d + 1) (andF (sh false f) (sh false g)) _ (fun _ _ => rfl) (deg_and ell (d + 1) 0 _ _ hf.1 hg.1), ?_⟩
    refine deg_ext ell d _ _ (dx_and ell f g) (deg_xor ell d _ _ ?_ ?_)
    · exact deg_and ell d 0 _ _ hf.2 (deg_sh_any ell 0 g hg)
    · exact deg_zero ell d _ (zero_andr ell _ _ hg.2)
  | ell + 1, 0, e + 1, f, g, hf, hg => by
    rw [Nat.zero_add]
    show DegB ell (e + 1) (sh false (andF f g)) ∧ DegB ell e (dx (andF f g))
    have h1 := deg_and ell 0 (e + 1) _ _ hf.1 hg.1
    rw [Nat.zero_add] at h1
    refine ⟨deg_ext ell (e + 1) (andF (sh false f) (sh false g)) _ (fun _ _ => rfl) h1, ?_⟩
    refine deg_ext ell e _ _ (dx_and ell f g) (deg_xor ell e _ _ ?_ ?_)
    · exact deg_zero ell e _ (zero_andl ell _ _ hf.2)
    · have h2 := deg_and ell 0 e _ _ hf.1 hg.2
      rw [Nat.zero_add] at h2; exact h2
  | ell + 1, d + 1, e + 1, f, g, hf, hg => by
    have q : d + 1 + (e + 1) = d + e + 1 + 1 := by lib_nat
    rw [q]
    show DegB ell (d + e + 1 + 1) (sh false (andF f g)) ∧ DegB ell (d + e + 1) (dx (andF f g))
    have h1 := deg_and ell (d + 1) (e + 1) _ _ hf.1 hg.1
    rw [q] at h1
    refine ⟨deg_ext ell _ (andF (sh false f) (sh false g)) _ (fun _ _ => rfl) h1, ?_⟩
    refine deg_ext ell _ _ _ (dx_and ell f g) (deg_xor ell _ _ _ ?_ ?_)
    · exact deg_and ell d (e + 1) _ _ hf.2 (deg_sh_true ell e g hg)
    · have h2 := deg_and ell (d + 1) e _ _ hf.1 hg.2
      have q2 : d + 1 + e = d + e + 1 := by lib_nat
      rw [q2] at h2; exact h2

end LibAccEwDegOps

#print axioms LibAccEwDegOps.deg_const
#print axioms LibAccEwDegOps.deg_proj
#print axioms LibAccEwDegOps.deg_le
#print axioms LibAccEwDegOps.deg_not
#print axioms LibAccEwDegOps.dx_and
#print axioms LibAccEwDegOps.zero_andl
#print axioms LibAccEwDegOps.zero_andr
#print axioms LibAccEwDegOps.deg_sh_any
#print axioms LibAccEwDegOps.deg_and
