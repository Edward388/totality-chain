/-
  lib/acc/AccEwShift.lean — T46 shared library, P vs NP cell 4 (A3-EW), attack A5d: hitting a circuit that is only
  approximated by a low-degree polynomial. Shifts x ↦ r ⊕ x keep the F_2-degree; a shifted low-weight set r ⊕ lw hits
  the circuit C as soon as it avoids the points where C and its approximation P differ.
    xorW, xor_len               bitwise ⊕ of words
    deg_shift                   DegB ell d f, |r| = ell ⇒ DegB ell d (x ↦ f (r ⊕ x))
    shiftL, shift_all           r ⊕ every word of a list
    approx_hit                  DegB ell D P, P true somewhere, C = P outside Err, no r ⊕ w (w ∈ lw ell D) in Err
                                ⇒ C true on some word of shiftL r (lw ell D)
  Remaining target (A5d): choose r without knowing Err; a union bound gives a good r when |lw|·|Err| < 2^ell.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccEwLowWt

namespace LibAccEwShift
open LibAccEwSplit LibAccEwHit LibAccEwAvg LibAccEwSZ LibAccEwLowWt

/-- bitwise xor (the shorter length). -/
def xorW : List Bool → List Bool → List Bool
  | [], _ => []
  | _ :: _, [] => []
  | a :: r, b :: x => xor a b :: xorW r x

theorem xor_len : ∀ (r x : List Bool), r.length = x.length → (xorW r x).length = x.length
  | [], [], _ => rfl
  | [], _ :: _, h => Nat.noConfusion h
  | _ :: _, [], h => Nat.noConfusion h
  | _ :: r, _ :: x, h => congrArg (· + 1) (xor_len r x (Nat.succ.inj h))

def shiftF (r : List Bool) (f : List Bool → Bool) : List Bool → Bool := fun x => f (xorW r x)

theorem xor_false (b : Bool) : xor false b = b := by cases b <;> rfl
theorem xor_true (b : Bool) : xor true b = !b := by cases b <;> rfl

theorem sh_shift (ell : Nat) (a : Bool) (r : List Bool) (f : List Bool → Bool) (c : Bool) :
    Ext ell (sh c (shiftF (a :: r) f)) (shiftF r (sh (xor a c) f)) := fun _ _ => rfl

theorem dx_shift (ell : Nat) (a : Bool) (r : List Bool) (f : List Bool → Bool) :
    Ext ell (dx (shiftF (a :: r) f)) (shiftF r (dx f)) := fun x _ => by
  show xor (f (xor a false :: xorW r x)) (f (xor a true :: xorW r x)) = xor (f (false :: xorW r x)) (f (true :: xorW r x))
  cases a
  · rfl
  · show xor (f (true :: xorW r x)) (f (false :: xorW r x)) = xor (f (false :: xorW r x)) (f (true :: xorW r x))
    cases f (true :: xorW r x) <;> cases f (false :: xorW r x) <;> rfl

theorem zero_shift (ell : Nat) (r : List Bool) (hr : r.length = ell) (g : List Bool → Bool) (hz : Zero ell g) :
    Zero ell (shiftF r g) := fun x hx => hz (xorW r x) ((xor_len r x (hr.trans hx.symm)).trans hx)

/-- **Shifts keep the degree.** -/
theorem deg_shift : ∀ (ell d : Nat) (r : List Bool) (f : List Bool → Bool), r.length = ell → DegB ell d f →
    DegB ell d (shiftF r f)
  | 0, _, _, _, _, _ => trivial
  | _ + 1, _, [], _, hr, _ => Nat.noConfusion hr
  | ell + 1, 0, a :: r, f, hr, ⟨h0, hz⟩ => by
    have hr' : r.length = ell := Nat.succ.inj hr
    have hsh : DegB ell 0 (sh (xor a false) f) := by
      cases a
      · exact h0
      · exact deg_ext ell 0 _ _ (fun x _ => rfl) (deg_ext ell 0 _ _ (fun x hx => ((dx_zero_ext f ell hz) x hx).symm) h0)
    exact ⟨deg_ext ell 0 _ _ (fun x hx => ((sh_shift ell a r f false) x hx).symm) (deg_shift ell 0 r _ hr' hsh),
      zero_ext ell _ _ (fun x hx => ((dx_shift ell a r f) x hx).symm) (zero_shift ell r hr' _ hz)⟩
  | ell + 1, d + 1, a :: r, f, hr, hd => by
    have hr' : r.length = ell := Nat.succ.inj hr
    have hsh : DegB ell (d + 1) (sh (xor a false) f) := by
      cases a
      · exact hd.1
      · exact deg_sh_true ell d f hd
    exact ⟨deg_ext ell (d + 1) _ _ (fun x hx => ((sh_shift ell a r f false) x hx).symm) (deg_shift ell (d + 1) r _ hr' hsh),
      deg_ext ell d _ _ (fun x hx => ((dx_shift ell a r f) x hx).symm) (deg_shift ell d r _ hr' hd.2)⟩

/-- shift every word. -/
def shiftL (r : List Bool) : List (List Bool) → List (List Bool)
  | [] => []
  | w :: ws => xorW r w :: shiftL r ws

theorem any_shift (C : List Bool → Bool) (r : List Bool) : ∀ ws, anyB C (shiftL r ws) = anyB (shiftF r C) ws
  | [] => rfl
  | w :: ws => by
    show (C (xorW r w) || anyB C (shiftL r ws)) = (C (xorW r w) || anyB (shiftF r C) ws)
    rw [any_shift C r ws]

/-- no word of the list lands in Err after the shift. -/
def Avoids (Err : List Bool → Bool) (r : List Bool) : List (List Bool) → Prop
  | [] => True
  | w :: ws => Err (xorW r w) = false ∧ Avoids Err r ws

theorem any_agree (C P : List Bool → Bool) (Err : List Bool → Bool) (hA : ∀ x, Err x = false → C x = P x)
    (r : List Bool) : ∀ ws, Avoids Err r ws → anyB (shiftF r P) ws = true → anyB (shiftF r C) ws = true
  | [], _, h => h
  | w :: ws, ⟨he, hs⟩, h => by
    show (C (xorW r w) || anyB (shiftF r C) ws) = true
    have h' : (P (xorW r w) || anyB (shiftF r P) ws) = true := h
    rw [hA _ he]
    cases hp : P (xorW r w) with
    | true => rfl
    | false =>
      rw [hp] at h'
      show (false || anyB (shiftF r C) ws) = true
      exact any_agree C P Err hA r ws hs h'

/-- **The shifted low-weight set hits C when it avoids the approximation errors.** -/
theorem approx_hit (ell D : Nat) (C P Err : List Bool → Bool) (r : List Bool) (hr : r.length = ell)
    (hP : DegB ell D P) (hnz : anyB (shiftF r P) (cube ell) = true) (hA : ∀ x, Err x = false → C x = P x)
    (hav : Avoids Err r (lw ell D)) : anyB C (shiftL r (lw ell D)) = true := by
  rw [any_shift]
  exact any_agree C P Err hA r _ hav (lowwt_hit ell D _ (deg_shift ell D r P hr hP) hnz)

end LibAccEwShift

#print axioms LibAccEwShift.xor_len
#print axioms LibAccEwShift.xor_false
#print axioms LibAccEwShift.xor_true
#print axioms LibAccEwShift.sh_shift
#print axioms LibAccEwShift.dx_shift
#print axioms LibAccEwShift.zero_shift
#print axioms LibAccEwShift.deg_shift
#print axioms LibAccEwShift.any_shift
#print axioms LibAccEwShift.any_agree
#print axioms LibAccEwShift.approx_hit
