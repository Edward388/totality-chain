/-
  lib/acc/AccIdTest.lean — T46 shared library, P vs NP cell 4 (A3-EW), PCP soundness algebra (P3, interpolation
  test): the low-degree test without line tables. Fix D+1 distinct nodes ts. For a function f on points, a base x,
  a direction h and a parameter t0, the interpolation corrV of the values f (x + t_i h) at t0 (Lagrange weights
  lagB) is compared with f (x + t0 h). PassAll says f passes every test (x, h of equal length). Then f is a
  polynomial with at most D+1 coefficients on every line (line_poly), in particular on every axis-parallel line
  (aff_axis, pass_sub, pass_axlow), so f equals a polynomial in several variables with degree at most D in every
  variable (id_test_poly, by axis_poly).
    corrV, PassAll, corrV_congr, corrV_sumR, line_poly, zl, len_zl, aff_zero, aff_axis, aff_cons0, pass_sub, pass_axlow,
    id_test_poly
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccMarkov

namespace LibAccIdTest
open DetChain LibRing LibPoly LibKumTower LibAccMultiLine LibAccMPLin LibAccFFInterp LibAccAxisPoly LibAccAffBij

variable {R : Type} (F : FFData R)

/-- Interpolation at t0 of the values v t_i over the nodes l (weights from the full node list ts). -/
def corrV (ts : List R) (v : R → R) (t0 : R) : List R → R
  | [] => F.K.zero
  | ti :: l => F.K.add (F.K.mul (ev F.K (lagB F ts ti) t0) (v ti)) (corrV ts v t0 l)

/-- f passes every interpolation test. -/
def PassAll (ts : List R) (f : List R → R) : Prop :=
  ∀ x h : List R, x.length = h.length → ∀ t0 : R, f (aff F x t0 h) = corrV F ts (fun s => f (aff F x s h)) t0 ts

theorem corrV_congr (ts : List R) (v w : R → R) (t0 : R) (hv : ∀ s, v s = w s) :
    ∀ l : List R, corrV F ts v t0 l = corrV F ts w t0 l
  | [] => rfl
  | ti :: l => by
    show F.K.add (F.K.mul (ev F.K (lagB F ts ti) t0) (v ti)) (corrV F ts v t0 l) =
      F.K.add (F.K.mul (ev F.K (lagB F ts ti) t0) (w ti)) (corrV F ts w t0 l)
    rw [hv ti, corrV_congr ts v w t0 hv l]

theorem corrV_sumR (ts : List R) (v : R → R) (t0 : R) : ∀ l : List R,
    corrV F ts v t0 l = sumR F.K 0 t0 [] (l.map (fun ti => ((lagB F ts ti, v ti) : List R × MP R 0)))
  | [] => rfl
  | ti :: l => by
    show _ = F.K.add (F.K.mul (ev F.K (lagB F ts ti) t0) (v ti)) _
    rw [← corrV_sumR ts v t0 l]
    rfl

/-- **Passing all tests: a polynomial on every line.** -/
theorem line_poly (D : Nat) (ts : List R) (hn : ts.length = D + 1) (f : List R → R) (hf : PassAll F ts f)
    (x h : List R) (hl : x.length = h.length) :
    ∃ p : List R, p.length ≤ D + 1 ∧ ∀ s, f (aff F x s h) = ev F.K p s := by
  let lps : List (List R × MP R 0) := ts.map (fun ti => ((lagB F ts ti, f (aff F x ti h)) : List R × MP R 0))
  refine ⟨sumLift F.K 0 lps, (deg_sumLift F.K D 0 lps (allD_map (fun _ => True) _ _
    (fun ti _ => ⟨len_lagB F D ts hn ti, trivial⟩) ts (allD_of _ ts (fun _ _ => trivial)))).1, fun s => ?_⟩
  rw [hf x h hl s, corrV_sumR]
  exact (evM_sumLift F.K 0 s [] lps).symm.trans (evM_one F _ s)

/-- Zero vector of the same length. -/
def zl (xr : List R) : List R := xr.map (fun _ => F.K.zero)

theorem len_zl : ∀ xr : List R, (zl F xr).length = xr.length
  | [] => rfl
  | _ :: xr => congrArg (· + 1) (len_zl xr)

theorem aff_zero (s : R) : ∀ xr : List R, aff F xr s (zl F xr) = xr
  | [] => rfl
  | y :: xr => by
    show F.K.add y (F.K.mul s F.K.zero) :: aff F xr s (zl F xr) = y :: xr
    rw [aff_zero s xr]
    have e : F.K.add y (F.K.mul s F.K.zero) = y := by lib_ring
    rw [e]

theorem aff_axis (a : R) (xr : List R) : aff F (F.K.zero :: xr) a (F.K.one :: zl F xr) = a :: xr := by
  show F.K.add F.K.zero (F.K.mul a F.K.one) :: aff F xr a (zl F xr) = a :: xr
  rw [aff_zero]
  have e : F.K.add F.K.zero (F.K.mul a F.K.one) = a := by lib_ring
  rw [e]

theorem aff_cons0 (a s : R) (x h : List R) : aff F (a :: x) s (F.K.zero :: h) = a :: aff F x s h := by
  show F.K.add a (F.K.mul s F.K.zero) :: aff F x s h = a :: aff F x s h
  have e : F.K.add a (F.K.mul s F.K.zero) = a := by lib_ring
  rw [e]

theorem pass_sub (ts : List R) (f : List R → R) (hf : PassAll F ts f) (a : R) :
    PassAll F ts (fun xr => f (a :: xr)) := fun x h hl t0 => by
  have h1 := hf (a :: x) (F.K.zero :: h) (congrArg (· + 1) hl) t0
  rw [aff_cons0] at h1
  show f (a :: aff F x t0 h) = _
  rw [h1]
  exact corrV_congr F ts _ _ t0 (fun s => by show f (aff F (a :: x) s (F.K.zero :: h)) = f (a :: aff F x s h); rw [aff_cons0]) ts

theorem pass_axlow (D : Nat) (ts : List R) (hn : ts.length = D + 1) :
    ∀ (k : Nat) (f : List R → R), PassAll F ts f → AxLow F D k f
  | 0, _, _ => trivial
  | k + 1, f, hf => ⟨fun xr => match line_poly F D ts hn f hf (F.K.zero :: xr) (F.K.one :: zl F xr)
        (by show xr.length + 1 = (zl F xr).length + 1; rw [len_zl]) with
      | ⟨p, hp, hv⟩ => ⟨p, hp, fun a => by rw [← aff_axis F a xr]; exact hv a⟩,
    fun a => pass_axlow D ts hn k _ (pass_sub F ts f hf a)⟩

/-- **A function passing every interpolation test is a polynomial of degree at most D in every variable.** -/
theorem id_test_poly (D : Nat) (ts : List R) (hd : Dist ts) (hn : ts.length = D + 1) (m : Nat) (f : List R → R)
    (hf : PassAll F ts f) : ∃ P : MP R m, DegLe D m P ∧ ∀ x : List R, x.length = m → f x = evM F.K m P x :=
  axis_poly F D ts hd hn m f (pass_axlow F D ts hn m f hf)

end LibAccIdTest

#print axioms LibAccIdTest.corrV_congr
#print axioms LibAccIdTest.corrV_sumR
#print axioms LibAccIdTest.line_poly
#print axioms LibAccIdTest.len_zl
#print axioms LibAccIdTest.aff_zero
#print axioms LibAccIdTest.aff_axis
#print axioms LibAccIdTest.aff_cons0
#print axioms LibAccIdTest.pass_sub
#print axioms LibAccIdTest.pass_axlow
#print axioms LibAccIdTest.id_test_poly
