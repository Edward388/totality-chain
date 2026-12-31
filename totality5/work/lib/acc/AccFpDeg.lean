/-
  lib/acc/AccFpDeg.lean — T46 shared library, P vs NP cell 5' (round 252, route (ii) for a general prime p): functions
  on {0,1}^ell that are ±1-multilinear polynomials of degree ≤ d modulo an integer p (DegTp p ell d g), the p-analogue
  of AccF3Deg.DegT. Congruence modulo p (CongM) is an equivalence compatible with + and ·; DegTp is closed under
  constants, sums, products (degrees add), powers (degree × exponent: degTp_pow), raising the degree and congruent
  changes, and for odd p = 2h − 1 every coordinate indicator has degree 1 (degTp_var: [x_i] ≡ h − h·y_i mod p).
    CongM, cm_refl, cm_symm, cm_trans, cm_add, cm_mul, DegTp, degTp_const, degTp_add, degTp_mul, degTp_mono, degTp_ext,
    degTp_var, powI, degTp_pow
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccF3Deg

namespace LibAccFpDeg
open LibAccYBasis LibAccYDeg LibAccF3Deg LibAccModOrQ LibAccEwDegOps

def CongM (p : Int) (a b : Int) : Prop := ∃ k : Int, a - b = p * k

theorem cm_refl (p a : Int) : CongM p a a := ⟨0, by lib_int⟩

theorem cm_symm {p a b : Int} (h : CongM p a b) : CongM p b a :=
  match h with
  | ⟨k, e⟩ => ⟨-k, by
      have : b - a = -(a - b) := by lib_int
      rw [this, e]; lib_int⟩

theorem cm_trans {p a b c : Int} (h1 : CongM p a b) (h2 : CongM p b c) : CongM p a c :=
  match h1, h2 with
  | ⟨k, e1⟩, ⟨l, e2⟩ => ⟨k + l, by
      have : a - c = (a - b) + (b - c) := by lib_int
      rw [this, e1, e2]; lib_int⟩

theorem cm_add {p a b c d : Int} (h1 : CongM p a b) (h2 : CongM p c d) : CongM p (a + c) (b + d) :=
  match h1, h2 with
  | ⟨k, e1⟩, ⟨l, e2⟩ => ⟨k + l, by
      have : a + c - (b + d) = (a - b) + (c - d) := by lib_int
      rw [this, e1, e2]; lib_int⟩

theorem cm_mul {p a b c d : Int} (h1 : CongM p a b) (h2 : CongM p c d) : CongM p (a * c) (b * d) :=
  match h1, h2 with
  | ⟨k, e1⟩, ⟨l, e2⟩ => ⟨k * c + b * l, by
      have : a * c - b * d = (a - b) * c + b * (c - d) := by lib_int
      rw [this, e1, e2]; lib_int⟩

/-- g is a ±1-multilinear polynomial of degree ≤ d modulo p on {0,1}^ell. -/
def DegTp (p : Int) (ell d : Nat) (g : List Bool → Int) : Prop :=
  ∃ P : YP ell, Deg ell d P ∧ ∀ y : List Bool, y.length = ell → CongM p (evL ell P y) (g y)

theorem degTp_const (p : Int) (ell : Nat) (c : Int) : DegTp p ell 0 (fun _ => c) :=
  ⟨constP c ell, deg_const c ell, fun y hy => by rw [ev_const c ell y hy]; exact cm_refl p c⟩

theorem degTp_add {p : Int} {ell d : Nat} {f g : List Bool → Int} (hf : DegTp p ell d f) (hg : DegTp p ell d g) :
    DegTp p ell d (fun y => f y + g y) := by
  obtain ⟨P, dP, cP⟩ := hf
  obtain ⟨Q, dQ, cQ⟩ := hg
  exact ⟨addP ell P Q, deg_add ell d P Q dP dQ, fun y hy => by rw [ev_add]; exact cm_add (cP y hy) (cQ y hy)⟩

theorem degTp_mul {p : Int} {ell d e : Nat} {f g : List Bool → Int} (hf : DegTp p ell d f) (hg : DegTp p ell e g) :
    DegTp p ell (d + e) (fun y => f y * g y) := by
  obtain ⟨P, dP, cP⟩ := hf
  obtain ⟨Q, dQ, cQ⟩ := hg
  exact ⟨mulP ell P Q, deg_mul ell d e P Q dP dQ, fun y hy => by rw [ev_mul]; exact cm_mul (cP y hy) (cQ y hy)⟩

theorem degTp_mono {p : Int} {ell d : Nat} {g : List Bool → Int} (h : DegTp p ell d g) : ∀ n, DegTp p ell (d + n) g
  | 0 => h
  | n + 1 => match degTp_mono h n with
    | ⟨P, dP, cP⟩ => ⟨P, deg_mono ell (d + n) P dP, cP⟩

theorem degTp_ext {p : Int} {ell d : Nat} {f g : List Bool → Int} (h : ∀ y, y.length = ell → CongM p (f y) (g y))
    (hf : DegTp p ell d f) : DegTp p ell d g := by
  obtain ⟨P, dP, cP⟩ := hf
  exact ⟨P, dP, fun y hy => cm_trans (cP y hy) (h y hy)⟩

/-- **coordinate indicators have degree 1 modulo an odd p = 2h − 1.** -/
theorem degTp_var (h : Int) (ell i : Nat) (hi : i < ell) : DegTp (2 * h - 1) ell 1 (fun y => i3 (projB i y)) := by
  refine ⟨addP ell (constP h ell) (smul (-h) ell (varY ell i)), ?_, fun y hy => ?_⟩
  · have h0 := deg_mono ell 0 _ (deg_const h ell)
    have h1 : Deg ell 1 (smul (-h) ell (varY ell i)) := smul_deg (-h) ell 1 _ (deg_varY ell i)
    exact deg_add ell 1 _ _ h0 h1
  · show CongM (2 * h - 1) (evL ell (addP ell (constP h ell) (smul (-h) ell (varY ell i))) y) (i3 (projB i y))
    rw [ev_add, ev_const h ell y hy, ev_smul, ev_varY ell i y hy hi]
    generalize projB i y = b
    match b with
    | false => exact ⟨0, by show h + -h * 1 - 0 = (2 * h - 1) * 0; lib_int⟩
    | true => exact ⟨1, by show h + -h * -1 - 1 = (2 * h - 1) * 1; lib_int⟩

def powI (v : Int) : Nat → Int
  | 0 => 1
  | n + 1 => powI v n * v

/-- **powers multiply the degree.** -/
theorem degTp_pow {p : Int} {ell d : Nat} {g : List Bool → Int} (hg : DegTp p ell d g) :
    ∀ n, DegTp p ell (d * n) (fun y => powI (g y) n)
  | 0 => degTp_const p ell 1
  | n + 1 => by
    have h := degTp_mul (degTp_pow hg n) hg
    have e : d * n + d = d * (n + 1) := by lib_nat
    rw [e] at h
    exact h

end LibAccFpDeg

#print axioms LibAccFpDeg.cm_refl
#print axioms LibAccFpDeg.cm_symm
#print axioms LibAccFpDeg.cm_trans
#print axioms LibAccFpDeg.cm_add
#print axioms LibAccFpDeg.cm_mul
#print axioms LibAccFpDeg.degTp_const
#print axioms LibAccFpDeg.degTp_add
#print axioms LibAccFpDeg.degTp_mul
#print axioms LibAccFpDeg.degTp_mono
#print axioms LibAccFpDeg.degTp_ext
#print axioms LibAccFpDeg.degTp_var
#print axioms LibAccFpDeg.degTp_pow
