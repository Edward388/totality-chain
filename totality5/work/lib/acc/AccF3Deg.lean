/-
  lib/acc/AccF3Deg.lean — T46 shared library, P vs NP cell 5' (round 230, route (ii): Razborov–Smolensky over F_3):
  functions on {0,1}^ell that are ±1-multilinear polynomials of degree ≤ d modulo 3 (DegT ell d g, g Int-valued).
  DegT is closed under constants (degree 0), sums, products (degrees add), raising the degree, congruent changes,
  and contains every coordinate indicator i3 (x_i) (degree 1, since i3 b ≡ 2 − 2·y_b mod 3). The Fermat square
  v² ≡ [v ≢ 0] (mod 3) (sq_nz) turns a MOD 3 gate into a square of a sum.
    i3, constP, ev_const, deg_const, varY, ev_varY, deg_varY, smul_zr, smul_deg, DegT, degT_const, degT_add, degT_mul, degT_mono,
    degT_ext, degT_var, cong_mul, nz3, sq_nz
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccSmolCount
import lib.acc.AccEwDegOps

namespace LibAccF3Deg
open LibAccModOrQ LibAccYBasis LibAccYDeg LibAccYSplit LibAccResid3 LibAccYCoef LibAccSmolCount LibAccEwDegOps

/-- 0/1 value of a Boolean as an integer. -/
def i3 : Bool → Int
  | false => 0
  | true => 1

def constP (c : Int) : (k : Nat) → YP k
  | 0 => c
  | k + 1 => (constP c k, zeroP k)

theorem ev_const (c : Int) : ∀ (k : Nat) (y : List Bool), y.length = k → evL k (constP c k) y = c
  | 0, _, _ => rfl
  | k + 1, [], h => Nat.noConfusion h
  | k + 1, b :: y, h => by
    show evL k (constP c k) y + yv b * evL k (zeroP k) y = c
    rw [ev_const c k y (Nat.succ.inj h), ev_zero k y]; generalize yv b = v; lib_int

theorem deg_const (c : Int) : ∀ k, Deg k 0 (constP c k)
  | 0 => trivial
  | k + 1 => ⟨deg_const c k, zr_zero k⟩

/-- the variable y_i as a polynomial. -/
def varY : (k : Nat) → Nat → YP k
  | 0, _ => (0 : Int)
  | k + 1, 0 => (zeroP k, constP 1 k)
  | k + 1, i + 1 => (varY k i, zeroP k)

theorem ev_varY : ∀ (k i : Nat) (y : List Bool), y.length = k → i < k → evL k (varY k i) y = yv (projB i y)
  | 0, _, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | k + 1, _, [], h, _ => Nat.noConfusion h
  | k + 1, 0, b :: y, h, _ => by
    show evL k (zeroP k) y + yv b * evL k (constP 1 k) y = yv b
    rw [ev_zero k y, ev_const 1 k y (Nat.succ.inj h)]; generalize yv b = v; lib_int
  | k + 1, i + 1, b :: y, h, hi => by
    show evL k (varY k i) y + yv b * evL k (zeroP k) y = yv (projB i y)
    rw [ev_zero k y, ev_varY k i y (Nat.succ.inj h) (Nat.lt_of_succ_lt_succ hi)]
    generalize yv (projB i y) = u; generalize yv b = v; lib_int

theorem deg_varY : ∀ (k i : Nat), Deg k 1 (varY k i)
  | 0, _ => trivial
  | k + 1, 0 => ⟨zr_deg k 1 _ (zr_zero k), deg_const 1 k⟩
  | k + 1, _ + 1 => ⟨deg_varY k _, zr_deg k 0 _ (zr_zero k)⟩

theorem smul_zr (c : Int) : ∀ (k : Nat) (p : YP k), Zr k p → Zr k (smul c k p)
  | 0, p, h => (fun (u : Int) (hu : u = 0) => show Int.mul c u = 0 by rw [hu]; show c * (0 : Int) = 0; lib_int) p h
  | k + 1, _, h => ⟨smul_zr c k _ h.1, smul_zr c k _ h.2⟩

theorem smul_deg (c : Int) : ∀ (k d : Nat) (p : YP k), Deg k d p → Deg k d (smul c k p)
  | 0, _, _, _ => trivial
  | k + 1, 0, _, h => ⟨smul_deg c k 0 _ h.1, smul_zr c k _ h.2⟩
  | k + 1, e + 1, _, h => ⟨smul_deg c k (e + 1) _ h.1, smul_deg c k e _ h.2⟩

/-- g is a ±1-multilinear polynomial of degree ≤ d modulo 3 on {0,1}^ell. -/
def DegT (ell d : Nat) (g : List Bool → Int) : Prop :=
  ∃ P : YP ell, Deg ell d P ∧ ∀ y : List Bool, y.length = ell → Cong (evL ell P y) (g y)

theorem cong_mul {a b c d : Int} (h1 : Cong a b) (h2 : Cong c d) : Cong (a * c) (b * d) :=
  cong_trans (cong_mulR c h1) (cong_mulL b h2)

theorem degT_const (ell : Nat) (c : Int) : DegT ell 0 (fun _ => c) :=
  ⟨constP c ell, deg_const c ell, fun y hy => by rw [ev_const c ell y hy]; exact cong_refl c⟩

theorem degT_add {ell d : Nat} {f g : List Bool → Int} (hf : DegT ell d f) (hg : DegT ell d g) :
    DegT ell d (fun y => f y + g y) := by
  obtain ⟨P, dP, cP⟩ := hf
  obtain ⟨Q, dQ, cQ⟩ := hg
  exact ⟨addP ell P Q, deg_add ell d P Q dP dQ, fun y hy => by rw [ev_add]; exact cong_add (cP y hy) (cQ y hy)⟩

theorem degT_mul {ell d e : Nat} {f g : List Bool → Int} (hf : DegT ell d f) (hg : DegT ell e g) :
    DegT ell (d + e) (fun y => f y * g y) := by
  obtain ⟨P, dP, cP⟩ := hf
  obtain ⟨Q, dQ, cQ⟩ := hg
  exact ⟨mulP ell P Q, deg_mul ell d e P Q dP dQ, fun y hy => by rw [ev_mul]; exact cong_mul (cP y hy) (cQ y hy)⟩

theorem degT_mono {ell d : Nat} {g : List Bool → Int} (h : DegT ell d g) : ∀ n, DegT ell (d + n) g
  | 0 => h
  | n + 1 => match degT_mono h n with
    | ⟨P, dP, cP⟩ => ⟨P, deg_mono ell (d + n) P dP, cP⟩

theorem degT_ext {ell d : Nat} {f g : List Bool → Int} (h : ∀ y, y.length = ell → Cong (f y) (g y))
    (hf : DegT ell d f) : DegT ell d g := by
  obtain ⟨P, dP, cP⟩ := hf
  exact ⟨P, dP, fun y hy => cong_trans (cP y hy) (h y hy)⟩

/-- **coordinate indicators have degree 1.** -/
theorem degT_var (ell i : Nat) (hi : i < ell) : DegT ell 1 (fun y => i3 (projB i y)) := by
  refine ⟨addP ell (constP 2 ell) (smul (-2) ell (varY ell i)), ?_, fun y hy => ?_⟩
  · have h0 := deg_mono ell 0 _ (deg_const 2 ell)
    have h1 : Deg ell 1 (smul (-2) ell (varY ell i)) := smul_deg (-2) ell 1 _ (deg_varY ell i)
    exact deg_add ell 1 _ _ h0 h1
  · show Cong (evL ell (addP ell (constP 2 ell) (smul (-2) ell (varY ell i))) y) (i3 (projB i y))
    rw [ev_add, ev_const 2 ell y hy, ev_smul, ev_varY ell i y hy hi]
    generalize projB i y = b
    match b with
    | false => exact ⟨0, by show (2 : Int) + -2 * 1 - 0 = 3 * 0; lib_int⟩
    | true => exact ⟨1, by show (2 : Int) + -2 * -1 - 1 = 3 * 1; lib_int⟩

/-- nonzero residue modulo 3. -/
def nz3 (v : Int) : Bool := !(Nat.beq (r3 v) 0)

/-- **Fermat square modulo 3.** -/
theorem sq_nz (v : Int) : Cong (v * v) (i3 (nz3 v)) := by
  have hv := r3_dv v
  have hc : Cong (v * v) (((r3 v : Nat) : Int) * ((r3 v : Nat) : Int)) := cong_mul hv hv
  refine cong_trans hc ?_
  show Cong (((r3 v : Nat) : Int) * ((r3 v : Nat) : Int)) (i3 (!(Nat.beq (r3 v) 0)))
  have hl := r3_lt v
  generalize r3 v = r at hl
  match r, hl with
  | 0, _ => exact cong_refl 0
  | 1, _ => exact cong_refl 1
  | 2, _ => exact ⟨1, by show ((2 : Nat) : Int) * ((2 : Nat) : Int) - 1 = 3 * 1; rfl⟩
  | n + 3, h => exact absurd h (Nat.not_lt_of_le (Nat.le_add_left 3 n))

end LibAccF3Deg

#print axioms LibAccF3Deg.ev_const
#print axioms LibAccF3Deg.deg_const
#print axioms LibAccF3Deg.ev_varY
#print axioms LibAccF3Deg.deg_varY
#print axioms LibAccF3Deg.smul_zr
#print axioms LibAccF3Deg.smul_deg
#print axioms LibAccF3Deg.cong_mul
#print axioms LibAccF3Deg.degT_const
#print axioms LibAccF3Deg.degT_add
#print axioms LibAccF3Deg.degT_mul
#print axioms LibAccF3Deg.degT_mono
#print axioms LibAccF3Deg.degT_ext
#print axioms LibAccF3Deg.degT_var
#print axioms LibAccF3Deg.sq_nz
