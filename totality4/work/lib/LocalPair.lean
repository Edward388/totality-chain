/-
  lib/LocalPair.lean — T46 shared library (G2134, for agent2 G289f-4h-8 route (c)): local insolubility certificates for
  4-coverings written as the intersection of two quadrics Q₁ = Q₂ = 0 in four variables (general quadratic forms,
  ten coefficients each).  A finite table over residues mod m (decide; core Nat.%, so the kernel uses GMP) gives
      Q₁(x) ≡ Q₂(x) ≡ 0 (mod m)  ⇒  q ∣ x₁, x₂, x₃, x₄        (q ∣ m)
  and lifts it to integers; with Σ uᵢxᵢ = 1 there is no integer point.
    QF, evN, evZ, castQ   coefficient record and its evaluation on Nat / Int
    CgQ, ev_red           coefficientwise congruence ⇒ the integer value ≡ the residue value
    tabP, rowP            the Boolean table
    local_pair            tabP m q C₁ C₂ = true, C₁′ ≡ C₁, C₂′ ≡ C₂, m ∣ Q₁′(X), m ∣ Q₂′(X) ⇒ q ∣ Xᵢ (i = 1..4)
    prim_contra4, no_point_pair   no point with gcd(X₁, …, X₄) = 1
    ex_pair               x₁² + x₂² = 3x₃², x₃² + x₄² = 3x₁² has no primitive point (table mod 3)
  Lean 4 core only (LocalTern's Cg, int_rem, allT), proofs by hand, no axioms.
-/
import lib.LocalTern

namespace LibLocalPair
open LibGcd LibMod LibNatMod LibNormPiA LibLocalTern

/-- a quadratic form in four variables: a₁₁x₁² + … + a₄₄x₄² + a₁₂x₁x₂ + … + a₃₄x₃x₄ -/
structure QF (α : Type) where
  a11 : α
  a22 : α
  a33 : α
  a44 : α
  a12 : α
  a13 : α
  a14 : α
  a23 : α
  a24 : α
  a34 : α

def evN (c : QF Nat) (x1 x2 x3 x4 : Nat) : Nat :=
  c.a11 * (x1 * x1) + c.a22 * (x2 * x2) + c.a33 * (x3 * x3) + c.a44 * (x4 * x4) + c.a12 * (x1 * x2)
    + c.a13 * (x1 * x3) + c.a14 * (x1 * x4) + c.a23 * (x2 * x3) + c.a24 * (x2 * x4) + c.a34 * (x3 * x4)

def evZ (c : QF Int) (x1 x2 x3 x4 : Int) : Int :=
  c.a11 * (x1 * x1) + c.a22 * (x2 * x2) + c.a33 * (x3 * x3) + c.a44 * (x4 * x4) + c.a12 * (x1 * x2)
    + c.a13 * (x1 * x3) + c.a14 * (x1 * x4) + c.a23 * (x2 * x3) + c.a24 * (x2 * x4) + c.a34 * (x3 * x4)

def castQ (c : QF Nat) : QF Int :=
  ⟨c.a11, c.a22, c.a33, c.a44, c.a12, c.a13, c.a14, c.a23, c.a24, c.a34⟩

theorem cast_ev (c : QF Nat) (x1 x2 x3 x4 : Nat) :
    ((evN c x1 x2 x3 x4 : Nat) : Int) = evZ (castQ c) x1 x2 x3 x4 := rfl

/-- coefficientwise congruence mod m -/
def CgQ (m : Nat) (c' : QF Int) (c : QF Nat) : Prop :=
  Cg m c'.a11 c.a11 ∧ Cg m c'.a22 c.a22 ∧ Cg m c'.a33 c.a33 ∧ Cg m c'.a44 c.a44 ∧ Cg m c'.a12 c.a12 ∧
    Cg m c'.a13 c.a13 ∧ Cg m c'.a14 c.a14 ∧ Cg m c'.a23 c.a23 ∧ Cg m c'.a24 c.a24 ∧ Cg m c'.a34 c.a34

theorem ev_red {m : Nat} {c' : QF Int} {c : QF Nat} (hc : CgQ m c' c) {X1 X2 X3 X4 : Int} {x1 x2 x3 x4 : Nat}
    (h1 : Cg m X1 x1) (h2 : Cg m X2 x2) (h3 : Cg m X3 x3) (h4 : Cg m X4 x4) :
    Cg m (evZ c' X1 X2 X3 X4) ((evN c x1 x2 x3 x4 : Nat) : Int) := by
  obtain ⟨c11, c22, c33, c44, c12, c13, c14, c23, c24, c34⟩ := hc
  rw [cast_ev]
  exact cg_add (cg_add (cg_add (cg_add (cg_add (cg_add (cg_add (cg_add (cg_add
    (cg_mul c11 (cg_mul h1 h1)) (cg_mul c22 (cg_mul h2 h2))) (cg_mul c33 (cg_mul h3 h3))) (cg_mul c44 (cg_mul h4 h4)))
    (cg_mul c12 (cg_mul h1 h2))) (cg_mul c13 (cg_mul h1 h3))) (cg_mul c14 (cg_mul h1 h4)))
    (cg_mul c23 (cg_mul h2 h3))) (cg_mul c24 (cg_mul h2 h4))) (cg_mul c34 (cg_mul h3 h4))

def rowP (m q : Nat) (c1 c2 : QF Nat) (x1 x2 x3 x4 : Nat) : Bool :=
  !(Nat.beq (evN c1 x1 x2 x3 x4 % m) 0 && Nat.beq (evN c2 x1 x2 x3 x4 % m) 0) ||
    (Nat.beq (x1 % q) 0 && Nat.beq (x2 % q) 0 && Nat.beq (x3 % q) 0 && Nat.beq (x4 % q) 0)

def tabP (m q : Nat) (c1 c2 : QF Nat) : Bool :=
  allT (fun x1 => allT (fun x2 => allT (fun x3 => allT (fun x4 => rowP m q c1 c2 x1 x2 x3 x4) m) m) m) m

theorem tabP_row {m q : Nat} {c1 c2 : QF Nat} (h : tabP m q c1 c2 = true) {x1 x2 x3 x4 : Nat}
    (h1 : x1 < m) (h2 : x2 < m) (h3 : x3 < m) (h4 : x4 < m) : rowP m q c1 c2 x1 x2 x3 x4 = true :=
  allT_spec _ m (allT_spec _ m (allT_spec _ m (allT_spec _ m h x1 h1) x2 h2) x3 h3) x4 h4

theorem idv_sub_cg {m : Nat} {F : Int} {N : Nat} (hc : Cg m F N) (hF : IDv (m : Int) F) : IDv (m : Int) (N : Int) := by
  obtain ⟨c1, hc1⟩ := hc; obtain ⟨c0, hc0⟩ := hF
  refine ⟨c0 - c1, ?_⟩
  generalize ((N : Nat) : Int) = M at hc1
  have e2 : M = F - (F - M) := by lib_int
  rw [e2, hc1, hc0]; lib_int

/-- **Local obstruction for an intersection of two quadrics.** -/
theorem local_pair {m q : Nat} (hm : 0 < m) (hq : 0 < q) (hqm : IDv (q : Int) (m : Int)) {c1 c2 : QF Nat}
    (ht : tabP m q c1 c2 = true) {c1' c2' : QF Int} (hc1 : CgQ m c1' c1) (hc2 : CgQ m c2' c2) {X1 X2 X3 X4 : Int}
    (e1 : IDv (m : Int) (evZ c1' X1 X2 X3 X4)) (e2 : IDv (m : Int) (evZ c2' X1 X2 X3 X4)) :
    IDv (q : Int) X1 ∧ IDv (q : Int) X2 ∧ IDv (q : Int) X3 ∧ IDv (q : Int) X4 := by
  obtain ⟨k1, x1, hx1, eX1⟩ := int_rem hm X1
  obtain ⟨k2, x2, hx2, eX2⟩ := int_rem hm X2
  obtain ⟨k3, x3, hx3, eX3⟩ := int_rem hm X3
  obtain ⟨k4, x4, hx4, eX4⟩ := int_rem hm X4
  have g1 := cg_of_rem eX1
  have g2 := cg_of_rem eX2
  have g3 := cg_of_rem eX3
  have g4 := cg_of_rem eX4
  have n1 := LibLocalTern.beq_of_eq (mod_zero hm (idv_sub_cg (ev_red hc1 g1 g2 g3 g4) e1))
  have n2 := LibLocalTern.beq_of_eq (mod_zero hm (idv_sub_cg (ev_red hc2 g1 g2 g3 g4) e2))
  have hrow := tabP_row ht hx1 hx2 hx3 hx4
  unfold rowP at hrow
  rw [n1, n2] at hrow
  have hb : (Nat.beq (x1 % q) 0 && Nat.beq (x2 % q) 0 && Nat.beq (x3 % q) 0 && Nat.beq (x4 % q) 0) = true := hrow
  have b123 := and_l hb
  have b12 := and_l b123
  exact ⟨idv_trans_cg hqm g1 (idv_of_mod hq (LibMod.beq_true (and_l b12))),
    idv_trans_cg hqm g2 (idv_of_mod hq (LibMod.beq_true (and_r b12))),
    idv_trans_cg hqm g3 (idv_of_mod hq (LibMod.beq_true (and_r b123))),
    idv_trans_cg hqm g4 (idv_of_mod hq (LibMod.beq_true (and_r hb)))⟩

/-- a common divisor q ≥ 2 of a primitive 4-tuple is impossible -/
theorem prim_contra4 {q : Nat} (hq : 2 ≤ q) {X1 X2 X3 X4 u1 u2 u3 u4 : Int}
    (hu : u1 * X1 + u2 * X2 + u3 * X3 + u4 * X4 = 1)
    (h1 : IDv (q : Int) X1) (h2 : IDv (q : Int) X2) (h3 : IDv (q : Int) X3) (h4 : IDv (q : Int) X4) : False := by
  obtain ⟨a1, e1⟩ := h1; obtain ⟨a2, e2⟩ := h2; obtain ⟨a3, e3⟩ := h3; obtain ⟨a4, e4⟩ := h4
  have e : (1 : Int) = (q : Int) * (u1 * a1 + u2 * a2 + u3 * a3 + u4 * a4) := by rw [← hu, e1, e2, e3, e4]; lib_int
  exact prim_contra hq (S := (q : Int)) (R := 0) (u := u1 * a1 + u2 * a2 + u3 * a3 + u4 * a4) (v := 0)
    (by rw [e]; lib_int) ⟨1, by lib_int⟩ ⟨0, by lib_int⟩

/-- **No primitive point on Q₁ = Q₂ = 0.** -/
theorem no_point_pair {m q : Nat} (hm : 0 < m) (hq : 2 ≤ q) (hqm : IDv (q : Int) (m : Int)) {c1 c2 : QF Nat}
    (ht : tabP m q c1 c2 = true) {c1' c2' : QF Int} (hc1 : CgQ m c1' c1) (hc2 : CgQ m c2' c2)
    {X1 X2 X3 X4 u1 u2 u3 u4 : Int} (hu : u1 * X1 + u2 * X2 + u3 * X3 + u4 * X4 = 1)
    (e1 : evZ c1' X1 X2 X3 X4 = 0) (e2 : evZ c2' X1 X2 X3 X4 = 0) : False := by
  have hq0 : 0 < q := Nat.lt_of_lt_of_le (by decide) hq
  obtain ⟨h1, h2, h3, h4⟩ := local_pair hm hq0 hqm ht hc1 hc2 ⟨0, by rw [e1]; lib_int⟩ ⟨0, by rw [e2]; lib_int⟩
  exact prim_contra4 hq hu h1 h2 h3 h4

/-- example forms: Q₁ = x₁² + x₂² − 3x₃², Q₂ = −3x₁² + x₃² + x₄² -/
def ex1 : QF Int := ⟨1, 1, -3, 0, 0, 0, 0, 0, 0, 0⟩
def ex2 : QF Int := ⟨-3, 0, 1, 1, 0, 0, 0, 0, 0, 0⟩

theorem ex_tab : tabP 3 3 ⟨1, 1, 0, 0, 0, 0, 0, 0, 0, 0⟩ ⟨0, 0, 1, 1, 0, 0, 0, 0, 0, 0⟩ = true := by decide

theorem ex_pair {X1 X2 X3 X4 u1 u2 u3 u4 : Int} (hu : u1 * X1 + u2 * X2 + u3 * X3 + u4 * X4 = 1)
    (e1 : evZ ex1 X1 X2 X3 X4 = 0) (e2 : evZ ex2 X1 X2 X3 X4 = 0) : False :=
  no_point_pair (m := 3) (q := 3) (by decide) (by decide) ⟨1, rfl⟩ ex_tab
    ⟨cg_refl 3 1, cg_refl 3 1, ⟨-1, rfl⟩, cg_refl 3 0, cg_refl 3 0, cg_refl 3 0, cg_refl 3 0, cg_refl 3 0, cg_refl 3 0, cg_refl 3 0⟩
    ⟨⟨-1, rfl⟩, cg_refl 3 0, cg_refl 3 1, cg_refl 3 1, cg_refl 3 0, cg_refl 3 0, cg_refl 3 0, cg_refl 3 0, cg_refl 3 0, cg_refl 3 0⟩
    hu e1 e2

end LibLocalPair

#print axioms LibLocalPair.cast_ev
#print axioms LibLocalPair.ev_red
#print axioms LibLocalPair.tabP_row
#print axioms LibLocalPair.local_pair
#print axioms LibLocalPair.prim_contra4
#print axioms LibLocalPair.no_point_pair
#print axioms LibLocalPair.ex_tab
#print axioms LibLocalPair.ex_pair

#print axioms LibLocalPair.idv_sub_cg
