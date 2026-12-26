/-
  ym/NearComm — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 4): nearly commuting unit quaternions lie near one axis.
    com_df    for unit quaternions a, b:  |a b (b a)* − 1|² = 4 |a × b|²  (vector parts)
    axis_eq   |a|² c − (a·c) a = a × (c × a);  axis_le: so its square is at most |a|² |a × c|²
    pick      among four vectors one, a, has the largest square
    four_ax   **four vectors with |x × y|² ≤ e for all pairs: with this a, every other x satisfies |x|² ≤ |a|² and
              | |a|² x − (a·x) a |² ≤ |a|² e**, that is, the part of x orthogonal to a has square at most e / |a|²
    torus_ax  the same for the four holonomies of a configuration on the torus of side L with plaquettes of defect at most s,
              with 4 e = (8 L²)² s
  Either all four are close to the centre {1, −1} (|a|² small) or they are close to one circle subgroup.  This is the statement for SU(2);
  in U(1) there is nothing to prove.  Over every ordered commutative ring, no division.  Lean 4 core only, no axioms.
-/
import ym.TorusNear

namespace NearComm

open YMChain QBinom UVRec TwistGap SheetSum RectStokes CombGauge TorusComb TorusNear
open SU2Char (cN cN_add)

variable {R : Type} (K : DetChain.CRing R)

/-- the commutator defect -/
theorem com_df (a b : H4 R) (ha : qn K a = K.one) (hb : qn K b = K.one) :
    df K (qm K (qm K a b) (qc K (qm K b a))) = K.mul (cN K 4) (nr K (cr K a.v b.v)) := by
  have u : qn K (qm K (qm K a b) (qc K (qm K b a))) = K.one := un_mul K _ _ (un_mul K _ _ ha hb) (by rw [qn_qc]; exact un_mul K _ _ hb ha)
  have t := com_re K a b
  rw [ha, hb] at t
  rw [df_unit K _ u, qc_qm]
  have w : (qm K (qm K a b) (qm K (qc K a) (qc K b))).w = tau K a b := rfl
  rw [w, t]
  generalize nr K (cr K a.v b.v) = x
  show _ = K.mul (K.add K.one (K.add K.one (K.add K.one (K.add K.one K.zero)))) x
  lib_ring

/-- |a|² c − (a·c) a -/
def off (a c : V3 R) : V3 R := ad K (sc K (nr K a) c) (ng K (sc K (dot K a c) a))

theorem axis_eq (a c : V3 R) : nr K (off K a c) = K.mul (nr K a) (nr K (cr K a c)) := by
  cases a
  cases c
  dsimp only [off, nr, dot, cr, ad, ng, sc]
  lib_ring

variable (O : ORing K)

theorem axis_le (a c : V3 R) (e : R) (h : O.le (nr K (cr K a c)) e) : O.le (nr K (off K a c)) (K.mul (nr K a) e) := by
  rw [axis_eq]
  exact of_cert K O _ _ _ (O.mul_nonneg _ _ (nr0 K O a) (to_sub K O _ _ h)) (by lib_ring)

/-- the largest of four -/
theorem pick (f : Nat → R) : ∃ m, m < 4 ∧ ∀ i, i < 4 → O.le (f i) (f m) := by
  have two : ∀ p q, p < 4 → q < 4 → ∃ m, m < 4 ∧ O.le (f p) (f m) ∧ O.le (f q) (f m) := fun p q hp hq => by
    cases O.le_total (f p) (f q) with
    | inl h => exact ⟨q, hq, h, O.le_refl _⟩
    | inr h => exact ⟨p, hp, O.le_refl _, h⟩
  obtain ⟨x, hx, x0, x1⟩ := two 0 1 (by decide) (by decide)
  obtain ⟨y, hy, y2, y3⟩ := two 2 3 (by decide) (by decide)
  obtain ⟨m, hm, mx, my⟩ := two x y hx hy
  exact ⟨m, hm, fun i hi => match i, hi with
    | 0, _ => O.le_trans _ _ _ x0 mx
    | 1, _ => O.le_trans _ _ _ x1 mx
    | 2, _ => O.le_trans _ _ _ y2 my
    | 3, _ => O.le_trans _ _ _ y3 my
    | n + 4, h => absurd h (Nat.not_lt_of_le (Nat.le_add_left 4 n))⟩

/-- **four nearly commuting vectors lie near one axis** -/
theorem four_ax (v : Nat → V3 R) (e : R) (h : ∀ i j, i < 4 → j < 4 → O.le (nr K (cr K (v i) (v j))) e) :
    ∃ m, m < 4 ∧ ∀ i, i < 4 → O.le (nr K (v i)) (nr K (v m)) ∧ O.le (nr K (off K (v m) (v i))) (K.mul (nr K (v m)) e) := by
  obtain ⟨m, hm, a⟩ := pick K O (fun i => nr K (v i))
  exact ⟨m, hm, fun i hi => ⟨a i hi, axis_le K O _ _ e (h m i hm hi)⟩⟩

/-- **the holonomies of a configuration with small plaquettes on the torus lie near one axis** -/
theorem torus_ax (s : R) (U : Nat → Nat → Nat → Nat → Nat → H4 R) (hU : ∀ i j k l μ, qn K (U i j k l μ) = K.one) (h1 : O.le K.zero K.one) (s0 : O.le K.zero s) (hs : Sm K O s U) (L : Nat)
    (per : ∀ z ρ μ, Uc U (sft L z ρ) μ = Uc U z μ) (e : R)
    (he : ∀ x, O.le (K.mul (cN K 4) x) (K.mul (cN K (8 * (L * L) * (8 * (L * L)))) s) → O.le x e) :
    ∃ m, m < 4 ∧ ∀ i, i < 4 → O.le (nr K (Hol K U L i (0, 0, 0, 0)).v) (nr K (Hol K U L m (0, 0, 0, 0)).v) ∧
      O.le (nr K (off K (Hol K U L m (0, 0, 0, 0)).v (Hol K U L i (0, 0, 0, 0)).v)) (K.mul (nr K (Hol K U L m (0, 0, 0, 0)).v) e) := by
  have un : ∀ μ, qn K (Hol K U L μ (0, 0, 0, 0)) = K.one := fun μ => hol_un K (Pc K U) (fun ρ z => sft L z ρ) (fun z => u3 K U hU _ _ _ _) μ _
  exact four_ax K O (fun i => (Hol K U L i (0, 0, 0, 0)).v) e (fun i j _ _ => he _ (by
    have c := torus_com K O s U hU h1 s0 hs L per i j
    rw [com_df K _ _ (un i) (un j)] at c
    exact c))

end NearComm

#print axioms NearComm.com_df
#print axioms NearComm.axis_eq
#print axioms NearComm.pick
#print axioms NearComm.four_ax
#print axioms NearComm.torus_ax
