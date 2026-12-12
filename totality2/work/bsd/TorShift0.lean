/-
  bsd/TorShift0.lean — T39 goal G906a4-3d2f-2b: translation by the 2-torsion point T = (0, 0). For a reduced point
  P = (u/d², v/d³) of y² = x³ − n²x with v ≠ 0, P + T = (−n²/x, n²y/x²) = (W/Q, Y/S) with W = ∓n²d², Q = |u|,
  Y = n²vd, S = u²; its reduced model P′ = (p/D², r/D³) (bsd/RedCurve) is again NT, satisfies p·u = −n²d²D², and
      μ(P′) ≤ N⁴·μ(P)    (N = |n| ≥ 1, μ = u² + d⁴).
    abs_mul, le_of_mul, add_le, mu_shift, abs_negOfNat, abs_neg, abs_mul2, curve0, ne_of_v, one_le_abs, shift0
  Lean 4 core plus bsd/RedCurve, bsd/HalfDesc2.
-/
import bsd.RedCurve
import bsd.HalfDesc2
import lib.Semi

namespace TorShift0
open DetChain NSChain LibGcd LibInt IntOrd DyadicLarge HalfDesc

theorem abs_mul (g : Nat) : ∀ p : Int, (Int.ofNat g * p).natAbs = g * p.natAbs
  | Int.ofNat k => rfl
  | Int.negSucc k => by
    cases g with
    | zero => show (Int.negOfNat (0 * Nat.succ k)).natAbs = 0 * (k + 1); rw [Nat.zero_mul]; rfl
    | succ h => rfl

theorem le_of_mul (g x : Nat) (hg : 0 < g) : x ≤ g * x := by
  cases g with
  | zero => exact absurd hg (Nat.lt_irrefl 0)
  | succ h =>
    have e : (h + 1) * x = h * x + x := Nat.succ_mul h x
    rw [e]
    exact Nat.le_add_left x (h * x)

theorem add_le (a b c d : Nat) (h1 : a ≤ c) (h2 : b ≤ d) : a + b ≤ c + d :=
  Nat.le_trans (Nat.add_le_add_right h1 b) (Nat.add_le_add_left h2 c)

/-- The measure bound for the shifted point. -/
theorem mu_shift (p : Int) (D g N d U : Nat) (hg : 0 < g) (hN : 1 ≤ N)
    (hW : N * N * (d * d) = g * p.natAbs) (hQ : U = g * (D * D)) :
    p.natAbs * p.natAbs + D * D * (D * D) ≤ (N * N * (N * N)) * (U * U + d * d * (d * d)) := by
  have h1 : p.natAbs ≤ N * N * (d * d) := by rw [hW]; exact le_of_mul g _ hg
  have h2 : D * D ≤ U := by rw [hQ]; exact le_of_mul g _ hg
  have a1 := Nat.mul_le_mul h1 h1
  have a2 := Nat.mul_le_mul h2 h2
  have b := add_le _ _ _ _ a1 a2
  have N4 : 1 ≤ N * N * (N * N) := Nat.mul_le_mul (Nat.mul_le_mul hN hN) (Nat.mul_le_mul hN hN)
  have c1 : U * U ≤ N * N * (N * N) * (U * U) := by
    have m := Nat.mul_le_mul_right (U * U) N4
    rw [Nat.one_mul] at m
    exact m
  have e : N * N * (d * d) * (N * N * (d * d)) = N * N * (N * N) * (d * d * (d * d)) := by lib_nat
  rw [e] at b
  have c := add_le _ _ _ _ c1 (Nat.le_refl (N * N * (N * N) * (d * d * (d * d))))
  rw [← Nat.left_distrib] at c
  have e2 : N * N * (N * N) * (d * d * (d * d)) + U * U = U * U + N * N * (N * N) * (d * d * (d * d)) :=
    Nat.add_comm _ _
  rw [e2] at b
  exact Nat.le_trans b c

theorem abs_negOfNat : ∀ k : Nat, (Int.negOfNat k).natAbs = k
  | 0 => rfl
  | _ + 1 => rfl

theorem abs_neg : ∀ x : Int, (-x).natAbs = x.natAbs
  | Int.ofNat k => abs_negOfNat k
  | Int.negSucc _ => rfl

theorem abs_mul2 : ∀ x y : Int, (x * y).natAbs = x.natAbs * y.natAbs
  | Int.ofNat _, Int.ofNat _ => rfl
  | Int.ofNat a, Int.negSucc b => abs_negOfNat (a * Nat.succ b)
  | Int.negSucc a, Int.ofNat b => abs_negOfNat (Nat.succ a * b)
  | Int.negSucc _, Int.negSucc _ => rfl

/-- P + (0,0) as fractions lies on the curve (any sign σ). -/
theorem curve0 (n u v σ : Int) (D : Int) (hv : v * v = u * (u * u - n * n * (D * D * (D * D)))) :
    (n * n * v * D) * (n * n * v * D) * ((σ * u) * (σ * u) * (σ * u))
      = (u * u) * (u * u) * ((-(σ * (n * n * (D * D)))) * (-(σ * (n * n * (D * D)))) * (-(σ * (n * n * (D * D))))
        - n * n * (-(σ * (n * n * (D * D)))) * (σ * u) * (σ * u)) := by
  calc (n * n * v * D) * (n * n * v * D) * ((σ * u) * (σ * u) * (σ * u))
      = n * n * (n * n) * (D * D) * (σ * σ * σ) * (u * u * u) * (v * v) := by lib_int
    _ = n * n * (n * n) * (D * D) * (σ * σ * σ) * (u * u * u) * (u * (u * u - n * n * (D * D * (D * D)))) := by rw [hv]
    _ = _ := by lib_int

theorem ne_of_v (n v : Int) (d : Nat) (hn : n ≠ 0) (hv : v ≠ 0) (hd : 0 < d) : n * n * v * Int.ofNat d ≠ 0 :=
  SqClass.mul_ne_zero' (SqClass.mul_ne_zero' (SqClass.mul_ne_zero' hn hn) hv) (RedPt.ne_of_pos hd)

theorem one_le_abs : ∀ n : Int, n ≠ 0 → 1 ≤ n.natAbs
  | Int.ofNat 0, h => absurd rfl h
  | Int.ofNat (k + 1), _ => Nat.succ_le_succ (Nat.zero_le k)
  | Int.negSucc k, _ => Nat.succ_le_succ (Nat.zero_le k)

/-- **Translation by (0, 0)** with the measure bound and the x-relation x(P′)·x(P) = −n². -/
theorem shift0 (n : Int) (hn : n ≠ 0) (P : Pt) (hP : NT n P) :
    ∃ P', NT n P' ∧ mu P' ≤ (n.natAbs * n.natAbs * (n.natAbs * n.natAbs)) * mu P ∧
      P'.u * P.u = -(n * n) * (Int.ofNat P.d * Int.ofNat P.d) * (Int.ofNat P'.d * Int.ofNat P'.d) := by
  match P, hP with
  | ⟨u, d, v⟩, ⟨hd, _, hv, hv0⟩ =>
    have hY := ne_of_v n v d hn hv0 hd
    have hN := one_le_abs n hn
    match u with
    | Int.ofNat 0 =>
      exact absurd (by
        have z : ∀ X : Int, (0 : Int) * X = 0 := fun X => by lib_int
        have h0 : v * v = 0 := hv.trans (z _)
        exact match int_noZD _ _ h0 with
          | Or.inl h => h
          | Or.inr h => h) hv0
    | Int.ofNat (m + 1) =>
      have heq := curve0 n (Int.ofNat (m + 1)) v 1 (Int.ofNat d) hv
      have heq2 : (n * n * v * Int.ofNat d) * (n * n * v * Int.ofNat d)
          * (Int.ofNat (m + 1) * Int.ofNat (m + 1) * Int.ofNat (m + 1))
          = Int.ofNat ((m + 1) * (m + 1)) * Int.ofNat ((m + 1) * (m + 1))
            * ((-(n * n * (Int.ofNat d * Int.ofNat d))) * (-(n * n * (Int.ofNat d * Int.ofNat d)))
              * (-(n * n * (Int.ofNat d * Int.ofNat d)))
              - n * n * (-(n * n * (Int.ofNat d * Int.ofNat d))) * Int.ofNat (m + 1) * Int.ofNat (m + 1)) := by
        rw [RedPt.cast_mul]
        calc _ = (n * n * v * Int.ofNat d) * (n * n * v * Int.ofNat d)
              * ((1 * Int.ofNat (m + 1)) * (1 * Int.ofNat (m + 1)) * (1 * Int.ofNat (m + 1))) := by lib_int
          _ = _ := by rw [heq]; lib_int
      obtain ⟨p, r, D, g, hD, hg, hW, hQ, hb, hcur, hr⟩ :=
        RedCurve.red_curve n _ _ (m + 1) ((m + 1) * (m + 1)) (Nat.succ_pos m)
          (Nat.mul_pos (Nat.succ_pos m) (Nat.succ_pos m)) heq2
      refine ⟨⟨p, D, r⟩, ⟨hD, hb, hcur, hr hY⟩, ?_, ?_⟩
      · have hW' : n.natAbs * n.natAbs * (d * d) = g * p.natAbs := by
          have a := congrArg Int.natAbs hW
          rw [abs_mul g p, abs_neg, abs_mul2, abs_mul2, abs_mul2] at a
          exact a
        exact mu_shift p D g n.natAbs d (m + 1) hg hN hW' hQ
      · have hQi : Int.ofNat (m + 1) = Int.ofNat g * (Int.ofNat D * Int.ofNat D) := by rw [hQ]; rfl
        show p * Int.ofNat (m + 1) = -(n * n) * (Int.ofNat d * Int.ofNat d) * (Int.ofNat D * Int.ofNat D)
        rw [hQi]
        calc p * (Int.ofNat g * (Int.ofNat D * Int.ofNat D)) = (Int.ofNat g * p) * (Int.ofNat D * Int.ofNat D) := by lib_int
          _ = _ := by rw [← hW]; lib_int
    | Int.negSucc m =>
      have heq := curve0 n (Int.negSucc m) v (-1) (Int.ofNat d) hv
      have e1 : ∀ x : Int, (-1) * x = -x := fun x => by lib_int
      have hneg : Int.ofNat (m + 1) = (-1) * Int.negSucc m := by rw [e1]; rfl
      have heq2 : (n * n * v * Int.ofNat d) * (n * n * v * Int.ofNat d)
          * (Int.ofNat (m + 1) * Int.ofNat (m + 1) * Int.ofNat (m + 1))
          = Int.ofNat ((m + 1) * (m + 1)) * Int.ofNat ((m + 1) * (m + 1))
            * ((-(-1 * (n * n * (Int.ofNat d * Int.ofNat d)))) * (-(-1 * (n * n * (Int.ofNat d * Int.ofNat d))))
              * (-(-1 * (n * n * (Int.ofNat d * Int.ofNat d))))
              - n * n * (-(-1 * (n * n * (Int.ofNat d * Int.ofNat d)))) * Int.ofNat (m + 1) * Int.ofNat (m + 1)) := by
        rw [RedPt.cast_mul, hneg]
        rw [heq]; lib_int
      obtain ⟨p, r, D, g, hD, hg, hW, hQ, hb, hcur, hr⟩ :=
        RedCurve.red_curve n _ _ (m + 1) ((m + 1) * (m + 1)) (Nat.succ_pos m)
          (Nat.mul_pos (Nat.succ_pos m) (Nat.succ_pos m)) heq2
      refine ⟨⟨p, D, r⟩, ⟨hD, hb, hcur, hr hY⟩, ?_, ?_⟩
      · have hW' : n.natAbs * n.natAbs * (d * d) = g * p.natAbs := by
          have a := congrArg Int.natAbs hW
          rw [abs_mul g p, abs_neg, abs_mul2, abs_mul2, abs_mul2, abs_mul2] at a
          rw [← a]
          show n.natAbs * n.natAbs * (d * d) = 1 * (n.natAbs * n.natAbs * (d * d))
          rw [Nat.one_mul]
        exact mu_shift p D g n.natAbs d (m + 1) hg hN hW' hQ
      · have hQi : Int.ofNat (m + 1) = Int.ofNat g * (Int.ofNat D * Int.ofNat D) := by rw [hQ]; rfl
        show p * Int.negSucc m = -(n * n) * (Int.ofNat d * Int.ofNat d) * (Int.ofNat D * Int.ofNat D)
        have hu : Int.negSucc m = (-1) * Int.ofNat (m + 1) := by rw [e1]; rfl
        rw [hu, hQi]
        calc p * ((-1) * (Int.ofNat g * (Int.ofNat D * Int.ofNat D)))
            = (-1) * ((Int.ofNat g * p) * (Int.ofNat D * Int.ofNat D)) := by lib_int
          _ = _ := by rw [← hW]; lib_int

end TorShift0

#print axioms TorShift0.abs_mul
#print axioms TorShift0.le_of_mul
#print axioms TorShift0.add_le
#print axioms TorShift0.mu_shift
#print axioms TorShift0.abs_negOfNat
#print axioms TorShift0.abs_neg
#print axioms TorShift0.abs_mul2
#print axioms TorShift0.curve0
#print axioms TorShift0.ne_of_v
#print axioms TorShift0.one_le_abs
#print axioms TorShift0.shift0
