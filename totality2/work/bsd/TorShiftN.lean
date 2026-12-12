/-
  bsd/TorShiftN.lean — T39 goal G906a4-3d2f-2c: translation by T = (m, 0), m = ±n. For a reduced point
  P = (u/d², v/d³) of y² = x³ − n²x with v ≠ 0, P + T = (m(x + m)/(x − m), −2m²y/(x − m)²) = (W/Q, Y/S) with
  w = u − md² ≠ 0, Q = |w| = σw, W = σ·m(u + md²), Y = −2m²vd, S = w². Its reduced model P′ (bsd/RedCurve) is NT,
      p′·(u − md²) = m(u + md²)·D²   and   μ(P′) ≤ 2(N² + 1)N²·μ(P)   (N = |n|),
  from (u ± md²)² ≤ 2(u² + m²d⁴) and u² ≤ m²u².
    abs_sign, nat_le_int, curveT, shiftT
  Lean 4 core plus bsd/TorShift0.
-/
import bsd.TorShift0
import ns.ForceSob

namespace TorShiftN
open DetChain NSChain LibGcd LibInt IntOrd DyadicLarge HalfDesc TorShift0

theorem abs_sign : ∀ w : Int, w ≠ 0 → ∃ σ : Int, σ * σ = 1 ∧ Int.ofNat w.natAbs = σ * w ∧ 0 < w.natAbs
  | Int.ofNat 0, h => absurd rfl h
  | Int.ofNat (k + 1), _ => ⟨1, rfl, by
      show Int.ofNat (k + 1) = 1 * Int.ofNat (k + 1)
      generalize Int.ofNat (k + 1) = x
      lib_int, Nat.succ_pos k⟩
  | Int.negSucc k, _ => ⟨-1, rfl, by
      have e1 : ∀ x : Int, (-1) * x = -x := fun x => by lib_int
      rw [e1]; rfl, Nat.succ_pos k⟩

theorem nat_le_int (a b : Nat) (h : a ≤ b) : Le intR intCone (Int.ofNat a) (Int.ofNat b) :=
  match NegKernel.le_ex h with
  | ⟨k, hk⟩ => ⟨Int.ofNat k, ⟨k, rfl⟩, by rw [hk]; rfl⟩

/-- P + (m, 0) as fractions lies on the curve (m² = n², σ² = 1). -/
theorem curveT (n m u v σ D2 : Int) (hm : m * m = n * n) (hσ : σ * σ = 1)
    (hv : v * v = u * (u * u - n * n * (D2 * D2))) :
    D2 * ((-(2 * m * m * v)) * (-(2 * m * m * v)) * ((σ * (u - m * D2)) * (σ * (u - m * D2)) * (σ * (u - m * D2))))
      = ((σ * (u - m * D2)) * (σ * (u - m * D2))) * ((σ * (u - m * D2)) * (σ * (u - m * D2)))
        * ((σ * (m * (u + m * D2))) * (σ * (m * (u + m * D2))) * (σ * (m * (u + m * D2)))
          - n * n * (σ * (m * (u + m * D2))) * (σ * (u - m * D2)) * (σ * (u - m * D2))) := by
  rw [← hm] at hv ⊢
  have e1 : D2 * ((-(2 * m * m * v)) * (-(2 * m * m * v)) * ((σ * (u - m * D2)) * (σ * (u - m * D2)) * (σ * (u - m * D2))))
      = D2 * (4 * (m * m * (m * m)) * (σ * σ * σ) * ((u - m * D2) * (u - m * D2) * (u - m * D2))) * (v * v) := by lib_int
  have e2 : ((σ * (u - m * D2)) * (σ * (u - m * D2))) * ((σ * (u - m * D2)) * (σ * (u - m * D2)))
        * ((σ * (m * (u + m * D2))) * (σ * (m * (u + m * D2))) * (σ * (m * (u + m * D2)))
          - m * m * (σ * (m * (u + m * D2))) * (σ * (u - m * D2)) * (σ * (u - m * D2)))
      = (σ * σ) * (σ * σ) * (D2 * (4 * (m * m * (m * m)) * (σ * σ * σ) * ((u - m * D2) * (u - m * D2) * (u - m * D2)))
          * (u * (u * u - m * m * (D2 * D2)))) := by lib_int
  rw [e1, e2, hv, hσ]
  lib_int

theorem shiftT (n m : Int) (hm : m * m = n * n) (hn : n ≠ 0) (P : Pt) (hP : NT n P) :
    ∃ P', NT n P' ∧
      mu P' ≤ 2 * (n.natAbs * n.natAbs + 1) * (n.natAbs * n.natAbs) * mu P ∧
      P'.u * (P.u - m * (Int.ofNat P.d * Int.ofNat P.d))
        = m * (P.u + m * (Int.ofNat P.d * Int.ofNat P.d)) * (Int.ofNat P'.d * Int.ofNat P'.d) := by
  match P, hP with
  | ⟨u, d, v⟩, ⟨hd, _, hv, hv0⟩ =>
    show ∃ P', NT n P' ∧ mu P' ≤ 2 * (n.natAbs * n.natAbs + 1) * (n.natAbs * n.natAbs) * (u.natAbs * u.natAbs + d * d * (d * d)) ∧
      P'.u * (u - m * (Int.ofNat d * Int.ofNat d)) = m * (u + m * (Int.ofNat d * Int.ofNat d)) * (Int.ofNat P'.d * Int.ofNat P'.d)
    have hv2 : v * v = u * (u * u - n * n * ((Int.ofNat d * Int.ofNat d) * (Int.ofNat d * Int.ofNat d))) := hv
    generalize hD2 : Int.ofNat d * Int.ofNat d = D2 at hv2
    have hm0 : m ≠ 0 := fun e => hn (by
      have h1 : n * n = 0 := by rw [← hm, e]; rfl
      exact match int_noZD _ _ h1 with
        | Or.inl h => h
        | Or.inr h => h)
    have hw0 : u - m * D2 ≠ 0 := fun e => hv0 (by
      have h0 : v * v = 0 := by
        rw [hv2, ← hm]
        have f : u * (u * u - m * m * (D2 * D2)) = u * (u + m * D2) * (u - m * D2) := by lib_int
        rw [f, e]; lib_int
      exact match int_noZD _ _ h0 with
        | Or.inl h => h
        | Or.inr h => h)
    obtain ⟨σ, hσ, hQ, hQp⟩ := abs_sign _ hw0
    have heq := curveT n m u v σ D2 hm hσ hv2
    have heq2 : (-(2 * m * m * v * Int.ofNat d)) * (-(2 * m * m * v * Int.ofNat d))
          * (Int.ofNat (u - m * D2).natAbs * Int.ofNat (u - m * D2).natAbs * Int.ofNat (u - m * D2).natAbs)
        = Int.ofNat ((u - m * D2).natAbs * (u - m * D2).natAbs) * Int.ofNat ((u - m * D2).natAbs * (u - m * D2).natAbs)
          * ((σ * (m * (u + m * D2))) * (σ * (m * (u + m * D2))) * (σ * (m * (u + m * D2)))
            - n * n * (σ * (m * (u + m * D2))) * Int.ofNat (u - m * D2).natAbs * Int.ofNat (u - m * D2).natAbs) := by
      rw [RedPt.cast_mul, hQ]
      have e : (-(2 * m * m * v * Int.ofNat d)) * (-(2 * m * m * v * Int.ofNat d))
            * ((σ * (u - m * D2)) * (σ * (u - m * D2)) * (σ * (u - m * D2)))
          = D2 * ((-(2 * m * m * v)) * (-(2 * m * m * v)) * ((σ * (u - m * D2)) * (σ * (u - m * D2)) * (σ * (u - m * D2)))) := by
        rw [← hD2]; lib_int
      rw [e, heq]
    have hY : -(2 * m * m * v * Int.ofNat d) ≠ 0 := by
      have h2 : (2 : Int) ≠ 0 := fun e => Nat.noConfusion (Int.ofNat.inj e)
      have hX : 2 * m * m * v * Int.ofNat d ≠ 0 :=
        SqClass.mul_ne_zero' (SqClass.mul_ne_zero' (SqClass.mul_ne_zero' (SqClass.mul_ne_zero' h2 hm0) hm0) hv0)
          (RedPt.ne_of_pos hd)
      intro e
      apply hX
      calc 2 * m * m * v * Int.ofNat d = -(-(2 * m * m * v * Int.ofNat d)) := by lib_int
        _ = 0 := by rw [e]; rfl
    obtain ⟨p, r, D, g, hD, hg, hW, hQ', hb, hcur, hr⟩ :=
      RedCurve.red_curve n _ _ _ _ hQp (Nat.mul_pos hQp hQp) heq2
    refine ⟨⟨p, D, r⟩, ⟨hD, hb, hcur, hr hY⟩, ?_, ?_⟩
    · -- the measure bound, in the integers
      have hQc : Int.ofNat (u - m * D2).natAbs = Int.ofNat g * (Int.ofNat D * Int.ofNat D) := by rw [hQ']; rfl
      have hgp : (σ * (m * (u + m * D2))).natAbs = g * p.natAbs := by
        have a := congrArg Int.natAbs hW
        rw [abs_mul g p] at a
        exact a
      have np : p.natAbs * p.natAbs ≤ (σ * (m * (u + m * D2))).natAbs * (σ * (m * (u + m * D2))).natAbs := by
        rw [hgp]; exact Nat.mul_le_mul (le_of_mul g _ hg) (le_of_mul g _ hg)
      have nD : D * D * (D * D) ≤ (u - m * D2).natAbs * (u - m * D2).natAbs := by
        rw [hQ']; exact Nat.mul_le_mul (le_of_mul g _ hg) (le_of_mul g _ hg)
      have ip := nat_le_int _ _ np
      rw [← sq_nat p, ← sq_nat (σ * (m * (u + m * D2)))] at ip
      have iD := nat_le_int _ _ nD
      have eQ : Int.ofNat ((u - m * D2).natAbs * (u - m * D2).natAbs) = (u - m * D2) * (u - m * D2) := by
        rw [RedPt.cast_mul, hQ]
        calc σ * (u - m * D2) * (σ * (u - m * D2)) = (σ * σ) * ((u - m * D2) * (u - m * D2)) := by lib_int
          _ = (u - m * D2) * (u - m * D2) := by rw [hσ]; lib_int
      rw [eQ] at iD
      have eW : (σ * (m * (u + m * D2))) * (σ * (m * (u + m * D2))) = m * m * ((u + m * D2) * (u + m * D2)) := by
        calc (σ * (m * (u + m * D2))) * (σ * (m * (u + m * D2))) = (σ * σ) * (m * m * ((u + m * D2) * (u + m * D2))) := by lib_int
          _ = _ := by rw [hσ]; lib_int
      rw [eW] at ip
      have hA : Le intR intCone ((u + m * D2) * (u + m * D2)) (2 * (u * u + m * m * (D2 * D2))) :=
        ⟨(u - m * D2) * (u - m * D2), nn_sq' _, by
          show (u + m * D2) * (u + m * D2) + (u - m * D2) * (u - m * D2) = 2 * (u * u + m * m * (D2 * D2)); lib_int⟩
      have hB : Le intR intCone ((u - m * D2) * (u - m * D2)) (2 * (u * u + m * m * (D2 * D2))) :=
        ⟨(u + m * D2) * (u + m * D2), nn_sq' _, by
          show (u - m * D2) * (u - m * D2) + (u + m * D2) * (u + m * D2) = 2 * (u * u + m * m * (D2 * D2)); lib_int⟩
      have hmm : NN (m * m) := nn_sq' m
      have s1 := le_trans' intR intCone _ _ _ ip (le_mul_nn intR intCone (m * m) _ _ hmm hA)
      have s2 := le_trans' intR intCone _ _ _ iD hB
      have S := le_add' intR intCone _ _ _ _ s1 s2
      -- 1 ≤ m²
      have hN := one_le_abs n hn
      have em : m * m = Int.ofNat (n.natAbs * n.natAbs) := by rw [hm]; exact sq_nat n
      have hm1 : Le intR intCone intR.one (m * m) := by
        rw [em]; exact pos_le _ (Nat.mul_le_mul hN hN)
      have u1 := ForceSob.le_mul_right' intR intCone hm1 (nn_sq' u)
      have hX : Le intR intCone (u * u + m * m * (D2 * D2)) (m * m * (u * u + D2 * D2)) := by
        have t := le_add' intR intCone _ _ _ _ u1 (le_refl' intR intCone (m * m * (D2 * D2)))
        refine le_trans' intR intCone _ _ _ ⟨0, ⟨0, rfl⟩, ?_⟩ (le_trans' intR intCone _ _ _ t ⟨0, ⟨0, rfl⟩, ?_⟩)
        · show u * u + m * m * (D2 * D2) + 0 = intR.mul intR.one (u * u) + m * m * (D2 * D2); show _ = 1 * (u * u) + m * m * (D2 * D2); lib_int
        · show intR.mul (m * m) (u * u) + m * m * (D2 * D2) + 0 = m * m * (u * u + D2 * D2); show m * m * (u * u) + m * m * (D2 * D2) + 0 = _; lib_int
      have nc : NN (2 * (m * m) + 2) := ⟨2 * (n.natAbs * n.natAbs) + 2, by rw [em]; rfl⟩
      have T := le_mul_nn intR intCone (2 * (m * m) + 2) _ _ nc hX
      have F := le_trans' intR intCone _ _ _ S (le_trans' intR intCone _ _ _ ⟨0, ⟨0, rfl⟩, by
        show m * m * (2 * (u * u + m * m * (D2 * D2))) + 2 * (u * u + m * m * (D2 * D2)) + 0
          = (2 * (m * m) + 2) * (u * u + m * m * (D2 * D2)); lib_int⟩ T)
      have eF : intR.mul (2 * (m * m) + 2) (m * m * (u * u + D2 * D2)) = 2 * (m * m + 1) * (m * m) * (u * u + D2 * D2) := by
        show (2 * (m * m) + 2) * (m * m * (u * u + D2 * D2)) = _; lib_int
      rw [eF, em, sq_nat u, sq_nat p, ← hD2] at F
      exact HalfMu.le_nat _ _ F
    · -- p·(u − m d²) = m(u + m d²)·D²
      show p * (u - m * D2) = m * (u + m * D2) * (Int.ofNat D * Int.ofNat D)
      have hQc : Int.ofNat (u - m * D2).natAbs = Int.ofNat g * (Int.ofNat D * Int.ofNat D) := by rw [hQ']; rfl
      apply CopReduce.int_cancel (RedPt.ne_of_pos hg)
      calc Int.ofNat g * (p * (u - m * D2)) = (Int.ofNat g * p) * (u - m * D2) := by lib_int
        _ = σ * (m * (u + m * D2)) * (u - m * D2) := by rw [← hW]
        _ = m * (u + m * D2) * (σ * (u - m * D2)) := by lib_int
        _ = m * (u + m * D2) * (Int.ofNat g * (Int.ofNat D * Int.ofNat D)) := by rw [← hQ, hQc]
        _ = Int.ofNat g * (m * (u + m * D2) * (Int.ofNat D * Int.ofNat D)) := by lib_int

end TorShiftN

#print axioms TorShiftN.abs_sign
#print axioms TorShiftN.nat_le_int
#print axioms TorShiftN.curveT
#print axioms TorShiftN.shiftT
