/-
  lib/Quat11Row2.lean — T46 shared library (G2203, for agent1 T51/G4 Brandt matrix B(2), second row): in the
  non-principal class J = Λ(θ + j) + 2Λ of Λ = ℤ[θ] ⊕ ℤ[θ]j (θ² = θ − 3, j² = −1), the twelve elements of norm 4
  are the unit multiples of w₁ = −2, w₂ = −1 + (θ − 1)j, w₃ = −1 + (1 − θ)j, and Λw₁, Λw₂, Λw₃ are three different
  principal left ideals of norm 4 inside J — the three neighbours of J at 2 are all principal (B₂₁(2) = 3,
  B₂₂(2) = 0).
    qn_en               the reduced norm is (en(α) + en(β), 0)
    nrm_mul             en-norm of y w = en-norm(y) · en-norm(w)
    cancel4             4k = 4 ⇒ k = 1
    unit_mem            en-norm(y) = 1 ⇒ y ∈ {±1, ±j}
    w_in_J              w₁, w₂, w₃ ∈ J
    cover               every element of J of norm 4 is u wᵢ (u a unit)
    distinct_prin       wⱼ ∉ Λwᵢ for i ≠ j (so Λwᵢ ≠ Λwⱼ)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.Quat11ThetaJ
import lib.Quat11Orb3

namespace LibQuat11Row2
open DetChain LibCDQuat LibQuadT LibQuatIdeal LibQuat11Units LibQuat11Assoc LibQuat11Enum LibQuat11NonPrin
  LibQuat11Ideals2 LibQuat11ModP LibQuat11ThetaJ LibQuat11Orb3

def nrm (x : El) : Int := en x.1.1 x.1.2 + en x.2.1 x.2.2

theorem qn_en (x : El) : qn L11 cc x = (nrm x, (0 : Int)) := by
  obtain ⟨⟨a, b⟩, ⟨d, e⟩⟩ := x
  apply LibQuad.pext
  · show a * (a + 1 * b) + -(3 * (b * -b)) + -((-1) * (d * (d + 1 * e) + -(3 * (e * -e)))
        + -(3 * (0 * (d * -e + e * (d + 1 * e) + 1 * (e * -e))))) = en a b + en d e
    unfold en; lib_int
  · show a * -b + b * (a + 1 * b) + 1 * (b * -b) + -((-1) * (d * -e + e * (d + 1 * e) + 1 * (e * -e))
        + 0 * (d * (d + 1 * e) + -(3 * (e * -e))) + 1 * (0 * (d * -e + e * (d + 1 * e) + 1 * (e * -e)))) = 0
    lib_int

/-- **N(yw) = N(y) N(w)** on integer norms. -/
theorem nrm_mul (y w : El) : nrm (qm L11 cc y w) = nrm y * nrm w := by
  have h := qn_mul L11 cc rfl y w
  rw [qn_en, qn_en, qn_en] at h
  have h1 := congrArg Prod.fst h
  change nrm (qm L11 cc y w) = nrm y * nrm w + -(3 * (0 * 0)) at h1
  rw [h1]; lib_int

theorem cancel4 {k : Int} (h : k * 4 = 4) : k = 1 := by
  have h1 : 2 * (2 * (k - 1)) = 0 := by rw [show 2 * (2 * (k - 1)) = k * 4 - 4 by lib_int, h]; rfl
  have h2 := two_mul_zero (two_mul_zero h1)
  rw [show k = k - 1 + 1 by lib_int, h2]; rfl

theorem unit_mem {y : El} (h : nrm y = 1) : y ∈ uni := by
  obtain ⟨⟨a, b⟩, ⟨d, e⟩⟩ := y
  have h' : en a b + en d e = 1 := h
  obtain ⟨b0, e0, hh⟩ := en_units h'
  rw [b0, e0]
  cases hh with
  | inl c =>
    obtain ⟨ha, d0⟩ := c
    rw [d0]
    cases ha with
    | inl a1 => rw [a1]; exact List.Mem.head _
    | inr a1 => rw [a1]; exact List.Mem.tail _ (List.Mem.head _)
  | inr c =>
    obtain ⟨a0, hd⟩ := c
    rw [a0]
    cases hd with
    | inl d1 => rw [d1]; exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))
    | inr d1 => rw [d1]; exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))

/-- two elements of norm 4 not related by a unit generate different principal ideals -/
theorem not_assoc {wi wj : El} (hi : nrm wi = 4) (hj : nrm wj = 4)
    (hc : allL (fun u => !(decide (wj = qm L11 cc u wi))) uni = true) : ¬ ∃ y, wj = qm L11 cc y wi := by
  intro ⟨y, hy⟩
  have hn : nrm y * 4 = 4 := by rw [← hi, ← nrm_mul, ← hy, hj, hi]
  have hu := unit_mem (cancel4 hn)
  have hb := allL_spec _ hc hu
  rw [show decide (wj = qm L11 cc y wi) = true from decide_eq_true hy] at hb
  exact Bool.noConfusion hb

def w1 : El := (((-2 : Int), (0 : Int)), ((0 : Int), (0 : Int)))
def w2 : El := (((-1 : Int), (0 : Int)), ((-1 : Int), (1 : Int)))
def w3 : El := (((-1 : Int), (0 : Int)), ((1 : Int), (-1 : Int)))
def W3 : List El := [w1, w2, w3]

/-- **w₁, w₂, w₃ ∈ J.** -/
theorem w_in_J : Mem g1 w1 ∧ Mem g1 w2 ∧ Mem g1 w3 :=
  ⟨inJ_sound (by decide +kernel), inJ_sound (by decide +kernel), inJ_sound (by decide +kernel)⟩

theorem cover_tab : allL (fun t => anyL (fun u => anyL (fun w => decide (t = qm L11 cc u w)) W3) uni) (rJ 4 2) = true := by
  decide +kernel

/-- **Every element of J of norm 4 is a unit times w₁, w₂ or w₃.** -/
theorem cover {t : El} (hm : Mem g1 t) (h : nrm t = 4) : ∃ u, u ∈ uni ∧ ∃ w, w ∈ W3 ∧ t = qm L11 cc u w := by
  obtain ⟨⟨a, b⟩, ⟨d, e⟩⟩ := t
  have hr := rJ_complete (n := 4) (K := 2) hm h (by decide)
  obtain ⟨u, hu, hh⟩ := anyL_spec (fun u => anyL (fun w => decide (((a, b), (d, e)) = qm L11 cc u w)) W3)
    (allL_spec (fun t => anyL (fun u => anyL (fun w => decide (t = qm L11 cc u w)) W3) uni) cover_tab hr)
  obtain ⟨w, hw, e⟩ := anyL_spec (fun w => decide (((a, b), (d, e)) = qm L11 cc u w)) hh
  exact ⟨u, hu, w, hw, of_decide_eq_true e⟩

/-- **Λw₁, Λw₂, Λw₃ are pairwise different.** -/
theorem distinct_prin : (¬ ∃ y, w2 = qm L11 cc y w1) ∧ (¬ ∃ y, w3 = qm L11 cc y w1) ∧ (¬ ∃ y, w1 = qm L11 cc y w2)
    ∧ (¬ ∃ y, w3 = qm L11 cc y w2) ∧ (¬ ∃ y, w1 = qm L11 cc y w3) ∧ (¬ ∃ y, w2 = qm L11 cc y w3) :=
  ⟨not_assoc rfl rfl (by decide), not_assoc rfl rfl (by decide), not_assoc rfl rfl (by decide),
   not_assoc rfl rfl (by decide), not_assoc rfl rfl (by decide), not_assoc rfl rfl (by decide)⟩

end LibQuat11Row2

#print axioms LibQuat11Row2.qn_en
#print axioms LibQuat11Row2.nrm_mul
#print axioms LibQuat11Row2.cancel4
#print axioms LibQuat11Row2.unit_mem
#print axioms LibQuat11Row2.not_assoc
#print axioms LibQuat11Row2.w_in_J
#print axioms LibQuat11Row2.cover
#print axioms LibQuat11Row2.distinct_prin

#print axioms LibQuat11Row2.cover_tab
