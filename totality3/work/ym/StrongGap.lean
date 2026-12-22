/-
  ym/StrongGap — T45C-g5: the closed statement of the strong-coupling mass gap in infinite volume.  StrongGap is a
  proposition with no constants left as hypotheses: there is a coupling β₀ > 0 (one for all gauge groups) such that for
  every compact simple gauge group G given by equations in the matrix entries, every Haar integral h of G, every
  0 ≤ β ≤ β₀ and every finite family F = Σ c_i Π F_ij of local observables of the four-dimensional Wilson lattice theory,
      8^{−t} (⟨S^a F · θ S^a F⟩ − ⟨F⟩²) ≥ ⟨S^a F · θ S^{a+t} F⟩ − ⟨F⟩²,        a ≥ 2, t ≥ 0,
  in infinite volume (as Cauchy sequences of rationals, with no error term).  The lattice spacing is fixed: this is the
  mass-gap clause of the Clay problem at strong coupling, not in the continuum limit β → ∞.
    w7, r3        the constants u = 2^{-7} and ρ = 2^{-3}
    h98_w7        98 · 2^{-7} < 1
    StrongGap, strong_gap_holds   **the statement and its proof**
  Lean 4 core only, no axioms.
-/
import ym.LocVac

namespace StrongGap

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing HaarGenP LinkIntegral
  Indep BoxConv LocFam LocAlg LocVac GapInf

def w7 : Q := pwR ratR WSplit.hq 7
def r3 : Q := pwR ratR WSplit.hq 3

theorem pw1 : ∀ n, pwR ratR ratR.one n = ratR.one
  | 0 => rfl
  | n + 1 => by
    show ratR.mul (pwR ratR ratR.one n) ratR.one = ratR.one
    rw [pw1 n]
    lib_ring

theorem hq_le1 : ratO.le WSplit.hq ratR.one := by
  have e := WSplit.hq_two
  have n := hq_nn
  generalize WSplit.hq = x at e n ⊢
  exact StrongC.le_of _ _ x (by rw [← e]; lib_ring) n

/-- 128 · 2^{-7} = 1 -/
theorem w7_128 : ratR.mul (natR ratR (4 * 24 + 2 + 30)) w7 = ratR.one := by
  have e1 : natR ratR (4 * 24 + 2 + 30) = pwR ratR (natR ratR 2) 7 := Geom.natR_pow ratR 2 7
  have e2 : ratR.mul (natR ratR 2) WSplit.hq = ratR.one := by
    have e := WSplit.hq_two
    show ratR.mul (ratR.add (ratR.add ratR.zero ratR.one) ratR.one) WSplit.hq = ratR.one
    generalize WSplit.hq = x at e ⊢
    rw [← e]
    have t : ratR.mul (ratR.add (ratR.add ratR.zero (ratR.add x x)) (ratR.add x x)) x = ratR.mul (ratR.add x x) (ratR.add x x) := by lib_ring
    rw [t, e]
    lib_ring
  show ratR.mul (natR ratR (4 * 24 + 2 + 30)) (pwR ratR WSplit.hq 7) = ratR.one
  rw [e1, ← FamLim.pw_mulR, e2, pw1]

theorem w7_nn : ratO.le ratR.zero w7 := GapWilsonLim.pw_nnG ratR ratO one_nn _ hq_nn 7

theorem w7_pos : qpos w7 := ⟨nn0 w7_nn, fun e => HaarGenS.one_ne (by
  have t := w7_128
  rw [e] at t
  exact t.symm.trans (DetChain.mul_zero ratR _))⟩

theorem h98_w7 : qpos (sub ratR ratR.one (ratR.mul w7 (natR ratR (4 * 24 + 2)))) := by
  have e : sub ratR ratR.one (ratR.mul w7 (natR ratR (4 * 24 + 2))) = ratR.mul w7 (natR ratR 30) := by
    have t := w7_128
    rw [Geom.natR_add ratR (4 * 24 + 2) 30] at t
    unfold sub
    rw [← t]
    generalize natR ratR (4 * 24 + 2) = p
    generalize natR ratR 30 = q
    generalize w7 = x
    lib_ring
  rw [e]
  have p := ExpTail.natR_pos ratR ratO one_nn HaarGenS.one_ne 29
  exact ⟨ratPos.nn_mul _ _ w7_pos.1 (nn0 p.1), LibCRealOrd.mul_ne_zero' ratR ratPos ratOF w7_pos.2 p.2⟩

/-- u = 2^{-7} ≤ 2^{-6} = ρ² -/
theorem w7_r3 : ratO.le w7 (ratR.mul r3 r3) := by
  have n := GapWilsonLim.pw_nnG ratR ratO one_nn _ hq_nn 6
  have h1 := StrongC.sub0 hq_le1
  have e : ratR.mul r3 r3 = pwR ratR WSplit.hq 6 := by
    show ratR.mul (ratR.mul (ratR.mul (ratR.mul ratR.one WSplit.hq) WSplit.hq) WSplit.hq)
        (ratR.mul (ratR.mul (ratR.mul ratR.one WSplit.hq) WSplit.hq) WSplit.hq) =
      ratR.mul (ratR.mul (ratR.mul (ratR.mul (ratR.mul (ratR.mul ratR.one WSplit.hq) WSplit.hq) WSplit.hq) WSplit.hq) WSplit.hq) WSplit.hq
    generalize WSplit.hq = x
    lib_ring
  rw [e]
  show ratO.le (ratR.mul (pwR ratR WSplit.hq 6) WSplit.hq) (pwR ratR WSplit.hq 6)
  generalize pwR ratR WSplit.hq 6 = p at n ⊢
  generalize WSplit.hq = x at h1 ⊢
  exact StrongC.le_of _ _ (ratR.mul p (ratR.add ratR.one (ratR.neg x))) (by lib_ring) (ratO.mul_nonneg _ _ n h1)

/-- **the mass gap at strong coupling in infinite volume** (β₀ is the same for all gauge groups) -/
def StrongGap : Prop :=
  ∃ β0, qpos β0 ∧ ∀ G : GG, IsGaugeGrp G → (∀ f, f ∈ G.all → OnlyX G.N f) → ∀ (h : MP → Q) (hh : HaarOK G h) (β : Q),
    ratO.le ratR.zero β → ratO.le β β0 →
    ∀ fam : List (Q × List (Nat → MP)), (∀ t, t ∈ fam → ∀ F, F ∈ t.2 → IsLoc G h hh F) →
      ∃ w m : Nat, ∀ a0 t : Nat,
        let F : Nat → MP := fun H => famF H fam
        RNonneg (rSub (rScale (pwR ratR r3 t)
            (Cvac G h hh β (w + m + (a0 + 2) + t + 2) (lo G F (a0 + 2)) (mir G F (a0 + 2)) (lo G F 0)))
          (Cvac G h hh β (w + m + (a0 + 2) + t + 2) (lo G F (a0 + 2)) (mir G F (a0 + 2 + t)) (lo G F 0)))

theorem strong_gap_holds : StrongGap := by
  obtain ⟨β0, hβ0, H⟩ := gap_vac w7 r3 w7_pos
    (GapWilsonLim.pw_le1 ratR ratO one_nn _ hq_nn hq_le1 7) h98_w7
    (GapWilsonLim.pw_nnG ratR ratO one_nn _ hq_nn 3) (GapWilsonLim.pw_le1 ratR ratO one_nn _ hq_nn hq_le1 3) w7_r3
  refine ⟨β0, hβ0, fun G hG hOX h hh β hβ hββ fam hfam => ?_⟩
  exact H β hβ hββ G h hh hG.grp hOX hG.pos (Nat.mul_pos (Nat.mul_pos (Nat.succ_pos 1) hG.pos) hG.pos) fam hfam

end StrongGap

#print axioms StrongGap.w7_128
#print axioms StrongGap.h98_w7
#print axioms StrongGap.w7_r3
#print axioms StrongGap.strong_gap_holds
