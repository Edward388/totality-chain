/-
  bsd/KInv.lean — BSD goal T39F-E1c-1d (division in K): for every NF g every nonzero a in K = ℚ[t]/(g) has an
  inverse: ∃ b, b·a = 1. Same Bezout argument as bsd/KDom.dom: d = u·a + v·g with d | a, d | g; d is a nonzero
  constant c (d of length ≥ 2 contradicts NF, as in KDom), so b = φ(c⁻¹)·φ(u).
    inv_ex
  Lean 4 core plus bsd/KDom. Proofs by hand.
-/
import bsd.KDom

namespace KInv
open LibRat Open.RQ Open.BSDF Contrib.Edward388.T39FE3 KPoly KRed KRem KRing KCRing PolyRing KDiv KEuclid KHom
  PDeg DetChain KDom

/-- **Every nonzero element of ℚ[t]/(g) is invertible** (NF g). -/
theorem inv_ex (g : QP) (n : Nat) (hg : g.length = n + 1) (hg1 : coef g n = oneQ) (hnf : NF g) (a : Kt g)
    (ha : a.1 ≠ []) : ∃ b : Kt g, (kRing g n hg hg1).mul b a = (kRing g n hg hg1).one := by
  have na : pnorm a.1 = a.1 := by
    have t := (pmod_spec g n hg hg1 a.1).2
    rw [a.2] at t
    exact t
  have la : a.1.length < g.length := by
    have t := (pmod_spec g n hg hg1 a.1).1
    rw [a.2] at t
    exact t
  cases hA : a.1 with
  | nil => exact (ha hA).elim
  | cons x l =>
    obtain ⟨d, u, v, ed, ⟨c1, hc1⟩, ⟨c2, hc2⟩, hz⟩ := bez g.length ⟨a.1, na⟩ ⟨g, hnf.1⟩ (Nat.le_refl _)
    cases hd : d.1 with
    | nil =>
      have t : x :: l = [] := hA.symm.trans (hz hd).1
      exact nomatch t
    | cons c rest =>
      cases rest with
      | nil =>
        -- d = [c], a unit
        have hc : c ≠ zeroQ := zero_of_norm c (by have t := d.2; rw [hd] at t; exact t)
        have k1 : (kRing g n hg hg1).one = (kRing g n hg hg1).mul (phi g n hg hg1 ⟨pnorm [invQ c], pn _⟩)
            ((kRing g n hg hg1).add ((kRing g n hg hg1).mul (phi g n hg hg1 u) a) ((kRing g n hg hg1).mul (phi g n hg hg1 v) (kRing g n hg hg1).zero)) := by
          have s1 : (kRing g n hg hg1).one = phi g n hg hg1 (pRing.mul ⟨pnorm [invQ c], pn _⟩ d) :=
            (phi_one g n hg hg1).symm.trans (congrArg (phi g n hg hg1) (unit_d c hc d hd).symm)
          have s2 := phi_mul g n hg hg1 ⟨pnorm [invQ c], pn _⟩ d
          have t1 := congrArg (phi g n hg hg1) ed
          have t2 := phi_add g n hg hg1 (pRing.mul u ⟨a.1, na⟩) (pRing.mul v ⟨g, hnf.1⟩)
          have t3 := phi_mul g n hg hg1 u ⟨a.1, na⟩
          have t4 := phi_mul g n hg hg1 v ⟨g, hnf.1⟩
          rw [phi_canon g n hg hg1 a na] at t3
          rw [phi_g g n hg hg1 hnf.1] at t4
          rw [t3, t4] at t2
          rw [t1.trans t2] at s2
          exact s1.trans s2
        refine ⟨(kRing g n hg hg1).mul (phi g n hg hg1 ⟨pnorm [invQ c], pn _⟩) (phi g n hg hg1 u), ?_⟩
        rw [k1]
        lib_ring
      | cons c' rest' =>
        -- d has length ≥ 2: g = c₂·d with c₂ a constant, so |d| = |g| ≤ |a| < |g|
        have hG : g = pnorm (pmul c2.1 d.1) := congrArg Subtype.val hc2
        have ld : (pnorm d.1).length = (rest'.length + 1) + 1 := congrArg List.length (d.2.trans hd)
        cases hC : c2.1 with
        | nil =>
          rw [hC] at hG
          have t : g.length = 0 := congrArg List.length hG
          exact (Nat.not_succ_le_zero 1 (t ▸ hnf.2.1)).elim
        | cons y ys =>
          cases ys with
          | cons y' ys' =>
            exact (hnf.2.2.2 c2.1 d.1
              (by rw [c2.2, hC]; exact Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _)))
              (by rw [ld]; exact Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _))) hG.symm).elim
          | nil =>
            have lc : (pnorm c2.1).length = 0 + 1 := congrArg List.length (c2.2.trans hC)
            have lg : g.length = (rest'.length + 1) + 0 + 1 := by
              rw [hG]; exact len_mul c2.1 d.1 0 (rest'.length + 1) lc ld
            have hA1 : a.1 = pnorm (pmul c1.1 d.1) := congrArg Subtype.val hc1
            cases hC1 : c1.1 with
            | nil =>
              have e0 : pnorm (pmul ([] : QP) d.1) = [] := rfl
              rw [hC1, hA, e0] at hA1
              exact nomatch hA1
            | cons z zs =>
              have l1 : (pnorm c1.1).length = zs.length + 1 := congrArg List.length (c1.2.trans hC1)
              have la' : a.1.length = (rest'.length + 1) + zs.length + 1 := by
                rw [hA1]; exact len_mul c1.1 d.1 zs.length (rest'.length + 1) l1 ld
              rw [la', lg] at la
              have h1 : rest'.length + 1 + zs.length + 1 ≤ rest'.length + 1 + 0 :=
                Nat.le_of_succ_le_succ la
              have h2 : rest'.length + 1 + 1 ≤ rest'.length + 1 + zs.length + 1 :=
                Nat.succ_le_succ (Nat.le_add_right _ _)
              exact (Nat.not_succ_le_self (rest'.length + 1) (Nat.le_trans h2 h1)).elim

end KInv

#print axioms KInv.inv_ex
