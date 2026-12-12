/-
  bsd/KDom.lean — BSD goal T39F-E1c-2 (closing piece): for every NF g the ring K = ℚ[t]/(g) has no zero divisors:
      a·b = 0 in K  ⇒  a = 0 ∨ b = 0.
  If a ≠ 0, take the Bezout identity d = u·a + v·g of bsd/KEuclid (d | a, d | g). If d is a nonzero constant c,
  reduction modulo g (bsd/KHom) gives 1 = φ(c⁻¹)·φ(u)·a in K, so b = φ(c⁻¹)φ(u)·(a·b) = 0. If d has length ≥ 2,
  then g = c₂·d with c₂ constant (g is irreducible: NF), so d and g have the same length (bsd/PDeg.len_mul), and
  a = c₁·d is at least that long, against a being a remainder modulo g.
    zero_of_norm, mul_single, unit_d, dom
  Lean 4 core plus bsd/KHom, bsd/PDeg. Proofs by hand.
-/
import bsd.KHom
import bsd.PDeg

namespace KDom
open LibRat Open.RQ Open.BSDF Contrib.Edward388.T39FE3 KPoly KRed KRem KRing KCRing PolyRing KDiv KEuclid KHom
  PDeg DetChain

theorem zero_of_norm (c : Q) (h : pnorm [c] = [c]) : c ≠ zeroQ := fun hc => by
  rw [hc] at h
  have e : pnorm [zeroQ] = [] := rfl
  rw [e] at h
  exact nomatch h

theorem mz (x : Q) : addQ (mulQ x zeroQ) zeroQ = zeroQ := by
  show ratR.add (ratR.mul x ratR.zero) ratR.zero = ratR.zero
  lib_ring

/-- [x]·[y] = [x·y]. -/
theorem mul_single (x y : Q) : CEq (pmul [x] [y]) [mulQ x y] := fun k => by
  cases k with
  | zero => exact coef_pmul0 [x] [y]
  | succ k =>
    rw [coef_pmul_consS x [] [y] k]
    exact mz x

/-- [c⁻¹]·[c] = 1 in ℚ[t]. -/
theorem unit_d (c : Q) (hc : c ≠ zeroQ) (d : PolyRing.Pt) (hd : d.1 = [c]) :
    pRing.mul ⟨pnorm [invQ c], pn _⟩ d = pRing.one := by
  apply Subtype.ext
  show pnorm (pmul (pnorm [invQ c]) d.1) = [oneQ]
  rw [hd]
  have e : CEq (pmul (pnorm [invQ c]) [c]) [oneQ] :=
    ceq_trans (pmul_congrL [c] _ _ (cpn _)) (ceq_trans (mul_single (invQ c) c) (fun k => by rw [inv_mul c hc]))
  exact (canon_eq _ _ e).trans pone

/-- **ℚ[t]/(g) is a domain for every NF g.** -/
theorem dom (g : QP) (n : Nat) (hg : g.length = n + 1) (hg1 : coef g n = oneQ) (hnf : NF g) (a b : Kt g)
    (hab : (kRing g n hg hg1).mul a b = (kRing g n hg hg1).zero) : a.1 = [] ∨ b.1 = [] := by
  have na : pnorm a.1 = a.1 := by
    have t := (pmod_spec g n hg hg1 a.1).2
    rw [a.2] at t
    exact t
  have la : a.1.length < g.length := by
    have t := (pmod_spec g n hg hg1 a.1).1
    rw [a.2] at t
    exact t
  cases hA : a.1 with
  | nil => exact Or.inl rfl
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
        apply Or.inr
        have kb : b = (kRing g n hg hg1).zero := by
          calc b = (kRing g n hg hg1).mul (kRing g n hg hg1).one b := by lib_ring
            _ = (kRing g n hg hg1).mul ((kRing g n hg hg1).mul (phi g n hg hg1 ⟨pnorm [invQ c], pn _⟩)
                  ((kRing g n hg hg1).add ((kRing g n hg hg1).mul (phi g n hg hg1 u) a) ((kRing g n hg hg1).mul (phi g n hg hg1 v) (kRing g n hg hg1).zero))) b := by rw [← k1]
            _ = (kRing g n hg hg1).mul ((kRing g n hg hg1).mul (phi g n hg hg1 ⟨pnorm [invQ c], pn _⟩) (phi g n hg hg1 u)) ((kRing g n hg hg1).mul a b) := by lib_ring
            _ = (kRing g n hg hg1).mul ((kRing g n hg hg1).mul (phi g n hg hg1 ⟨pnorm [invQ c], pn _⟩) (phi g n hg hg1 u)) (kRing g n hg hg1).zero := by rw [hab]
            _ = (kRing g n hg hg1).zero := by lib_ring
        exact congrArg Subtype.val kb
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

end KDom

#print axioms KDom.zero_of_norm
#print axioms KDom.mz
#print axioms KDom.mul_single
#print axioms KDom.unit_d
#print axioms KDom.dom
