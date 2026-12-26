/-
  bsd/KInvC.lean — BSD goal T39F-E1e-3c (a computable inverse in K = Q[t]/(g), g in NF): with the computed Bezout
  triple (d, u, v) = egcd(a, g) of bsd/KEgcd, a nonzero a has d a nonzero constant [c] (the length argument of
  bsd/KDom: a nonconstant common divisor of a and the irreducible g would be as long as g), so
      kinv a = phi(c^-1) phi(u)        satisfies        kinv a * a = 1                                (kinv_mul)
  and 1 /= 0 in K (one_ne). These are the two field facts the chord-tangent group law (window 1's FD) needs.
    hd, isz, kinv          the zero test and the inverse, as functions
    single                 a nonzero common divisor of a /= 0 and g is a nonzero constant
    kinv_mul, isz_zero, one_ne
  Lean 4 core plus bsd/KEgcd, bsd/KDom. Proofs by hand.
-/
import bsd.KEgcd
import bsd.KDom

namespace KInvC
open LibRat Open.RQ Open.BSDF Contrib.Edward388.T39FE3 KPoly KRed KRem KRing KCRing PolyRing KDiv KEuclid KHom
  PDeg DetChain KEgcd KDom

local notation "Ad" => pRing.add
local notation "Mu" => pRing.mul

/-- The first coefficient (0 for the empty list). -/
def hd : QP → Q
  | [] => zeroQ
  | c :: _ => c

/-- The zero test of K: the empty list. -/
def isz {g : QP} (a : Kt g) : Bool :=
  match a.1 with
  | [] => true
  | _ :: _ => false

section
variable (g : QP) (n : Nat) (hg : g.length = n + 1) (hg1 : coef g n = oneQ)

/-- The computed inverse. -/
def kinv (a : Kt g) : Kt g :=
  (kRing g n hg hg1).mul
    (phi g n hg hg1 ⟨pnorm [invQ (hd (egcd g.length ⟨pnorm a.1, pn _⟩ ⟨pnorm g, pn _⟩).1.1)], pn _⟩)
    (phi g n hg hg1 (egcd g.length ⟨pnorm a.1, pn _⟩ ⟨pnorm g, pn _⟩).2.1)

include hg hg1 in
/-- **A nonzero common divisor of a nonzero element and g is a nonzero constant.** -/
theorem single (hnf : NF g) (a : Kt g) (na : pnorm a.1 = a.1) (x : Q) (l : QP) (hA : a.1 = x :: l)
    (d c1 c2 : PolyRing.Pt) (hc1 : (⟨a.1, na⟩ : PolyRing.Pt) = Mu c1 d) (hc2 : (⟨g, hnf.1⟩ : PolyRing.Pt) = Mu c2 d)
    (hz : d.1 = [] → a.1 = [] ∧ g = []) : ∃ c, d.1 = [c] ∧ c ≠ zeroQ := by
  have la : a.1.length < g.length := by
    have t := (pmod_spec g n hg hg1 a.1).1
    rw [a.2] at t
    exact t
  cases hd' : d.1 with
  | nil =>
    have t : x :: l = [] := hA.symm.trans (hz hd').1
    exact nomatch t
  | cons c rest =>
    cases rest with
    | nil =>
      exact ⟨c, rfl, zero_of_norm c (by have t := d.2; rw [hd'] at t; exact t)⟩
    | cons c' rest' =>
      have hG : g = pnorm (pmul c2.1 d.1) := congrArg Subtype.val hc2
      have ld : (pnorm d.1).length = (rest'.length + 1) + 1 := congrArg List.length (d.2.trans hd')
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

/-- The inverse identity from a Bezout triple of (a, g). -/
theorem inv_of (hnf : NF g) (a : Kt g) (na : pnorm a.1 = a.1) (x : Q) (l : QP) (hA : a.1 = x :: l)
    (t : PolyRing.Pt × PolyRing.Pt × PolyRing.Pt) (c1 c2 : PolyRing.Pt)
    (ed : t.1 = Ad (Mu t.2.1 ⟨a.1, na⟩) (Mu t.2.2 ⟨g, hnf.1⟩))
    (hc1 : (⟨a.1, na⟩ : PolyRing.Pt) = Mu c1 t.1) (hc2 : (⟨g, hnf.1⟩ : PolyRing.Pt) = Mu c2 t.1)
    (hz : t.1.1 = [] → a.1 = [] ∧ g = []) :
    (kRing g n hg hg1).mul ((kRing g n hg hg1).mul
      (phi g n hg hg1 ⟨pnorm [invQ (hd t.1.1)], pn _⟩) (phi g n hg hg1 t.2.1)) a = (kRing g n hg hg1).one := by
  obtain ⟨c, hc, hc0⟩ := single g n hg hg1 hnf a na x l hA t.1 c1 c2 hc1 hc2 hz
  have hdc : hd t.1.1 = c := by rw [hc]; rfl
  rw [hdc]
  have k1 : (kRing g n hg hg1).one = (kRing g n hg hg1).mul (phi g n hg hg1 ⟨pnorm [invQ c], pn _⟩)
      ((kRing g n hg hg1).add ((kRing g n hg hg1).mul (phi g n hg hg1 t.2.1) a)
        ((kRing g n hg hg1).mul (phi g n hg hg1 t.2.2) (kRing g n hg hg1).zero)) := by
    have s1 : (kRing g n hg hg1).one = phi g n hg hg1 (pRing.mul ⟨pnorm [invQ c], pn _⟩ t.1) :=
      (phi_one g n hg hg1).symm.trans (congrArg (phi g n hg hg1) (unit_d c hc0 t.1 hc).symm)
    have s2 := phi_mul g n hg hg1 ⟨pnorm [invQ c], pn _⟩ t.1
    have t1 := congrArg (phi g n hg hg1) ed
    have t2 := phi_add g n hg hg1 (pRing.mul t.2.1 ⟨a.1, na⟩) (pRing.mul t.2.2 ⟨g, hnf.1⟩)
    have t3 := phi_mul g n hg hg1 t.2.1 ⟨a.1, na⟩
    have t4 := phi_mul g n hg hg1 t.2.2 ⟨g, hnf.1⟩
    rw [phi_canon g n hg hg1 a na] at t3
    rw [phi_g g n hg hg1 hnf.1] at t4
    rw [t3, t4] at t2
    rw [t1.trans t2] at s2
    exact s1.trans s2
  rw [k1]
  lib_ring

theorem cons_of (a : Kt g) (h : isz a = false) : ∃ x l, a.1 = x :: l := by
  cases hA : a.1 with
  | nil =>
    have e : isz a = true := by
      show (match a.1 with | [] => true | _ :: _ => false) = true
      rw [hA]
    rw [e] at h
    exact nomatch h
  | cons x l => exact ⟨x, l, rfl⟩

/-- **kinv a * a = 1 for a nonzero a.** -/
theorem kinv_mul (hnf : NF g) (a : Kt g) (h : isz a = false) :
    (kRing g n hg hg1).mul (kinv g n hg hg1 a) a = (kRing g n hg hg1).one := by
  have na : pnorm a.1 = a.1 := by
    have t := (pmod_spec g n hg hg1 a.1).2
    rw [a.2] at t
    exact t
  have eA : (⟨pnorm a.1, pn _⟩ : PolyRing.Pt) = ⟨a.1, na⟩ := Subtype.ext na
  have eG : (⟨pnorm g, pn _⟩ : PolyRing.Pt) = ⟨g, hnf.1⟩ := Subtype.ext hnf.1
  show (kRing g n hg hg1).mul ((kRing g n hg hg1).mul
      (phi g n hg hg1 ⟨pnorm [invQ (hd (egcd g.length ⟨pnorm a.1, pn _⟩ ⟨pnorm g, pn _⟩).1.1)], pn _⟩)
      (phi g n hg hg1 (egcd g.length ⟨pnorm a.1, pn _⟩ ⟨pnorm g, pn _⟩).2.1)) a = (kRing g n hg hg1).one
  rw [eA, eG]
  obtain ⟨x, l, hA⟩ := cons_of g a h
  obtain ⟨ed, ⟨c1, hc1⟩, ⟨c2, hc2⟩, hz⟩ := egcd_bez g.length ⟨a.1, na⟩ ⟨g, hnf.1⟩ (Nat.le_refl _)
  exact inv_of g n hg hg1 hnf a na x l hA (egcd g.length ⟨a.1, na⟩ ⟨g, hnf.1⟩) c1 c2 ed hc1 hc2 hz

/-- **The zero test is sound.** -/
theorem isz_zero (a : Kt g) (h : isz a = true) : a = (kRing g n hg hg1).zero := by
  apply Subtype.ext
  show a.1 = []
  cases hA : a.1 with
  | nil => rfl
  | cons x l =>
    have e : isz a = false := by
      show (match a.1 with | [] => true | _ :: _ => false) = false
      rw [hA]
    rw [e] at h
    exact nomatch h

end

end KInvC

#print axioms KInvC.hd
#print axioms KInvC.isz
#print axioms KInvC.kinv
#print axioms KInvC.single
#print axioms KInvC.inv_of
#print axioms KInvC.cons_of
#print axioms KInvC.kinv_mul
#print axioms KInvC.isz_zero
