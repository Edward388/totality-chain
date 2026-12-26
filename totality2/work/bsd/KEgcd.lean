/-
  bsd/KEgcd.lean — BSD goal T39F-E1e-3b (a computable extended Euclid algorithm in Q[t]): with the computable
  quotient of bsd/KQuo, division with remainder by a nonzero b is a function (qd, rd), and
      egcd n a b = (d, u, v)
  satisfies the Bezout conclusion of bsd/KEuclid.bez (d = u a + v b, d | a, d | b, d = 0 only if a = b = 0) whenever
  |b| <= n (egcd_bez). The same steps as bez, with the witnesses written as functions.
    qd, rd, div_eq, rd_len   division with remainder as functions
    egcd, egcd_bez           the statement
  Lean 4 core plus bsd/KEuclid, bsd/KQuo. Proofs by hand.
-/
import bsd.KEuclid
import bsd.KQuo

namespace KEgcd
open LibRat Open.RQ Open.BSDF Contrib.Edward388.T39FE3 KPoly KRed KRem KRing PolyRing KDiv KEuclid KQuo DetChain

local notation "Ad" => pRing.add
local notation "Mu" => pRing.mul

/-- The quotient of a by a nonzero b. -/
def qd (a b : PolyRing.Pt) : PolyRing.Pt :=
  ⟨pnorm (pscale (invQ (lastD (pnorm b.1) zeroQ)) (pquo (monicOf b.1) a.1)), pn _⟩

theorem rd_norm (a b : PolyRing.Pt) (m : Nat) (hb : b.1.length = m + 1) :
    pnorm (pmod (monicOf b.1) a.1) = pmod (monicOf b.1) a.1 := by
  have hb' : (pnorm b.1).length = m + 1 := by rw [b.2]; exact hb
  exact (div_spec b.1 m hb' a.1).2.2

/-- The remainder of a by b (for b = [] the remainder modulo the empty list, unused). -/
def rd (a b : PolyRing.Pt) : PolyRing.Pt := ⟨pnorm (pmod (monicOf b.1) a.1), pn _⟩

theorem rd_eq (a b : PolyRing.Pt) (m : Nat) (hb : b.1.length = m + 1) : (rd a b).1 = pmod (monicOf b.1) a.1 :=
  rd_norm a b m hb

theorem rd_len (a b : PolyRing.Pt) (m : Nat) (hb : b.1.length = m + 1) : (rd a b).1.length < m + 1 := by
  have hb' : (pnorm b.1).length = m + 1 := by rw [b.2]; exact hb
  rw [rd_eq a b m hb]
  have t := (div_spec b.1 m hb' a.1).2.1
  exact t

/-- **a = r + q b.** -/
theorem div_eq (a b : PolyRing.Pt) (m : Nat) (hb : b.1.length = m + 1) : Ad (rd a b) (Mu (qd a b) b) = a := by
  apply Subtype.ext
  show pnorm (padd (rd a b).1 (pnorm (pmul (qd a b).1 b.1))) = a.1
  rw [rd_eq a b m hb]
  have hq : CEq a.1 (padd (pmod (monicOf b.1) a.1) (pmul (pquo (monicOf b.1) a.1) (monicOf b.1))) :=
    quo_spec (monicOf b.1) (a.1.length + 1) a.1
  have hm := monic_mul b.1 (pquo (monicOf b.1) a.1)
  have e : CEq (padd (pmod (monicOf b.1) a.1) (pnorm (pmul (qd a b).1 b.1))) a.1 :=
    ceq_trans (padd_congr (ceq_refl _) (ceq_trans (cpn _) (pmul_congrL b.1 _ _ (cpn _))))
      (ceq_symm (ceq_trans hq (padd_congr (ceq_refl _) hm)))
  exact (canon_eq _ _ e).trans a.2

/-- The extended Euclid algorithm with fuel n: (d, u, v). -/
def egcd : Nat → PolyRing.Pt → PolyRing.Pt → PolyRing.Pt × PolyRing.Pt × PolyRing.Pt
  | 0, a, _ => (a, pRing.one, pRing.zero)
  | _ + 1, a, ⟨[], _⟩ => (a, pRing.one, pRing.zero)
  | m + 1, a, ⟨x :: l, hb⟩ =>
    ((egcd m ⟨x :: l, hb⟩ (rd a ⟨x :: l, hb⟩)).1, (egcd m ⟨x :: l, hb⟩ (rd a ⟨x :: l, hb⟩)).2.2,
      Ad (egcd m ⟨x :: l, hb⟩ (rd a ⟨x :: l, hb⟩)).2.1
        (pRing.neg (Mu (egcd m ⟨x :: l, hb⟩ (rd a ⟨x :: l, hb⟩)).2.2 (qd a ⟨x :: l, hb⟩))))

/-- One Euclid step: a Bezout triple for (b, r) with a = r + q b gives one for (a, b). -/
theorem step (a b q r : PolyRing.Pt) (har : Ad r (Mu q b) = a) (x : Q) (l : QP) (hb : b.1 = x :: l)
    (t : PolyRing.Pt × PolyRing.Pt × PolyRing.Pt) (c1 c2 : PolyRing.Pt)
    (ed : t.1 = Ad (Mu t.2.1 b) (Mu t.2.2 r)) (hc1 : b = Mu c1 t.1) (hc2 : r = Mu c2 t.1)
    (hz : t.1.1 = [] → b.1 = [] ∧ r.1 = []) :
    t.1 = Ad (Mu t.2.2 a) (Mu (Ad t.2.1 (pRing.neg (Mu t.2.2 q))) b) ∧
      (∃ c, a = Mu c t.1) ∧ (∃ c, b = Mu c t.1) ∧ (t.1.1 = [] → a.1 = [] ∧ b.1 = []) := by
  subst har
  refine ⟨?_, ⟨Ad c2 (Mu q c1), ?_⟩, ⟨c1, hc1⟩, fun hd => ?_⟩
  · rw [ed]
    lib_ring
  · have e : Ad r (Mu q b) = Ad (Mu c2 t.1) (Mu q (Mu c1 t.1)) := by rw [← hc2, ← hc1]
    rw [e]
    lib_ring
  · have e := (hz hd).1
    rw [hb] at e
    exact nomatch e

/-- The base case: b = 0. -/
theorem base0 (a : PolyRing.Pt) (hb : pnorm ([] : QP) = []) :
    a = Ad (Mu pRing.one a) (Mu pRing.zero ⟨[], hb⟩) ∧ (∃ c, a = Mu c a) ∧
      (∃ c, (⟨[], hb⟩ : PolyRing.Pt) = Mu c a) ∧ (a.1 = [] → a.1 = [] ∧ ([] : QP) = []) := by
  have e : (⟨[], hb⟩ : PolyRing.Pt) = pRing.zero := Subtype.ext rfl
  rw [e]
  refine ⟨?_, ⟨pRing.one, ?_⟩, ⟨pRing.zero, ?_⟩, fun hd => ⟨hd, rfl⟩⟩
  · lib_ring
  · lib_ring
  · lib_ring

/-- **Bezout, computed.** -/
theorem egcd_bez : ∀ (n : Nat) (a b : PolyRing.Pt), b.1.length ≤ n →
    (egcd n a b).1 = Ad (Mu (egcd n a b).2.1 a) (Mu (egcd n a b).2.2 b) ∧
      (∃ c, a = Mu c (egcd n a b).1) ∧ (∃ c, b = Mu c (egcd n a b).1) ∧
      ((egcd n a b).1.1 = [] → a.1 = [] ∧ b.1 = [])
  | 0, a, ⟨[], hb⟩, _ => base0 a hb
  | 0, _, ⟨_ :: _, _⟩, h => (Nat.not_succ_le_zero _ h).elim
  | _ + 1, a, ⟨[], hb⟩, _ => base0 a hb
  | n + 1, a, ⟨x :: l, hb⟩, h => by
    have hr := rd_len a ⟨x :: l, hb⟩ l.length rfl
    have har := div_eq a ⟨x :: l, hb⟩ l.length rfl
    have hrn : (rd a ⟨x :: l, hb⟩).1.length ≤ n := Nat.le_trans (Nat.le_of_lt_succ hr) (Nat.le_of_succ_le_succ h)
    obtain ⟨ed, ⟨c1, hc1⟩, ⟨c2, hc2⟩, hz⟩ := egcd_bez n ⟨x :: l, hb⟩ (rd a ⟨x :: l, hb⟩) hrn
    exact step a ⟨x :: l, hb⟩ (qd a ⟨x :: l, hb⟩) (rd a ⟨x :: l, hb⟩) har x l rfl
      (egcd n ⟨x :: l, hb⟩ (rd a ⟨x :: l, hb⟩)) c1 c2 ed hc1 hc2 hz

end KEgcd

#print axioms KEgcd.qd
#print axioms KEgcd.rd_norm
#print axioms KEgcd.rd
#print axioms KEgcd.rd_eq
#print axioms KEgcd.rd_len
#print axioms KEgcd.div_eq
#print axioms KEgcd.egcd
#print axioms KEgcd.step
#print axioms KEgcd.base0
#print axioms KEgcd.egcd_bez
