/-
  hodge/APPairIrrGen2.lean — T41 cycle 278 (goal G21): AP(a) + (m/2 + 4a, m − 8a) is irreducible in m = 4q for every
  a ≥ 1 and q ≥ 8a. With q = 8a + r every entry is α·a + β·r (α as for a = 1), and the t = 1 test of APPairIrrGen
  works verbatim in two variables (a > 0).

  Lean 4 core plus hodge/APPairIrrGen (splitsG, splits_eq, splits_map, chk, chkSplit, small, sA, sB, sub_small, bal_t1,
  sumL, length_map', co1, co1_small, co1_splits), hodge/APPairGen, lib/NatNorm.
    lt_lin2, sumL_map2, small_lt2, lin_bal_false2, indec_lin2
    fam_indec       indec (32a + 4r) [a, 9a+r, 17a+2r, 25a+3r, 20a+2r, 24a+4r]    (a ≥ 1, every r)
    fam_indec_q     indec (4q) [a, a+q, a+2q, a+3q, 2q+4a, b]  for q ≥ 8a, a ≥ 1, 8a + b = 4q
  With APPairGen.ap_pair_bal_gen: balanced and irreducible.
-/
import hodge.APPairIrrGen
import hodge.APPairGen

namespace APPairIrrGen2
open ModHand HalfGeneral Indecomp GcdHand APPairIrrGen

def ev2 (a r : Nat) (c : Nat × Nat) : Nat := c.1 * a + c.2 * r

theorem sumL_map2 (a r : Nat) : ∀ S : List (Nat × Nat), sumL (S.map (ev2 a r)) = sA S * a + sB S * r
  | [] => by show 0 = 0 * a + 0 * r; exact ((show 0 = 0*(a) + 0*(r) from NatNorm.sound [a, r] (.lit 0) (.add (.mul (.lit 0) (.var 0)) (.mul (.lit 0) (.var 1))) rfl))
  | c :: S => by
    show c.1 * a + c.2 * r + sumL (S.map (ev2 a r)) = (c.1 + sA S) * a + (c.2 + sB S) * r
    rw [sumL_map2 a r S]
    exact ((show (c.1)*(a) + (c.2)*(r) + ((sA S)*(a) + (sB S)*(r)) = ((c.1) + (sA S))*(a) + ((c.2) + (sB S))*(r) from NatNorm.sound [c.1, c.2, sA S, sB S, a, r] (.add (.add (.mul (.var 0) (.var 4)) (.mul (.var 1) (.var 5))) (.add (.mul (.var 2) (.var 4)) (.mul (.var 3) (.var 5)))) (.add (.mul (.add (.var 0) (.var 2)) (.var 4)) (.mul (.add (.var 1) (.var 3)) (.var 5))) rfl))

theorem lt_lin2 (p b c d a r : Nat) (ha : 0 < a) (h1 : p < c) (h2 : b ≤ d) : p * a + b * r < c * a + d * r := by
  have ⟨x, hx⟩ := Nat.le.dest h1
  have ⟨y, hy⟩ := Nat.le.dest h2
  rw [← hx, ← hy, ((show ((p) + 1 + (x))*(a) + ((b) + (y))*(r) = (p)*(a) + (b)*(r) + ((a) + ((x)*(a) + (y)*(r))) from NatNorm.sound [p, x, b, y, a, r] (.add (.mul (.add (.add (.var 0) (.lit 1)) (.var 1)) (.var 4)) (.mul (.add (.var 2) (.var 3)) (.var 5))) (.add (.add (.mul (.var 0) (.var 4)) (.mul (.var 2) (.var 5))) (.add (.var 4) (.add (.mul (.var 1) (.var 4)) (.mul (.var 3) (.var 5))))) rfl))]
  exact Nat.lt_add_of_pos_right (Nat.lt_of_lt_of_le ha (Nat.le_add_right a _))

theorem small_lt2 (m0 m1 a r : Nat) (ha : 0 < a) : ∀ S : List (Nat × Nat), S.all (small m0 m1) = true →
    (S.map (ev2 a r)).all (fun x => Nat.blt x (m0 * a + m1 * r)) = true
  | [], _ => rfl
  | c :: S, h => by
    have h' : (small m0 m1 c && S.all (small m0 m1)) = true := h
    cases e : small m0 m1 c with
    | false => rw [e] at h'; exact Bool.noConfusion h'
    | true =>
      rw [e] at h'
      have a' : (Nat.blt c.1 m0 && Nat.ble c.2 m1) = true := e
      cases b1 : Nat.blt c.1 m0 <;> cases b2 : Nat.ble c.2 m1 <;> rw [b1, b2] at a'
      · exact Bool.noConfusion a'
      · exact Bool.noConfusion a'
      · exact Bool.noConfusion a'
      · show (Nat.blt (ev2 a r c) (m0 * a + m1 * r) && (S.map (ev2 a r)).all _) = true
        have lt : ev2 a r c < m0 * a + m1 * r :=
          lt_lin2 _ _ _ _ a r ha (Nat.le_of_ble_eq_true b1) (Nat.le_of_ble_eq_true b2)
        have : Nat.blt (ev2 a r c) (m0 * a + m1 * r) = true := Nat.ble_eq_true_of_le lt
        rw [this, small_lt2 m0 m1 a r ha S h']; rfl

theorem lin_bal_false2 (n m0 m1 a r : Nat) (ha : 0 < a) (hm : m0 * a + m1 * r = n + 2) (S : List (Nat × Nat))
    (hs : S.all (small m0 m1) = true) (hc : chk m0 m1 S = true) : bal (n + 2) (S.map (ev2 a r)) = false := by
  cases hb : bal (n + 2) (S.map (ev2 a r)) with
  | false => rfl
  | true =>
    have e := bal_t1 n _ (hm ▸ small_lt2 m0 m1 a r ha S hs) hb
    rw [sumL_map2, length_map', ← hm] at e
    have e2 : 2 * sA S * a + 2 * sB S * r = S.length * m0 * a + S.length * m1 * r := by
      rw [((show 2*(sA S)*(a) + 2*(sB S)*(r) = (sA S)*(a) + (sB S)*(r) + ((sA S)*(a) + (sB S)*(r)) from NatNorm.sound [sA S, sB S, a, r] (.add (.mul (.mul (.lit 2) (.var 0)) (.var 2)) (.mul (.mul (.lit 2) (.var 1)) (.var 3))) (.add (.add (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 3))) (.add (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 3)))) rfl)), e]
      exact ((show (S.length)*((m0)*(a) + (m1)*(r)) = (S.length)*(m0)*(a) + (S.length)*(m1)*(r) from NatNorm.sound [S.length, m0, m1, a, r] (.mul (.var 0) (.add (.mul (.var 1) (.var 3)) (.mul (.var 2) (.var 4)))) (.add (.mul (.mul (.var 0) (.var 1)) (.var 3)) (.mul (.mul (.var 0) (.var 2)) (.var 4))) rfl))
    have hc' : ((Nat.blt (2 * sA S) (S.length * m0) && Nat.ble (2 * sB S) (S.length * m1)) ||
        (Nat.blt (S.length * m0) (2 * sA S) && Nat.ble (S.length * m1) (2 * sB S))) = true := hc
    cases c1 : Nat.blt (2 * sA S) (S.length * m0) <;> cases c2 : Nat.ble (2 * sB S) (S.length * m1) <;>
      cases c3 : Nat.blt (S.length * m0) (2 * sA S) <;> cases c4 : Nat.ble (S.length * m1) (2 * sB S) <;>
      rw [c1, c2, c3, c4] at hc' <;> first
        | exact Bool.noConfusion hc'
        | exact absurd (e2 ▸ lt_lin2 _ _ _ _ a r ha (Nat.le_of_ble_eq_true c1) (Nat.le_of_ble_eq_true c2)) (Nat.lt_irrefl _)
        | exact absurd (e2 ▸ lt_lin2 _ _ _ _ a r ha (Nat.le_of_ble_eq_true c3) (Nat.le_of_ble_eq_true c4)) (Nat.lt_irrefl _)

theorem indec_lin2 (n m0 m1 a r : Nat) (ha : 0 < a) (hm : m0 * a + m1 * r = n + 2) (co : List (Nat × Nat))
    (hs : co.all (small m0 m1) = true) (hsp : (splitsG co).all (chkSplit m0 m1) = true) :
    indec (n + 2) (co.map (ev2 a r)) = true := by
  unfold indec
  rw [splits_eq, splits_map]
  have hb := APPair.all_and _ _ _ (sub_small m0 m1 co hs) hsp
  rw [Reach49.all_map]
  apply all_imp _ _ _ _ hb
  intro p hp
  have hp' : ((p.1.all (small m0 m1) && p.2.all (small m0 m1)) && chkSplit m0 m1 p) = true := hp
  cases s1 : p.1.all (small m0 m1) <;> cases s2 : p.2.all (small m0 m1) <;> rw [s1, s2] at hp'
  · exact Bool.noConfusion hp'
  · exact Bool.noConfusion hp'
  · exact Bool.noConfusion hp'
  · have hc : (p.1.isEmpty || p.2.isEmpty || chk m0 m1 p.1 || chk m0 m1 p.2) = true := hp'
    show ((p.1.map (ev2 a r)).isEmpty || (p.2.map (ev2 a r)).isEmpty ||
      !(bal (n + 2) (p.1.map (ev2 a r)) && bal (n + 2) (p.2.map (ev2 a r)))) = true
    have em : ∀ l : List (Nat × Nat), (l.map (ev2 a r)).isEmpty = l.isEmpty := fun l => by cases l <;> rfl
    rw [em, em]
    cases e1 : p.1.isEmpty
    · cases e2 : p.2.isEmpty
      · rw [e1, e2] at hc
        cases k1 : chk m0 m1 p.1
        · rw [k1] at hc
          have k2 : chk m0 m1 p.2 = true := hc
          rw [lin_bal_false2 n m0 m1 a r ha hm p.2 s2 k2]
          cases bal (n + 2) (p.1.map (ev2 a r)) <;> rfl
        · rw [lin_bal_false2 n m0 m1 a r ha hm p.1 s1 k1]; rfl
      · rfl
    · rfl

/-- **AP(a) + (m/2 + 4a, m − 8a) is irreducible in m = 4(8a + r), every a ≥ 1, r.** -/
theorem fam_indec (a r : Nat) (ha : 0 < a) (n : Nat) (hn : 32 * a + 4 * r = n + 2) :
    indec (n + 2) (co1.map (ev2 a r)) = true :=
  indec_lin2 n 32 4 a r ha hn co1 co1_small co1_splits

/-- The same in q: for a ≥ 1, q ≥ 8a and 8a + b = 4q, [a, a+q, a+2q, a+3q, 2q+4a, b] is irreducible. -/
theorem fam_indec_q (q a b : Nat) (ha : 0 < a) (hq : 8 * a ≤ q) (hb : 8 * a + b = 4 * q) :
    indec (4 * q) [a, a + q, a + 2 * q, a + 3 * q, 2 * q + 4 * a, b] = true := by
  have ⟨r, hr⟩ := Nat.le.dest hq
  have ⟨k, hk⟩ := Nat.le.dest ha
  have hn : 32 * a + 4 * r = (30 * a + 4 * r + 2 * k) + 2 := by
    rw [← hk]; exact ((show 32*(0 + 1 + (k)) + 4*(r) = 30*(0 + 1 + (k)) + 4*(r) + 2*(k) + 2 from NatNorm.sound [k, r] (.add (.mul (.lit 32) (.add (.add (.lit 0) (.lit 1)) (.var 0))) (.mul (.lit 4) (.var 1))) (.add (.add (.add (.mul (.lit 30) (.add (.add (.lit 0) (.lit 1)) (.var 0))) (.mul (.lit 4) (.var 1))) (.mul (.lit 2) (.var 0))) (.lit 2)) rfl))
  have e1 := fam_indec a r ha _ hn
  have hb' : b = 24 * a + 4 * r := by
    apply add_right_cancel' _ _ (8 * a)
    rw [Nat.add_comm b (8 * a), hb, ← hr]; exact ((show 4*(8*(a) + (r)) = 24*(a) + 4*(r) + 8*(a) from NatNorm.sound [a, r] (.mul (.lit 4) (.add (.mul (.lit 8) (.var 0)) (.var 1))) (.add (.add (.mul (.lit 24) (.var 0)) (.mul (.lit 4) (.var 1))) (.mul (.lit 8) (.var 0))) rfl))
  have eq : [a, a + q, a + 2 * q, a + 3 * q, 2 * q + 4 * a, b] = co1.map (ev2 a r) := by
    rw [hb', ← hr]
    show [a, a + (8 * a + r), a + 2 * (8 * a + r), a + 3 * (8 * a + r), 2 * (8 * a + r) + 4 * a, 24 * a + 4 * r]
      = [1 * a + 0 * r, 9 * a + 1 * r, 17 * a + 2 * r, 25 * a + 3 * r, 20 * a + 2 * r, 24 * a + 4 * r]
    rw [((show 1*(a) + 0*(r) = (a) from NatNorm.sound [a, r] (.add (.mul (.lit 1) (.var 0)) (.mul (.lit 0) (.var 1))) (.var 0) rfl)), ((show (a) + (8*(a) + (r)) = 9*(a) + 1*(r) from NatNorm.sound [a, r] (.add (.var 0) (.add (.mul (.lit 8) (.var 0)) (.var 1))) (.add (.mul (.lit 9) (.var 0)) (.mul (.lit 1) (.var 1))) rfl)), ((show (a) + 2*(8*(a) + (r)) = 17*(a) + 2*(r) from NatNorm.sound [a, r] (.add (.var 0) (.mul (.lit 2) (.add (.mul (.lit 8) (.var 0)) (.var 1)))) (.add (.mul (.lit 17) (.var 0)) (.mul (.lit 2) (.var 1))) rfl)),
      ((show (a) + 3*(8*(a) + (r)) = 25*(a) + 3*(r) from NatNorm.sound [a, r] (.add (.var 0) (.mul (.lit 3) (.add (.mul (.lit 8) (.var 0)) (.var 1)))) (.add (.mul (.lit 25) (.var 0)) (.mul (.lit 3) (.var 1))) rfl)), ((show 2*(8*(a) + (r)) + 4*(a) = 20*(a) + 2*(r) from NatNorm.sound [a, r] (.add (.mul (.lit 2) (.add (.mul (.lit 8) (.var 0)) (.var 1))) (.mul (.lit 4) (.var 0))) (.add (.mul (.lit 20) (.var 0)) (.mul (.lit 2) (.var 1))) rfl))]
  rw [eq, ← hr, ((show 4*(8*(a) + (r)) = 32*(a) + 4*(r) from NatNorm.sound [a, r] (.mul (.lit 4) (.add (.mul (.lit 8) (.var 0)) (.var 1))) (.add (.mul (.lit 32) (.var 0)) (.mul (.lit 4) (.var 1))) rfl)), hn]
  exact e1

end APPairIrrGen2

#print axioms APPairIrrGen2.sumL_map2
#print axioms APPairIrrGen2.lt_lin2
#print axioms APPairIrrGen2.lin_bal_false2
#print axioms APPairIrrGen2.indec_lin2
#print axioms APPairIrrGen2.fam_indec
#print axioms APPairIrrGen2.fam_indec_q
