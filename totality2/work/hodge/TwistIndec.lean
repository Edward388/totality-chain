/-
  hodge/TwistIndec.lean — T41 cycle 284 (goal G27): irreducibility is invariant under every unit twist, symbolic m.

  Lean 4 core plus hodge/UnitInv (inverse), hodge/UnitMul (gcd_dvd, one_of_dvd_one), hodge/TwistBal (bal_twist, tw),
  hodge/APPairIrrGen (splitsG, splits_eq, splits_map), hodge/APPair1 (dvd_mod).
    inv_unit       v t ≡ 1 (m) ⇒ gcd v m = 1
    untwist        entries < m, v t ≡ 1 ⇒ v·(t·A) = A
    splits_all     a property of all entries passes to both halves of every splitting
    indec_twist    indec m c, entries < m, gcd t m = 1, m ≥ 2 ⇒ indec m (t·c)
    fam_orbit_indec   every unit twist of AP(a) + (2q+4a, 4q−8a) (a ≥ 1, q ≥ 8a) is irreducible
-/
import hodge.UnitInv
import hodge.APPairIrrGen2

namespace TwistIndec
open ModHand HalfGeneral Indecomp GcdHand APPair APPairIrrGen UnitMul TwistBal UnitInv

theorem inv_unit (v t m : Nat) (hm : 0 < m) (h : (v * t) % m = 1) : Nat.gcd v m = 1 := by
  have ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ := gcd_dvd v m
  generalize Nat.gcd v m = g at hi hj ⊢
  have ⟨c, hc⟩ := APPair1.dvd_mod g (v * t) m hm ⟨i * t, by rw [hi]; exact ((show (g)*(i)*(t) = (g)*((i)*(t)) from NatNorm.sound [g, i, t] (.mul (.mul (.var 0) (.var 1)) (.var 2)) (.mul (.var 0) (.mul (.var 1) (.var 2))) rfl))⟩ ⟨j, hj⟩
  rw [h] at hc
  exact one_of_dvd_one g c hc

theorem untwist (m t v : Nat) (hm : 0 < m) (h : (v * t) % m = 1) : ∀ A : List Nat,
    A.all (fun x => Nat.blt x m) = true → tw m v (tw m t A) = A
  | [], _ => rfl
  | x :: A, hA => by
    have hA' : (Nat.blt x m && A.all (fun x => Nat.blt x m)) = true := hA
    cases a : Nat.blt x m with
    | false => rw [a] at hA'; exact Bool.noConfusion hA'
    | true =>
      rw [a] at hA'
      show (v * ((t * x) % m)) % m :: tw m v (tw m t A) = x :: A
      rw [untwist m t v hm h A hA', mul_mod_right v (t * x) m hm, ((show (v)*((t)*(x)) = (x)*((v)*(t)) from NatNorm.sound [v, t, x] (.mul (.var 0) (.mul (.var 1) (.var 2))) (.mul (.var 2) (.mul (.var 0) (.var 1))) rfl)),
        ← mul_mod_right x (v * t) m hm, h, Nat.mul_one, mod_lt' x m (Nat.le_of_ble_eq_true a)]

theorem splits_all {α : Type} (q : α → Bool) : ∀ l : List α, l.all q = true →
    (splitsG l).all (fun p => p.1.all q && p.2.all q) = true := by
  intro l; induction l with
  | nil => intro _; rfl
  | cons x l ih =>
    intro h
    have h' : (q x && l.all q) = true := h
    cases a : q x with
    | false => rw [a] at h'; exact Bool.noConfusion h'
    | true =>
      rw [a] at h'
      have ih' := ih h'
      show ((splitsG l).flatMap (fun p => [(x :: p.1, p.2), (p.1, x :: p.2)])).all _ = true
      generalize splitsG l = L at ih'
      induction L with
      | nil => rfl
      | cons p L ihL =>
        have r : ((p.1.all q && p.2.all q) && L.all _) = true := ih'
        cases b1 : p.1.all q <;> cases b2 : p.2.all q <;> rw [b1, b2] at r
        · exact Bool.noConfusion r
        · exact Bool.noConfusion r
        · exact Bool.noConfusion r
        · show (((q x && p.1.all q) && p.2.all q) && ((p.1.all q && (q x && p.2.all q)) &&
              (List.flatMap (fun p => [(x :: p.1, p.2), (p.1, x :: p.2)]) L).all (fun p => p.1.all q && p.2.all q))) = true
          rw [a, b1, b2, ihL r]; rfl

/-- **Irreducibility is invariant under a unit twist.** -/
theorem indec_twist (m' t : Nat) (ht : Nat.gcd t (m' + 1 + 1) = 1) (c : List Nat)
    (hlt : c.all (fun x => Nat.blt x (m' + 1 + 1)) = true) (hc : indec (m' + 1 + 1) c = true) :
    indec (m' + 1 + 1) (tw (m' + 1 + 1) t c) = true := by
  have hm : 0 < m' + 1 + 1 := Nat.succ_pos _
  have ⟨v, hv⟩ := inverse t m' ht
  have hvu := inv_unit v t _ hm hv
  unfold indec at hc ⊢
  unfold tw
  rw [splits_eq, splits_map]
  rw [splits_eq] at hc
  rw [Reach49.all_map]
  apply all_imp _ _ _ _ (all_and _ _ _ (splits_all _ c hlt) hc)
  intro p hp
  have hp' : ((p.1.all (fun x => Nat.blt x (m' + 1 + 1)) && p.2.all (fun x => Nat.blt x (m' + 1 + 1))) &&
      (p.1.isEmpty || p.2.isEmpty || !(bal (m' + 1 + 1) p.1 && bal (m' + 1 + 1) p.2))) = true := hp
  cases s1 : p.1.all (fun x => Nat.blt x (m' + 1 + 1)) <;> cases s2 : p.2.all (fun x => Nat.blt x (m' + 1 + 1)) <;>
    rw [s1, s2] at hp'
  · exact Bool.noConfusion hp'
  · exact Bool.noConfusion hp'
  · exact Bool.noConfusion hp'
  · have em : ∀ l : List Nat, (l.map (fun x => (t * x) % (m' + 1 + 1))).isEmpty = l.isEmpty := fun l => by cases l <;> rfl
    show ((p.1.map _).isEmpty || (p.2.map _).isEmpty ||
      !(bal (m' + 1 + 1) (p.1.map (fun x => (t * x) % (m' + 1 + 1))) &&
        bal (m' + 1 + 1) (p.2.map (fun x => (t * x) % (m' + 1 + 1))))) = true
    rw [em, em]
    have back : ∀ A : List Nat, A.all (fun x => Nat.blt x (m' + 1 + 1)) = true →
        bal (m' + 1 + 1) (A.map (fun x => (t * x) % (m' + 1 + 1))) = true → bal (m' + 1 + 1) A = true := by
      intro A hA hb
      have := bal_twist _ v hm hvu _ hb
      rw [show A.map (fun x => (t * x) % (m' + 1 + 1)) = tw (m' + 1 + 1) t A from rfl, untwist _ t v hm hv A hA] at this
      exact this
    cases e1 : p.1.isEmpty <;> cases e2 : p.2.isEmpty <;> rw [e1, e2] at hp' <;> try rfl
    cases b1 : bal (m' + 1 + 1) p.1 <;> cases b2 : bal (m' + 1 + 1) p.2 <;> rw [b1, b2] at hp'
    · cases c1 : bal (m' + 1 + 1) (p.1.map (fun x => (t * x) % (m' + 1 + 1)))
      · rfl
      · rw [back p.1 s1 c1] at b1; exact Bool.noConfusion b1
    · cases c1 : bal (m' + 1 + 1) (p.1.map (fun x => (t * x) % (m' + 1 + 1)))
      · rfl
      · rw [back p.1 s1 c1] at b1; exact Bool.noConfusion b1
    · cases c2 : bal (m' + 1 + 1) (p.2.map (fun x => (t * x) % (m' + 1 + 1)))
      · cases bal (m' + 1 + 1) (p.1.map (fun x => (t * x) % (m' + 1 + 1))) <;> rfl
      · rw [back p.2 s2 c2] at b2; exact Bool.noConfusion b2
    · exact Bool.noConfusion hp'

/-- **Every unit twist of the first pair family is irreducible** (a ≥ 1, q = 8a + r, m = 32a + 4r). -/
theorem fam_orbit_indec (k r t : Nat) (ht : Nat.gcd t (32 * k + 30 + 4 * r + 1 + 1) = 1) :
    indec (32 * k + 30 + 4 * r + 1 + 1)
      (tw (32 * k + 30 + 4 * r + 1 + 1) t (co1.map (APPairIrrGen2.ev2 (k + 1) r))) = true := by
  have hm : 32 * (k + 1) + 4 * r = (32 * k + 30 + 4 * r) + 2 := ((show 32*((k) + 1) + 4*(r) = 32*(k) + 30 + 4*(r) + 2 from NatNorm.sound [k, r] (.add (.mul (.lit 32) (.add (.var 0) (.lit 1))) (.mul (.lit 4) (.var 1))) (.add (.add (.add (.mul (.lit 32) (.var 0)) (.lit 30)) (.mul (.lit 4) (.var 1))) (.lit 2)) rfl))
  apply indec_twist _ t ht
  · have := APPairIrrGen2.small_lt2 32 4 (k + 1) r (Nat.succ_pos k) co1 co1_small
    rw [hm] at this; exact this
  · exact APPairIrrGen2.fam_indec (k + 1) r (Nat.succ_pos k) _ hm

end TwistIndec

#print axioms TwistIndec.inv_unit
#print axioms TwistIndec.untwist
#print axioms TwistIndec.splits_all
#print axioms TwistIndec.indec_twist
#print axioms TwistIndec.fam_orbit_indec
