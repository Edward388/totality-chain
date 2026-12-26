/-
  lib/TwoSqPiQ.lean — T46 shared library (G1515d3, Jacobi's two-square formula): the prime p = u² + v² (p odd).

  Q n = #{(a, b) : a ≥ 1, b ≥ 0, a² + b² = n}.  Points of norm p·n split by π ∣ a + bi and π' ∣ a + bi (π' = v + ui):
    Abool, Abool_of, Abool_to   Boolean test for inA (π ∣ a + bi)
    count_A        #{norm pn, π ∣ ·} = Q n   (bijection sigp / taup)
    incl_excl      x ⇒ a ∨ b  gives  [x] + [x ∧ a ∧ b] = [x ∧ a] + [x ∧ b]
    Q_pi           Q(pn) + C(n) = 2 Q(n),  C(n) = #{norm pn, π ∣ ·, π' ∣ ·}
    C_zero, C_eq   C(n) = 0 if p ∤ n;  C(pm) = Q(m)
    Q_pi_ndvd      p ∤ n ⇒ Q(pn) = 2 Q(n)
    Q_pi_dvd       Q(p·pm) + Q(m) = 2 Q(pm)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.TwoSqPiCount

namespace LibTwoSqPiQ
open LibMod LibSumScale LibTwoSqCount LibTwoSqP3 LibCountBij LibTwoSqP2 LibTwoSqPi LibTwoSqPiCount

def Abool (u v p a b : Nat) : Bool :=
  Nat.beq (md p (a * u + b * v)) 0 && Nat.beq (md p (b * u - a * v)) 0 && Nat.beq (md p (a * v - b * u)) 0

theorem and_split {x y : Bool} (h : (x && y) = true) : x = true ∧ y = true := by
  cases x <;> cases y
  · exact Bool.noConfusion h
  · exact Bool.noConfusion h
  · exact Bool.noConfusion h
  · exact ⟨rfl, rfl⟩

theorem Abool_of {u v p a b : Nat} (hp0 : 0 < p) (h : inA u v p a b) : Abool u v p a b = true := by
  obtain ⟨h1, h2, h3⟩ := h
  unfold Abool
  rw [md_zero_of_dvd hp0 h1, md_zero_of_dvd hp0 h2, md_zero_of_dvd hp0 h3]; rfl

theorem Abool_to {u v p a b : Nat} (h : Abool u v p a b = true) : inA u v p a b := by
  unfold Abool at h
  obtain ⟨h12, h3⟩ := and_split h
  obtain ⟨h1, h2⟩ := and_split h12
  exact ⟨dvd_of_md_zero (Nat.eq_of_beq_eq_true h1), dvd_of_md_zero (Nat.eq_of_beq_eq_true h2),
    dvd_of_md_zero (Nat.eq_of_beq_eq_true h3)⟩

/-- points of norm p·n with π ∣ a + bi -/
def RA (u v p n j : Nat) : Bool :=
  P (p * n) (p * n + 1) j && Abool u v p (dv (p * n + 1) j) (md (p * n + 1) j)

/-- points of norm p·n divisible by both π and π' -/
def RAB (u v p n j : Nat) : Bool := RA u v p n j && Abool v u p (dv (p * n + 1) j) (md (p * n + 1) j)

theorem Q_P (n : Nat) : Q n = S1 (fun i => cond (P n (n + 1) i) 1 0) ((n + 1) * (n + 1)) := by
  rw [Q_Qb, Qb_QP _ _ (Nat.zero_lt_succ _)]

theorem count_A {u v p : Nat} (hp : u * u + v * v = p) (hp0 : 0 < p) (hu : 1 ≤ u) (hv : 1 ≤ v) (n : Nat) :
    S1 (fun j => cond (RA u v p n j) 1 0) ((p * n + 1) * (p * n + 1)) = Q n := by
  rw [Q_P]
  symm
  refine count_bij _ _ (P n (n + 1)) (RA u v p n)
    (fun i => (p * n + 1) * (sigp u v (dv (n + 1) i) (md (n + 1) i)).1 + (sigp u v (dv (n + 1) i) (md (n + 1) i)).2)
    (fun j => (n + 1) * (taup u v p (dv (p * n + 1) j) (md (p * n + 1) j)).1 + (taup u v p (dv (p * n + 1) j) (md (p * n + 1) j)).2)
    (fun i _ hq => ?_) (fun j _ hq => ?_) (fun j _ hq => ?_) (fun i _ hq => ?_)
  · obtain ⟨hc, hn⟩ := P_true hq
    obtain ⟨ha, hab, hA, _⟩ := sigp_spec hp hp0 hv hc hn
    have hA' := lt_of_sq (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq hab))
    have hB' := lt_of_sq (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_of_eq hab))
    refine ⟨enc_lt hA' hB', ?_⟩
    unfold RA
    rw [P_mk ha hab hB', (dec hB').1, (dec hB').2, Abool_of hp0 hA]; rfl
  · unfold RA at hq
    obtain ⟨hP1, hA1⟩ := and_split hq
    obtain ⟨ha, hab⟩ := P_true hP1
    obtain ⟨hc, hcd, _⟩ := taup_spec hp hp0 hu ha hab (Abool_to hA1)
    have hC := lt_of_sq (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq hcd))
    have hD := lt_of_sq (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_of_eq hcd))
    exact ⟨enc_lt hC hD, P_mk hc hcd hD⟩
  · unfold RA at hq
    obtain ⟨hP1, hA1⟩ := and_split hq
    obtain ⟨ha, hab⟩ := P_true hP1
    obtain ⟨_, hcd, hs⟩ := taup_spec hp hp0 hu ha hab (Abool_to hA1)
    have hD := lt_of_sq (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_of_eq hcd))
    show (p * n + 1) * (sigp u v (dv (n + 1) _) (md (n + 1) _)).1 + (sigp u v (dv (n + 1) _) (md (n + 1) _)).2 = j
    rw [(dec hD).1, (dec hD).2, hs]
    exact (spec (p * n + 1) j).symm
  · obtain ⟨hc, hn⟩ := P_true hq
    obtain ⟨_, hab, _, ht⟩ := sigp_spec hp hp0 hv hc hn
    have hB' := lt_of_sq (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_of_eq hab))
    show (n + 1) * (taup u v p (dv (p * n + 1) _) (md (p * n + 1) _)).1 + (taup u v p (dv (p * n + 1) _) (md (p * n + 1) _)).2 = i
    rw [(dec hB').1, (dec hB').2, ht]
    exact (spec (n + 1) i).symm

theorem incl_excl (x a b : Bool) (h : x = true → a = true ∨ b = true) :
    cond x 1 0 + cond (x && a && b) 1 0 = cond (x && a) 1 0 + cond (x && b) 1 0 := by
  cases x
  · rfl
  · cases a <;> cases b
    · exfalso; cases h rfl with
      | inl e => exact Bool.noConfusion e
      | inr e => exact Bool.noConfusion e
    · rfl
    · rfl
    · rfl

theorem Q_pi {u v p : Nat} (hp : u * u + v * v = p) (hP : ∀ d, d ∣ p → d = 1 ∨ d = p) (hu : 1 ≤ u) (hv : 1 ≤ v) (n : Nat) :
    Q (p * n) + S1 (fun j => cond (RAB u v p n j) 1 0) ((p * n + 1) * (p * n + 1)) = Q n + Q n := by
  have hp0 : 0 < p := Nat.lt_of_le_of_lt (Nat.zero_le u) (lt_p hp hv)
  have hp' : v * v + u * u = p := by rw [← hp]; lib_nat
  have eB : S1 (fun j => cond (RA v u p n j) 1 0) ((p * n + 1) * (p * n + 1)) = Q n := count_A hp' hp0 hv hu n
  rw [show Q n + Q n = S1 (fun j => cond (RA u v p n j) 1 0) ((p * n + 1) * (p * n + 1))
      + S1 (fun j => cond (RA v u p n j) 1 0) ((p * n + 1) * (p * n + 1)) by rw [count_A hp hp0 hu hv n, eB]]
  rw [Q_P, ← S1_add2, ← S1_add2]
  refine S1_ext _ _ _ (fun j _ => ?_)
  show cond (P (p * n) (p * n + 1) j) 1 0
      + cond (P (p * n) (p * n + 1) j && Abool u v p (dv (p * n + 1) j) (md (p * n + 1) j)
          && Abool v u p (dv (p * n + 1) j) (md (p * n + 1) j)) 1 0
    = cond (P (p * n) (p * n + 1) j && Abool u v p (dv (p * n + 1) j) (md (p * n + 1) j)) 1 0
      + cond (P (p * n) (p * n + 1) j && Abool v u p (dv (p * n + 1) j) (md (p * n + 1) j)) 1 0
  refine incl_excl _ _ _ (fun hx => ?_)
  obtain ⟨_, hab⟩ := P_true hx
  cases inA_or hp hP hu hv hab with
  | inl h => exact Or.inl (Abool_of hp0 h)
  | inr h => exact Or.inr (Abool_of hp0 h)

theorem RAB_dvd {u v p n j : Nat} (hp : u * u + v * v = p) (hP : ∀ d, d ∣ p → d = 1 ∨ d = p) (h2 : ¬ p ∣ 2)
    (hu : 1 ≤ u) (hv : 1 ≤ v) (h : RAB u v p n j = true) :
    1 ≤ dv (p * n + 1) j ∧ dv (p * n + 1) j * dv (p * n + 1) j + md (p * n + 1) j * md (p * n + 1) j = p * n
      ∧ p ∣ dv (p * n + 1) j ∧ p ∣ md (p * n + 1) j := by
  unfold RAB RA at h
  obtain ⟨h12, hB⟩ := and_split h
  obtain ⟨hP1, hA⟩ := and_split h12
  obtain ⟨ha, hab⟩ := P_true hP1
  exact ⟨ha, hab, both_dvd hp hP h2 hu hv (Abool_to hA) (Abool_to hB)⟩

theorem C_zero {u v p : Nat} (hp : u * u + v * v = p) (hP : ∀ d, d ∣ p → d = 1 ∨ d = p) (h2 : ¬ p ∣ 2)
    (hu : 1 ≤ u) (hv : 1 ≤ v) {n : Nat} (hn : ¬ p ∣ n) :
    S1 (fun j => cond (RAB u v p n j) 1 0) ((p * n + 1) * (p * n + 1)) = 0 := by
  have hp0 : 0 < p := Nat.lt_of_le_of_lt (Nat.zero_le u) (lt_p hp hv)
  refine (S1_ext _ (fun _ => 0) _ (fun j _ => ?_)).trans (S1_zero_fn _)
  cases e : RAB u v p n j
  · rfl
  · exfalso
    obtain ⟨_, hab, ⟨a', ha'⟩, ⟨b', hb'⟩⟩ := RAB_dvd hp hP h2 hu hv e
    rw [ha', hb'] at hab
    exact hn ⟨a' * a' + b' * b', cancel_p hp0 (by rw [← hab]; lib_nat)⟩

theorem C_eq {u v p : Nat} (hp : u * u + v * v = p) (hP : ∀ d, d ∣ p → d = 1 ∨ d = p) (h2 : ¬ p ∣ 2)
    (hu : 1 ≤ u) (hv : 1 ≤ v) (m : Nat) :
    S1 (fun j => cond (RAB u v p (p * m) j) 1 0) ((p * (p * m) + 1) * (p * (p * m) + 1)) = Q m := by
  have hp0 : 0 < p := Nat.lt_of_le_of_lt (Nat.zero_le u) (lt_p hp hv)
  rw [Q_P]
  symm
  refine count_bij _ _ (P m (m + 1)) (RAB u v p (p * m))
    (fun i => (p * (p * m) + 1) * (p * dv (m + 1) i) + p * md (m + 1) i)
    (fun j => (m + 1) * dv p (dv (p * (p * m) + 1) j) + dv p (md (p * (p * m) + 1) j))
    (fun i _ hq => ?_) (fun j _ hq => ?_) (fun j _ hq => ?_) (fun i _ hq => ?_)
  · obtain ⟨ha, hab⟩ := P_true hq
    have ha1 : 1 ≤ p * dv (m + 1) i := Nat.mul_le_mul hp0 ha
    have hab' : p * dv (m + 1) i * (p * dv (m + 1) i) + p * md (m + 1) i * (p * md (m + 1) i) = p * (p * m) := by
      rw [show p * dv (m + 1) i * (p * dv (m + 1) i) + p * md (m + 1) i * (p * md (m + 1) i)
        = p * (p * (dv (m + 1) i * dv (m + 1) i + md (m + 1) i * md (m + 1) i)) by lib_nat, hab]
    have hA' := lt_of_sq (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq hab'))
    have hB' := lt_of_sq (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_of_eq hab'))
    refine ⟨enc_lt hA' hB', ?_⟩
    unfold RAB RA
    rw [P_mk ha1 hab' hB', (dec hB').1, (dec hB').2, Abool_of hp0 (inA_of_dvd ⟨_, rfl⟩ ⟨_, rfl⟩),
      Abool_of hp0 (inA_of_dvd ⟨_, rfl⟩ ⟨_, rfl⟩)]; rfl
  · obtain ⟨ha, hab, ⟨a', ha'⟩, ⟨b', hb'⟩⟩ := RAB_dvd hp hP h2 hu hv hq
    rw [ha', hb'] at hab
    rw [ha'] at ha
    rw [ha', hb', dv_mul hp0, dv_mul hp0]
    have hm : a' * a' + b' * b' = m := cancel_p hp0 (cancel_p hp0 (by rw [← hab]; lib_nat))
    have hC := lt_of_sq (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq hm))
    have hD := lt_of_sq (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_of_eq hm))
    exact ⟨enc_lt hC hD, P_mk (pos_of_mul ha rfl) hm hD⟩
  · obtain ⟨_, hab, ⟨a', ha'⟩, ⟨b', hb'⟩⟩ := RAB_dvd hp hP h2 hu hv hq
    rw [ha', hb'] at hab
    have hm : a' * a' + b' * b' = m := cancel_p hp0 (cancel_p hp0 (by rw [← hab]; lib_nat))
    have hD := lt_of_sq (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_of_eq hm))
    show (p * (p * m) + 1) * (p * dv (m + 1) ((m + 1) * dv p (dv (p * (p * m) + 1) j) + dv p (md (p * (p * m) + 1) j)))
      + p * md (m + 1) ((m + 1) * dv p (dv (p * (p * m) + 1) j) + dv p (md (p * (p * m) + 1) j)) = j
    rw [ha', hb', dv_mul hp0, dv_mul hp0, (dec hD).1, (dec hD).2, ← ha', ← hb']
    exact (spec (p * (p * m) + 1) j).symm
  · obtain ⟨_, hab⟩ := P_true hq
    have hab' : p * dv (m + 1) i * (p * dv (m + 1) i) + p * md (m + 1) i * (p * md (m + 1) i) = p * (p * m) := by
      rw [show p * dv (m + 1) i * (p * dv (m + 1) i) + p * md (m + 1) i * (p * md (m + 1) i)
        = p * (p * (dv (m + 1) i * dv (m + 1) i + md (m + 1) i * md (m + 1) i)) by lib_nat, hab]
    have hB' := lt_of_sq (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_of_eq hab'))
    show (m + 1) * dv p (dv (p * (p * m) + 1) ((p * (p * m) + 1) * (p * dv (m + 1) i) + p * md (m + 1) i))
      + dv p (md (p * (p * m) + 1) ((p * (p * m) + 1) * (p * dv (m + 1) i) + p * md (m + 1) i)) = i
    rw [(dec hB').1, (dec hB').2, dv_mul hp0, dv_mul hp0]
    exact (spec (m + 1) i).symm

theorem Q_pi_ndvd {u v p : Nat} (hp : u * u + v * v = p) (hP : ∀ d, d ∣ p → d = 1 ∨ d = p) (h2 : ¬ p ∣ 2)
    (hu : 1 ≤ u) (hv : 1 ≤ v) {n : Nat} (hn : ¬ p ∣ n) : Q (p * n) = Q n + Q n := by
  have h := Q_pi hp hP hu hv n
  rw [C_zero hp hP h2 hu hv hn, Nat.add_zero] at h
  exact h

theorem Q_pi_dvd {u v p : Nat} (hp : u * u + v * v = p) (hP : ∀ d, d ∣ p → d = 1 ∨ d = p) (h2 : ¬ p ∣ 2)
    (hu : 1 ≤ u) (hv : 1 ≤ v) (m : Nat) : Q (p * (p * m)) + Q m = Q (p * m) + Q (p * m) := by
  have h := Q_pi hp hP hu hv (p * m)
  rw [C_eq hp hP h2 hu hv m] at h
  exact h

end LibTwoSqPiQ

#print axioms LibTwoSqPiQ.and_split
#print axioms LibTwoSqPiQ.Abool_of
#print axioms LibTwoSqPiQ.Abool_to
#print axioms LibTwoSqPiQ.Q_P
#print axioms LibTwoSqPiQ.count_A
#print axioms LibTwoSqPiQ.incl_excl
#print axioms LibTwoSqPiQ.Q_pi
#print axioms LibTwoSqPiQ.RAB_dvd
#print axioms LibTwoSqPiQ.C_zero
#print axioms LibTwoSqPiQ.C_eq
#print axioms LibTwoSqPiQ.Q_pi_ndvd
#print axioms LibTwoSqPiQ.Q_pi_dvd
