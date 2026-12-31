/-
  lib/acc/AccW5Ab.lean — T46 shared library, P vs NP cell 5' (round 1539, S5-d route P2b, step 1). One AccG gate
  over literals cannot compute an OR of pairwise ANDs. fk k x is the OR over m < k of x (2m) && x (2m+1); a gate
  reads the literals dr x j (j < 4k) with weights w j and outputs g (sum mod M) (sum == 0). dep1_fail: for every
  M >= 1, k >= M + 2, weights w and g, some x makes the gate differ from fk k x. Proof: if every weight is 0 the gate
  is constant; otherwise a literal of positive weight is kept true, and two pairs i, j (not the pair of that
  literal's variable) whose second variables have the same weight class mod M (pigeonhole, php_eq) give inputs
  xA (pair i full) and xB (pair j half, pair i half) with the same sum mod M and nonzero sums.
  Reuses blt_ge (BoolNat), gsum_zero (AccHashAvg), php_eq, le_gsum, gsum_pairs. Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccW5FmC
import lib.acc.AccSubEnum
import lib.acc.AccPhpEq
import lib.acc.AccM2M3And
namespace LibAccW5Ab
set_option autoImplicit false
open LibMod (md dv md_lt md_add_mul md_add_l md_add_r beq_true beq_self)
open LibAccDep2Sep (gsum gsum_congr)
open LibAccW5Split (bI)
open LibAccW5Lit (dr)
open LibAccSubEnum (gsum_pairs dm2_even dm2_odd)
open LibAccPhpEq (php_eq)
open LibAccM2M3And (le_gsum)
open LibAccZ6Zs7 (allR allR_spec)
open LibAccSubXor (bne)
open LibAccW5FmC (two_lt)

def orK (x : Nat → Bool) : Nat → Bool
  | 0 => false
  | m + 1 => orK x m || (x (2 * m) && x (2 * m + 1))

def S (w : Nat → Nat) (k : Nat) (x : Nat → Bool) : Nat := gsum (fun j => w j * bI (dr x j)) (2 * (2 * k))

def tv (w : Nat → Nat) (v : Nat) (b : Bool) : Nat := w (2 * v) * bI b + w (2 * v + 1) * bI (!b)

theorem orK_true (x : Nat → Bool) (m : Nat) (h : (x (2 * m) && x (2 * m + 1)) = true) : ∀ k, m < k → orK x k = true
  | 0, hk => absurd hk (Nat.not_lt_zero m)
  | k + 1, hk => by
    show (orK x k || (x (2 * k) && x (2 * k + 1))) = true
    cases Nat.lt_or_ge m k with
    | inl hl => rw [orK_true x m h k hl]; rfl
    | inr hg =>
      have e : m = k := Nat.le_antisymm (Nat.le_of_lt_succ hk) hg
      rw [← e, h]
      cases orK x m <;> rfl

theorem orK_false (x : Nat → Bool) : ∀ k, (∀ m, m < k → (x (2 * m) && x (2 * m + 1)) = false) → orK x k = false
  | 0, _ => rfl
  | k + 1, h => by
    show (orK x k || (x (2 * k) && x (2 * k + 1))) = false
    rw [orK_false x k (fun m hm => h m (Nat.lt_succ_of_lt hm)), h k (Nat.lt_succ_self k)]
    rfl

/-- the gate sum is a sum over variables. -/
theorem S_vars (w : Nat → Nat) (k : Nat) (x : Nat → Bool) : S w k x = gsum (fun v => tv w v (x v)) (2 * k) := by
  unfold S
  rw [gsum_pairs]
  exact gsum_congr _ _ _ (fun q _ => by
    show w (2 * q) * bI (dr x (2 * q)) + w (2 * q + 1) * bI (dr x (2 * q + 1)) = _
    unfold dr
    rw [(dm2_even q).1, (dm2_even q).2, (dm2_odd q).1, (dm2_odd q).2]
    rfl)

/-- changing a sum at one place. -/
theorem gsum_one (F G : Nat → Nat) (p : Nat) (hFG : ∀ v, v ≠ p → F v = G v) :
    ∀ N, p < N → gsum F N + G p = gsum G N + F p
  | 0, hp => absurd hp (Nat.not_lt_zero p)
  | N + 1, hp => by
    show gsum F N + F N + G p = gsum G N + G N + F p
    cases Nat.lt_or_ge p N with
    | inl hpN =>
      have ih := gsum_one F G p hFG N hpN
      have e : F N = G N := hFG N (fun h => Nat.lt_irrefl N (h ▸ hpN))
      rw [e]
      have h1 : gsum F N + G N + G p = (gsum F N + G p) + G N := by lib_nat
      have h2 : gsum G N + G N + F p = (gsum G N + F p) + G N := by lib_nat
      rw [h1, h2, ih]
    | inr hpN =>
      have eq : p = N := Nat.le_antisymm (Nat.le_of_lt_succ hp) hpN
      have hc : gsum F N = gsum G N := gsum_congr F G N (fun v hv => hFG v (fun h => by
        rw [h, eq] at hv
        exact Nat.lt_irrefl N hv))
      rw [eq, hc]
      generalize gsum G N = s
      lib_nat

/-- changing a sum at two places. -/
theorem gsum_two (F G : Nat → Nat) (p q : Nat) (hpq : p ≠ q) (hFG : ∀ v, v ≠ p → v ≠ q → F v = G v)
    (N : Nat) (hp : p < N) (hq : q < N) : gsum F N + G p + G q = gsum G N + F p + F q := by
  have hHp : cond (Nat.beq p p) (G p) (F p) = G p := by rw [beq_self]; rfl
  have hHq : cond (Nat.beq q p) (G q) (F q) = F q := by rw [bne q p (fun h => hpq h.symm)]; rfl
  have a1 := gsum_one F (fun v => cond (Nat.beq v p) (G v) (F v)) p (fun v hv => by
    show F v = cond (Nat.beq v p) (G v) (F v)
    rw [bne v p hv]; rfl) N hp
  have a2 := gsum_one (fun v => cond (Nat.beq v p) (G v) (F v)) G q (fun v hv => by
    show cond (Nat.beq v p) (G v) (F v) = G v
    cases Nat.decEq v p with
    | isTrue h => rw [h, beq_self]; rfl
    | isFalse h => rw [bne v p h]; exact hFG v h hv) N hq
  rw [hHp] at a1
  rw [hHq] at a2
  rw [a1]
  generalize gsum (fun v => cond (Nat.beq v p) (G v) (F v)) N = H at a2 ⊢
  have e : H + F p + G q = (H + G q) + F p := by lib_nat
  rw [e, a2]
  lib_nat

theorem modcanc (M' D E Pi Ni Pj Nj : Nat) (h : D + Ni + Pj = E + Pi + Nj)
    (hc : md (M' + 1) (Pi + M' * Ni) = md (M' + 1) (Pj + M' * Nj)) : md (M' + 1) D = md (M' + 1) E := by
  have hn : 0 < M' + 1 := Nat.zero_lt_succ M'
  have h1 : D + (Pj + M' * Nj) + (M' + 1) * Ni = E + (Pi + M' * Ni) + (M' + 1) * Nj := by
    have l : D + (Pj + M' * Nj) + (M' + 1) * Ni = (D + Ni + Pj) + M' * Ni + M' * Nj := by lib_nat
    have r : E + (Pi + M' * Ni) + (M' + 1) * Nj = (E + Pi + Nj) + M' * Ni + M' * Nj := by lib_nat
    rw [l, r, h]
  have h2 : md (M' + 1) (D + (Pj + M' * Nj)) = md (M' + 1) (E + (Pi + M' * Ni)) := by
    rw [← md_add_mul hn (D + (Pj + M' * Nj)) Ni, ← md_add_mul hn (E + (Pi + M' * Ni)) Nj, h1]
  have h3 : md (M' + 1) (D + (Pi + M' * Ni)) = md (M' + 1) (E + (Pi + M' * Ni)) := by
    rw [← md_add_r hn D (Pi + M' * Ni), hc, md_add_r hn, h2]
  generalize Pi + M' * Ni = C at h3
  have c1 : md (M' + 1) D = md (M' + 1) (D + C + M' * C) := by
    have e : D + C + M' * C = D + (M' + 1) * C := by lib_nat
    rw [e, md_add_mul hn]
  have c2 : md (M' + 1) E = md (M' + 1) (E + C + M' * C) := by
    have e : E + C + M' * C = E + (M' + 1) * C := by lib_nat
    rw [e, md_add_mul hn]
  rw [c1, c2, ← md_add_l hn (D + C) (M' * C), h3, md_add_l hn]

/-- skip index mu. -/
def pm (mu t : Nat) : Nat := cond (Nat.blt t mu) t (t + 1)

theorem pm_ne (mu t : Nat) : pm mu t ≠ mu := by
  unfold pm
  cases h : Nat.blt t mu
  · show t + 1 ≠ mu
    exact fun e => Nat.lt_irrefl mu (Nat.lt_of_le_of_lt (LibBoolNat.blt_ge h) (e ▸ Nat.lt_succ_self t))
  · show t ≠ mu
    intro e
    rw [e] at h
    exact Nat.lt_irrefl mu (Nat.le_of_ble_eq_true h)

theorem pm_le (mu t : Nat) : pm mu t ≤ t + 1 := by
  unfold pm
  cases Nat.blt t mu
  · exact Nat.le_refl _
  · exact Nat.le_succ t

theorem pm_lt (mu a b : Nat) (h : a < b) : pm mu a < pm mu b := by
  unfold pm
  cases ha : Nat.blt a mu <;> cases hb : Nat.blt b mu
  · exact Nat.succ_lt_succ h
  · exact absurd (Nat.lt_of_lt_of_le (Nat.le_of_ble_eq_true hb) (LibBoolNat.blt_ge ha)) (Nat.not_lt_of_le (Nat.le_of_lt h))
  · exact Nat.lt_succ_of_lt h
  · exact h

theorem twice_inj (a b : Nat) (h : 2 * a = 2 * b) : a = b := by
  rw [← (dm2_even a).2, h, (dm2_even b).2]

theorem odd_ne_even (a b : Nat) (h : 2 * a + 1 = 2 * b) : False := by
  have e := (dm2_odd a).1
  rw [h, (dm2_even b).1] at e
  exact Nat.noConfusion e

theorem andb_f (a b : Bool) (h : a = true → b = true → False) : (a && b) = false := by
  cases a <;> cases b
  · rfl
  · rfl
  · rfl
  · exact (h rfl rfl).elim

theorem and4 (a b c d bu : Bool) (h1 : (a && c) = false) (h2 : (a && d) = false) (h3 : (b && c) = false)
    (h4 : (b && d) = false) : (((a && bu) || b || false) && ((c && bu) || false || d)) = false := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases bu <;> first | rfl | exact Bool.noConfusion h1 | exact Bool.noConfusion h2 | exact Bool.noConfusion h3 | exact Bool.noConfusion h4

def xF (u : Nat) (bu : Bool) (i j : Nat) (v : Nat) : Bool :=
  (Nat.beq v u && bu) || Nat.beq v (2 * i) || Nat.beq v (2 * j + 1)

theorem allR_ex : ∀ (n : Nat) (p : Nat → Bool), allR n p = false → ∃ i, i < n ∧ p i = false
  | 0, _, h => Bool.noConfusion h
  | n + 1, p, h => by
    cases hp : p n
    · exact ⟨n, Nat.lt_succ_self n, hp⟩
    · have h2 : allR n p = false := by
        have e : allR (n + 1) p = (p n && allR n p) := rfl
        rw [e, hp] at h
        exact h
      match allR_ex n p h2 with
      | ⟨i, hi, he⟩ => exact ⟨i, Nat.lt_succ_of_lt hi, he⟩

theorem or_t1 (a b : Bool) : (a || true || b) = true := by cases a <;> cases b <;> rfl
theorem or_t2 (a b : Bool) : (a || b || true) = true := by cases a <;> cases b <;> rfl

theorem core (M' k : Nat) (hk : M' + 3 ≤ k) (w : Nat → Nat) (g : Nat → Bool → Bool) (j0 : Nat)
    (hj0 : j0 < 2 * (2 * k)) (hw : Nat.beq (w j0) 0 = false) :
    ∃ x : Nat → Bool, g (md (M' + 1) (S w k x)) (Nat.beq (S w k x) 0) ≠ orK x k := by
  match php_eq (M' + 1) (fun t => md (M' + 1) (tv w (2 * pm (dv 2 (dv 2 j0)) t + 1) true
      + M' * tv w (2 * pm (dv 2 (dv 2 j0)) t + 1) false)) (fun t _ => md_lt (Nat.zero_lt_succ M') _) with
  | ⟨t1, t2, h12, ht2, hc⟩ =>
    have hij : pm (dv 2 (dv 2 j0)) t1 ≠ pm (dv 2 (dv 2 j0)) t2 := Nat.ne_of_lt (pm_lt _ t1 t2 h12)
    have hi : pm (dv 2 (dv 2 j0)) t1 ≠ dv 2 (dv 2 j0) := pm_ne _ t1
    have hj : pm (dv 2 (dv 2 j0)) t2 ≠ dv 2 (dv 2 j0) := pm_ne _ t2
    have hik : pm (dv 2 (dv 2 j0)) t1 < k := Nat.lt_of_le_of_lt (pm_le _ t1)
      (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt (Nat.lt_of_lt_of_le h12 ht2)) (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_trans (Nat.le_succ _) hk)))
    have hjk : pm (dv 2 (dv 2 j0)) t2 < k := Nat.lt_of_le_of_lt (pm_le _ t2)
      (Nat.lt_of_lt_of_le (Nat.succ_lt_succ (Nat.lt_succ_of_le ht2)) hk)
    generalize pm (dv 2 (dv 2 j0)) t1 = i at hij hi hik hc
    generalize pm (dv 2 (dv 2 j0)) t2 = j at hij hj hjk hc
    generalize hu : dv 2 j0 = u at hi hj
    have nu2 : ∀ a, a ≠ dv 2 u → u ≠ 2 * a := fun a ha e => ha (by rw [e, (dm2_even a).2])
    have nu21 : ∀ a, a ≠ dv 2 u → u ≠ 2 * a + 1 := fun a ha e => ha (by rw [e, (dm2_odd a).2])
    have xu : ∀ jj, jj ≠ dv 2 u → xF u (Nat.beq (md 2 j0) 0) i jj u = Nat.beq (md 2 j0) 0 := fun jj hjj => by
      unfold xF
      rw [beq_self, bne u (2 * i) (nu2 i hi), bne u (2 * jj + 1) (nu21 jj hjj)]
      cases Nat.beq (md 2 j0) 0 <;> rfl
    have hd : ∀ jj, jj ≠ dv 2 u → dr (xF u (Nat.beq (md 2 j0) 0) i jj) j0 = true := fun jj hjj => by
      unfold dr
      rw [hu, xu jj hjj]
      cases Nat.beq (md 2 j0) 0 <;> rfl
    have hw0 : w j0 ≠ 0 := fun e => by rw [e] at hw; exact Bool.noConfusion hw
    have hS : ∀ jj, jj ≠ dv 2 u → Nat.beq (S w k (xF u (Nat.beq (md 2 j0) 0) i jj)) 0 = false := fun jj hjj => by
      have le := le_gsum (fun j => w j * bI (dr (xF u (Nat.beq (md 2 j0) 0) i jj) j)) (2 * (2 * k)) j0 hj0
      apply LibAccSubXor.bne
      intro e
      have le2 : w j0 * bI (dr (xF u (Nat.beq (md 2 j0) 0) i jj) j0) ≤ 0 := by
        have e2 : S w k (xF u (Nat.beq (md 2 j0) 0) i jj) = gsum (fun j => w j * bI (dr (xF u (Nat.beq (md 2 j0) 0) i jj) j)) (2 * (2 * k)) := rfl
        rw [← e2, e] at le
        exact le
      rw [hd jj hjj] at le2
      exact hw0 (Nat.eq_zero_of_le_zero (by rw [← Nat.mul_one (w j0)]; exact le2))
    generalize Nat.beq (md 2 j0) 0 = bu at hS
    have hpq : 2 * i + 1 ≠ 2 * j + 1 := fun e => hij (twice_inj i j (Nat.succ.inj e))
    have hFG : ∀ v, v ≠ 2 * i + 1 → v ≠ 2 * j + 1 → tv w v (xF u bu i i v) = tv w v (xF u bu i j v) :=
      fun v h1 h2 => by
        unfold xF
        rw [LibAccSubXor.bne v (2 * i + 1) h1, LibAccSubXor.bne v (2 * j + 1) h2]
    have hpA : xF u bu i i (2 * i + 1) = true := by unfold xF; rw [beq_self]; exact or_t2 _ _
    have hpB : xF u bu i j (2 * i + 1) = false := by
      unfold xF
      rw [LibAccSubXor.bne (2 * i + 1) u (fun e => nu21 i hi e.symm),
        LibAccSubXor.bne (2 * i + 1) (2 * i) (fun e => odd_ne_even i i e), LibAccSubXor.bne (2 * i + 1) (2 * j + 1) hpq]
      rfl
    have hqA : xF u bu i i (2 * j + 1) = false := by
      unfold xF
      rw [LibAccSubXor.bne (2 * j + 1) u (fun e => nu21 j hj e.symm),
        LibAccSubXor.bne (2 * j + 1) (2 * i) (fun e => odd_ne_even j i e),
        LibAccSubXor.bne (2 * j + 1) (2 * i + 1) (fun e => hpq e.symm)]
      rfl
    have hqB : xF u bu i j (2 * j + 1) = true := by unfold xF; rw [beq_self]; exact or_t2 _ _
    have eq := gsum_two (fun v => tv w v (xF u bu i i v)) (fun v => tv w v (xF u bu i j v)) (2 * i + 1) (2 * j + 1)
      hpq hFG (2 * k) (two_lt i k hik) (two_lt j k hjk)
    rw [hpA, hpB, hqA, hqB] at eq
    have hmd := modcanc M' (S w k (xF u bu i i)) (S w k (xF u bu i j)) (tv w (2 * i + 1) true) (tv w (2 * i + 1) false)
      (tv w (2 * j + 1) true) (tv w (2 * j + 1) false) (by rw [S_vars, S_vars]; exact eq) hc
    have oA : orK (xF u bu i i) k = true := orK_true _ i (by
      unfold xF
      rw [beq_self (2 * i), beq_self (2 * i + 1), or_t1, or_t2]
      rfl) k hik
    have oB : orK (xF u bu i j) k = false := orK_false _ k (fun m _ => by
      unfold xF
      rw [LibAccSubXor.bne (2 * m) (2 * j + 1) (fun e => odd_ne_even j m e.symm),
        LibAccSubXor.bne (2 * m + 1) (2 * i) (fun e => odd_ne_even m i e)]
      exact and4 _ _ _ _ _ (andb_f _ _ (fun e1 e2 => Nat.succ_ne_self (2 * m) ((beq_true e2).trans (beq_true e1).symm)))
        (andb_f _ _ (fun e1 e2 => nu2 j hj (by rw [← beq_true e1, twice_inj m j (Nat.succ.inj (beq_true e2))])))
        (andb_f _ _ (fun e1 e2 => nu21 i hi (by rw [← beq_true e2, twice_inj m i (beq_true e1)])))
        (andb_f _ _ (fun e1 e2 => hij ((twice_inj m i (beq_true e1)).symm.trans (twice_inj m j (Nat.succ.inj (beq_true e2)))))))
    have sA := hS i hi
    have sB := hS j hj
    cases hg : g (md (M' + 1) (S w k (xF u bu i i))) false
    · exact ⟨xF u bu i i, by rw [sA, hg, oA]; exact Bool.noConfusion⟩
    · exact ⟨xF u bu i j, by rw [sB, ← hmd, hg, oB]; exact Bool.noConfusion⟩


/-- **dep1_fail**: one AccG gate over the literals cannot compute the OR of k >= M + 2 pairwise ANDs. -/
theorem dep1_fail (M' k : Nat) (hk : M' + 3 ≤ k) (w : Nat → Nat) (g : Nat → Bool → Bool) :
    ∃ x : Nat → Bool, g (md (M' + 1) (S w k x)) (Nat.beq (S w k x) 0) ≠ orK x k := by
  have hk0 : 0 < k := Nat.lt_of_lt_of_le (Nat.zero_lt_succ _) hk
  cases hz : allR (2 * (2 * k)) (fun j => Nat.beq (w j) 0) with
  | true =>
    have hS : ∀ x, S w k x = 0 := fun x => by
      unfold S
      rw [gsum_congr _ (fun _ => 0) _ (fun j hj => by
        rw [beq_true (allR_spec _ _ hz j hj)]
        exact Nat.zero_mul _), LibAccHashAvg.gsum_zero]
    have o0 : orK (fun _ => false) k = false := orK_false _ k (fun _ _ => rfl)
    have o1 : orK (fun _ => true) k = true := orK_true _ 0 rfl k hk0
    cases hg : g (md (M' + 1) 0) (Nat.beq 0 0)
    · exact ⟨fun _ => true, by rw [hS, hg, o1]; exact Bool.noConfusion⟩
    · exact ⟨fun _ => false, by rw [hS, hg, o0]; exact Bool.noConfusion⟩
  | false =>
    match allR_ex _ _ hz with
    | ⟨j0, hj0, hw⟩ => exact core M' k hk w g j0 hj0 hw

end LibAccW5Ab

#print axioms LibAccW5Ab.orK_true
#print axioms LibAccW5Ab.orK_false
#print axioms LibAccW5Ab.S_vars
#print axioms LibAccW5Ab.gsum_one
#print axioms LibAccW5Ab.gsum_two
#print axioms LibAccW5Ab.modcanc
#print axioms LibAccW5Ab.pm_ne
#print axioms LibAccW5Ab.pm_le
#print axioms LibAccW5Ab.pm_lt
#print axioms LibAccW5Ab.twice_inj
#print axioms LibAccW5Ab.odd_ne_even
#print axioms LibAccW5Ab.andb_f
#print axioms LibAccW5Ab.and4
#print axioms LibAccW5Ab.allR_ex
#print axioms LibAccW5Ab.or_t1
#print axioms LibAccW5Ab.or_t2
#print axioms LibAccW5Ab.core
#print axioms LibAccW5Ab.dep1_fail
