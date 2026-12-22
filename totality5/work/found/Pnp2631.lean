/-
  T330 piece 2631. found/Pnp2631 -- W53s attack (a), step a3: iterating the greedy step.
  Start from a set of free variables with m' + k' + t of them and potential Phi = sum_g C(s_g, k'+1) over the gate
  supports G. Repeating best_v (Pnp2628) t times fixes t variables and ends with m' + k' free variables, a subset of the
  start, whose potential Phi' satisfies Phi' (a)_t <= Phi (m')_t, with (a)_t = a (a+1) ... (a+t-1) and a = m'+k'+1
  (greedy). When Phi (m')_t < (m'+k'+1)_t, every gate keeps at most k' free variables (greedy_small), because
  C(s, k'+1) >= 1 once s >= k'+1 (cN_pos).
    * fc_upd, upd_sub, cancel_add, prodA, greedy, cN_pos, phi_mem, greedy_small.
  CIC dependence: none.
-/
import found.Pnp2628
namespace Found.Pnp2631
set_option autoImplicit false
open Found.Pnp2619 (upd)
open Found.Pnp2625 (cN cN_zero cntF sc fc sc_upd cnt_congr)
open Found.Pnp2628 (PhiL best_v)

theorem fc_sc (fr : Nat -> Bool) (N : Nat) : fc fr N = sc fr (fun _ => true) N :=
  cnt_congr _ _ N (fun u _ => by cases fr u <;> rfl)

/-- Fixing a free variable lowers the free count by one. -/
theorem fc_upd (fr : Nat -> Bool) (N v : Nat) (hv : v < N) (hf : fr v = true) : fc (upd fr v false) N + 1 = fc fr N := by
  rw [fc_sc, fc_sc]; exact sc_upd fr (fun _ => true) v N hv hf

theorem upd_sub (fr : Nat -> Bool) (v u : Nat) (h : upd fr v false u = true) : fr u = true := by
  revert h
  show cond (Nat.beq u v) false (fr u) = true -> fr u = true
  cases Nat.beq u v
  · exact id
  · intro h; cases h

theorem cancel_add : forall (a b c : Nat), a + c ≤ b + c -> a ≤ b
  | _, _, 0, h => h
  | a, b, c + 1, h => cancel_add a b c (Nat.le_of_succ_le_succ h)

/-- a (a+1) ... (a+t-1). -/
def prodA (a : Nat) : Nat -> Nat
  | 0 => 1
  | t + 1 => prodA a t * (a + t)

/-- **Greedy iteration: Phi' (m'+k'+1)_t <= Phi (m')_t.** -/
theorem greedy (N k m : Nat) (G : List (Nat -> Bool)) : forall (t : Nat) (fr : Nat -> Bool), fc fr N = m + k + t ->
    Exists fun fr' : Nat -> Bool => (forall u, fr' u = true -> fr u = true) /\ fc fr' N = m + k /\
      PhiL fr' N (k + 1) G * prodA (m + k + 1) t ≤ PhiL fr N (k + 1) G * prodA m t
  | 0, fr, h => ⟨fr, fun _ hu => hu, h, Nat.le_refl _⟩
  | t + 1, fr, h => by
    have hf1 : 1 ≤ fc fr N := by rw [h]; exact Nat.succ_pos _
    obtain ⟨v, hv, hfv, hb⟩ := best_v fr N (k + 1) G hf1
    have hc : fc (upd fr v false) N = m + k + t := Nat.succ.inj ((fc_upd fr N v hv hfv).trans h)
    obtain ⟨fr', hs, hc', hp⟩ := greedy N k m G t (upd fr v false) hc
    refine ⟨fr', fun u hu => upd_sub fr v u (hs u hu), hc', ?_⟩
    let P := PhiL fr N (k + 1) G
    let P1 := PhiL (upd fr v false) N (k + 1) G
    let P' := PhiL fr' N (k + 1) G
    have hb' : (m + k + 1 + t) * P1 ≤ (m + t) * P := by
      rw [h] at hb
      have e1 : (m + k + (t + 1)) * P1 + (k + 1) * P = (m + k + 1 + t) * P1 + (k + 1) * P := by lib_nat
      have e2 : (m + k + (t + 1)) * P = (m + t) * P + (k + 1) * P := by lib_nat
      rw [e1, e2] at hb
      exact cancel_add _ _ _ hb
    show P' * (prodA (m + k + 1) t * (m + k + 1 + t)) ≤ P * (prodA m t * (m + t))
    have e3 : P' * (prodA (m + k + 1) t * (m + k + 1 + t)) = (P' * prodA (m + k + 1) t) * (m + k + 1 + t) := by lib_nat
    have e4 : (P1 * prodA m t) * (m + k + 1 + t) = prodA m t * ((m + k + 1 + t) * P1) := by lib_nat
    have e5 : P * (prodA m t * (m + t)) = prodA m t * ((m + t) * P) := by lib_nat
    rw [e3, e5]
    refine Nat.le_trans (Nat.mul_le_mul_right _ hp) ?_
    rw [e4]
    exact Nat.mul_le_mul_left _ hb'

theorem cN_pos : forall s k : Nat, k ≤ s -> 1 ≤ cN s k
  | s, 0, _ => by rw [cN_zero]; exact Nat.le_refl 1
  | 0, _ + 1, h => absurd h (Nat.not_succ_le_zero _)
  | s + 1, k + 1, h => Nat.le_trans (cN_pos s k (Nat.le_of_succ_le_succ h)) (Nat.le_add_right _ _)

theorem phi_mem (fr : Nat -> Bool) (N k : Nat) : forall (G : List (Nat -> Bool)) (g : Nat -> Bool), List.Mem g G ->
    cN (sc fr g N) k ≤ PhiL fr N k G
  | _ :: _, _, .head _ => Nat.le_add_right _ _
  | _ :: G, g, .tail _ h => Nat.le_trans (phi_mem fr N k G g h) (Nat.le_add_left _ _)

/-- **If Phi (m')_t < (m'+k'+1)_t, the greedy restriction leaves every gate at most k' free variables.** -/
theorem greedy_small (N k m t : Nat) (G : List (Nat -> Bool)) (fr : Nat -> Bool) (hc : fc fr N = m + k + t)
    (hs : PhiL fr N (k + 1) G * prodA m t < prodA (m + k + 1) t) :
    Exists fun fr' : Nat -> Bool => (forall u, fr' u = true -> fr u = true) /\ fc fr' N = m + k /\
      forall g, List.Mem g G -> sc fr' g N ≤ k := by
  obtain ⟨fr', hsub, hc', hp⟩ := greedy N k m G t fr hc
  refine ⟨fr', hsub, hc', fun g hg => Nat.le_of_lt_succ (Nat.gt_of_not_le (fun hk => ?_))⟩
  have h1 : 1 ≤ PhiL fr' N (k + 1) G := Nat.le_trans (cN_pos _ _ hk) (phi_mem fr' N (k + 1) G g hg)
  have h2 : prodA (m + k + 1) t ≤ PhiL fr' N (k + 1) G * prodA (m + k + 1) t := by
    have := Nat.mul_le_mul_right (prodA (m + k + 1) t) h1
    rw [Nat.one_mul] at this; exact this
  exact Nat.lt_irrefl _ (Nat.lt_of_le_of_lt (Nat.le_trans h2 hp) hs)

end Found.Pnp2631

#print axioms Found.Pnp2631.fc_sc
#print axioms Found.Pnp2631.fc_upd
#print axioms Found.Pnp2631.upd_sub
#print axioms Found.Pnp2631.cancel_add
#print axioms Found.Pnp2631.greedy
#print axioms Found.Pnp2631.cN_pos
#print axioms Found.Pnp2631.phi_mem
#print axioms Found.Pnp2631.greedy_small
