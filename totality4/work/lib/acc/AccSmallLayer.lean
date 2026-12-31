/-
  lib/acc/AccSmallLayer.lean — T46 shared library (P vs NP cell 5' round 1704, route (y1): LibAccW60Pow.small_layer).
  One layer of gates (Bool predicates on inputs u < n) is flattened by a greedy free set R: two inputs share if some
  gate contains both; nb u counts the inputs sharing with u, Q = Σ_u nb u (at most Σ_g |g|^2). Greedy over u < n picks
  u when nb u ≤ T and u shares with no earlier pick (chosenL). Then every gate contains at most one picked input
  (indep), every low input is picked or shares with a pick (covered), and
      n (T + 1) ≤ |R| (T + 1)^2 + Q            (small_layer)
  so with T + 1 ≈ 2Q/n the free set has |R| ≥ n^2 / (4Q): a layer of fan-in ≤ f and W wires keeps n / (4 f W / n) free
  inputs, each gate seeing at most one of them (a literal or a constant once the rest is fixed).
    share, nb, anyL, pick, chosenL, MemL, MemF, sL, share_comm, chosen_mono, mem_chosen, chosen_pick, indep, covered,
    sL_swap, sL_le, small_layer
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccNorHit

namespace LibAccSmallLayer
open LibAccNorHit (sumN sumN_add sumN_le sumN_congr sumN_mulR add_mul')

def share : List (Nat → Bool) → Nat → Nat → Bool
  | [], _, _ => false
  | g :: Gs, u, v => (g u && g v) || share Gs u v

def nb (Gs : List (Nat → Bool)) (n u : Nat) : Nat := sumN (fun w => cond (share Gs u w) 1 0) n

def anyL (p : Nat → Bool) : List Nat → Bool
  | [] => false
  | v :: L => p v || anyL p L

def pick (Gs : List (Nat → Bool)) (n T u : Nat) (L : List Nat) : Bool :=
  Nat.ble (nb Gs n u) T && !(anyL (share Gs u) L)

def chosenL (Gs : List (Nat → Bool)) (n T : Nat) : Nat → List Nat
  | 0 => []
  | u + 1 => cond (pick Gs n T u (chosenL Gs n T u)) (u :: chosenL Gs n T u) (chosenL Gs n T u)

def MemL (v : Nat) : List Nat → Prop
  | [] => False
  | w :: L => v = w ∨ MemL v L

def MemF (g : Nat → Bool) : List (Nat → Bool) → Prop
  | [] => False
  | h :: Gs => g = h ∨ MemF g Gs

def sL (h : Nat → Nat) : List Nat → Nat
  | [] => 0
  | v :: L => h v + sL h L

theorem and_true' {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by
  cases a <;> cases b
  · exact Bool.noConfusion h
  · exact Bool.noConfusion h
  · exact Bool.noConfusion h
  · exact ⟨rfl, rfl⟩

theorem share_comm (u v : Nat) : ∀ Gs, share Gs u v = share Gs v u
  | [] => rfl
  | g :: Gs => by
    show ((g u && g v) || share Gs u v) = ((g v && g u) || share Gs v u)
    rw [share_comm u v Gs]
    cases g u <;> cases g v <;> rfl

theorem share_of_mem (g : Nat → Bool) (u v : Nat) (gu : g u = true) (gv : g v = true) :
    ∀ Gs, MemF g Gs → share Gs u v = true
  | [], h => h.elim
  | h :: Gs, hm => by
    show ((h u && h v) || share Gs u v) = true
    cases hm with
    | inl e => rw [← e, gu, gv]; rfl
    | inr hm' => rw [share_of_mem g u v gu gv Gs hm']; cases (h u && h v) <;> rfl

theorem anyL_true (p : Nat → Bool) (v : Nat) (hp : p v = true) : ∀ L, MemL v L → anyL p L = true
  | [], h => h.elim
  | w :: L, hm => by
    show (p w || anyL p L) = true
    cases hm with
    | inl e => rw [← e, hp]; rfl
    | inr hm' => rw [anyL_true p v hp L hm']; cases p w <;> rfl

theorem anyL_wit (p : Nat → Bool) : ∀ L, anyL p L = true → ∃ v, MemL v L ∧ p v = true
  | [], h => Bool.noConfusion h
  | w :: L, h => by
    cases e : p w with
    | true => exact ⟨w, Or.inl rfl, e⟩
    | false =>
      have h' : anyL p L = true := by
        have : (p w || anyL p L) = true := h
        rw [e] at this; exact this
      obtain ⟨v, hv, pv⟩ := anyL_wit p L h'
      exact ⟨v, Or.inr hv, pv⟩

variable (Gs : List (Nat → Bool)) (n T : Nat)

theorem chosen_step (v u : Nat) (h : MemL v (chosenL Gs n T u)) : MemL v (chosenL Gs n T (u + 1)) := by
  show MemL v (cond (pick Gs n T u (chosenL Gs n T u)) (u :: chosenL Gs n T u) (chosenL Gs n T u))
  cases pick Gs n T u (chosenL Gs n T u) with
  | true => exact Or.inr h
  | false => exact h

theorem chosen_mono (v u : Nat) (h : MemL v (chosenL Gs n T u)) : ∀ k, MemL v (chosenL Gs n T (u + k))
  | 0 => h
  | k + 1 => chosen_step Gs n T v (u + k) (chosen_mono v u h k)

theorem chosen_le (v u u' : Nat) (hu : u ≤ u') (h : MemL v (chosenL Gs n T u)) : MemL v (chosenL Gs n T u') := by
  obtain ⟨k, hk⟩ := Nat.le.dest hu
  rw [← hk]; exact chosen_mono Gs n T v u h k

theorem mem_chosen (v : Nat) : ∀ u, MemL v (chosenL Gs n T u) → v < u ∧ MemL v (chosenL Gs n T (v + 1))
  | 0, h => h.elim
  | u + 1, h => by
    have h' : MemL v (cond (pick Gs n T u (chosenL Gs n T u)) (u :: chosenL Gs n T u) (chosenL Gs n T u)) := h
    cases e : pick Gs n T u (chosenL Gs n T u) with
    | true =>
      rw [e] at h'
      cases h' with
      | inl ev =>
        refine ⟨by rw [ev]; exact Nat.lt_succ_self u, ?_⟩
        rw [ev]
        show MemL u (cond (pick Gs n T u (chosenL Gs n T u)) (u :: chosenL Gs n T u) (chosenL Gs n T u))
        rw [e]; exact Or.inl rfl
      | inr hm =>
        obtain ⟨h1, h2⟩ := mem_chosen v u hm
        exact ⟨Nat.lt_succ_of_lt h1, h2⟩
    | false =>
      rw [e] at h'
      obtain ⟨h1, h2⟩ := mem_chosen v u h'
      exact ⟨Nat.lt_succ_of_lt h1, h2⟩

theorem chosen_pick (u : Nat) (h : MemL u (chosenL Gs n T (u + 1))) : pick Gs n T u (chosenL Gs n T u) = true := by
  cases e : pick Gs n T u (chosenL Gs n T u) with
  | true => rfl
  | false =>
    have h' : MemL u (cond (pick Gs n T u (chosenL Gs n T u)) (u :: chosenL Gs n T u) (chosenL Gs n T u)) := h
    rw [e] at h'
    exact absurd (mem_chosen Gs n T u u h').1 (Nat.lt_irrefl u)

theorem not_any {L : List Nat} {u : Nat} (h : pick Gs n T u L = true) : anyL (share Gs u) L = false := by
  have := (and_true' h).2
  cases e : anyL (share Gs u) L with
  | false => rfl
  | true => rw [e] at this; exact Bool.noConfusion this

theorem indep_lt (g : Nat → Bool) (hg : MemF g Gs) (v w : Nat) (hvw : v < w)
    (hv : MemL v (chosenL Gs n T n)) (hw : MemL w (chosenL Gs n T n)) (gv : g v = true) (gw : g w = true) : False := by
  have pw := chosen_pick Gs n T w (mem_chosen Gs n T w n hw).2
  have hv' : MemL v (chosenL Gs n T w) := chosen_le Gs n T v (v + 1) w hvw (mem_chosen Gs n T v n hv).2
  have := anyL_true (share Gs w) v (share_of_mem g w v gw gv Gs hg) _ hv'
  rw [not_any Gs n T pw] at this
  exact Bool.noConfusion this

/-- **each gate contains at most one picked input.** -/
theorem indep (g : Nat → Bool) (hg : MemF g Gs) (v w : Nat)
    (hv : MemL v (chosenL Gs n T n)) (hw : MemL w (chosenL Gs n T n)) (gv : g v = true) (gw : g w = true) : v = w := by
  cases Nat.lt_or_ge v w with
  | inl h => exact (indep_lt Gs n T g hg v w h hv hw gv gw).elim
  | inr h =>
    cases Nat.lt_or_ge w v with
    | inl h2 => exact (indep_lt Gs n T g hg w v h2 hw hv gw gv).elim
    | inr h2 => exact Nat.le_antisymm h2 h

/-- **every low input is picked or shares with a pick.** -/
theorem covered (w : Nat) (hw : w < n) (hl : nb Gs n w ≤ T) :
    MemL w (chosenL Gs n T n) ∨ ∃ v, MemL v (chosenL Gs n T n) ∧ share Gs w v = true := by
  cases e : pick Gs n T w (chosenL Gs n T w) with
  | true =>
    left
    have : MemL w (chosenL Gs n T (w + 1)) := by
      show MemL w (cond (pick Gs n T w (chosenL Gs n T w)) (w :: chosenL Gs n T w) (chosenL Gs n T w))
      rw [e]; exact Or.inl rfl
    exact chosen_le Gs n T w (w + 1) n hw this
  | false =>
    right
    have hb : Nat.ble (nb Gs n w) T = true := Nat.ble_eq_true_of_le hl
    have ha : anyL (share Gs w) (chosenL Gs n T w) = true := by
      cases e2 : anyL (share Gs w) (chosenL Gs n T w) with
      | true => rfl
      | false =>
        have : pick Gs n T w (chosenL Gs n T w) = true := by
          show (Nat.ble (nb Gs n w) T && !(anyL (share Gs w) (chosenL Gs n T w))) = true
          rw [hb, e2]; rfl
        rw [e] at this; exact Bool.noConfusion this
    obtain ⟨v, hv, sv⟩ := anyL_wit _ _ ha
    exact ⟨v, chosen_le Gs n T v w n (Nat.le_of_lt hw) hv, sv⟩

theorem beq_self : ∀ w, Nat.beq w w = true
  | 0 => rfl
  | w + 1 => beq_self w

theorem sL_ge (h : Nat → Nat) (v : Nat) : ∀ L, MemL v L → h v ≤ sL h L
  | [], hm => hm.elim
  | w :: L, hm => by
    show h v ≤ h w + sL h L
    cases hm with
    | inl e => rw [e]; exact Nat.le_add_right _ _
    | inr hm' => exact Nat.le_trans (sL_ge h v L hm') (Nat.le_add_left _ _)

theorem sL_le (h : Nat → Nat) (B : Nat) : ∀ L, (∀ v, MemL v L → h v ≤ B) → sL h L ≤ L.length * B
  | [], _ => Nat.zero_le _
  | w :: L, hb => by
    show h w + sL h L ≤ (L.length + 1) * B
    rw [add_mul', Nat.one_mul]
    exact Nat.le_trans (Nat.add_le_add (hb w (Or.inl rfl)) (sL_le h B L (fun v hv => hb v (Or.inr hv))))
      (Nat.le_of_eq (Nat.add_comm _ _))

theorem sL_swap (k : Nat → Nat → Nat) : ∀ L, sumN (fun w => sL (fun v => k v w) L) n = sL (fun v => sumN (k v) n) L
  | [] => by
    show sumN (fun _ => 0) n = 0
    induction n with
    | zero => rfl
    | succ n ih => show sumN (fun _ => 0) n + 0 = 0; rw [ih]
  | v :: L => by
    show sumN (fun w => k v w + sL (fun v => k v w) L) n = sumN (k v) n + sL (fun v => sumN (k v) n) L
    rw [sumN_add, sL_swap k L]

theorem beq_sum (v : Nat) : ∀ m, sumN (fun w => cond (Nat.beq v w) 1 0) m ≤ 1
  | 0 => Nat.zero_le 1
  | m + 1 => by
    show sumN (fun w => cond (Nat.beq v w) 1 0) m + cond (Nat.beq v m) 1 0 ≤ 1
    cases e : Nat.beq v m with
    | false => exact beq_sum v m
    | true =>
      have hv : v = m := Nat.eq_of_beq_eq_true e
      have z : sumN (fun w => cond (Nat.beq v w) 1 0) m = 0 := by
        have : ∀ j, j ≤ m → sumN (fun w => cond (Nat.beq v w) 1 0) j = 0 := by
          intro j
          induction j with
          | zero => intro _; rfl
          | succ j ih =>
            intro hj
            show sumN (fun w => cond (Nat.beq v w) 1 0) j + cond (Nat.beq v j) 1 0 = 0
            rw [ih (Nat.le_of_succ_le hj)]
            cases e2 : Nat.beq v j with
            | false => rfl
            | true =>
              have := Nat.eq_of_beq_eq_true e2
              rw [hv] at this
              rw [this] at hj
              exact absurd hj (Nat.lt_irrefl j)
        exact this m (Nat.le_refl m)
      rw [z]; exact Nat.le_refl 1

/-- **greedy free set**: n (T + 1) ≤ |R| (T + 1)^2 + Σ_u nb u. -/
theorem small_layer :
    n * (T + 1) ≤ (chosenL Gs n T n).length * (T + 1) * (T + 1) + sumN (nb Gs n) n := by
  let R := chosenL Gs n T n
  let lo : Nat → Nat := fun w => cond (Nat.ble (nb Gs n w) T) 1 0
  let hi : Nat → Nat := fun w => cond (Nat.ble (nb Gs n w) T) 0 1
  -- n = Σ lo + Σ hi
  have hsplit : sumN (fun w => lo w + hi w) n = n := by
    have : ∀ j, sumN (fun w => lo w + hi w) j = j := by
      intro j
      induction j with
      | zero => rfl
      | succ j ih =>
        show sumN (fun w => lo w + hi w) j + (lo j + hi j) = j + 1
        rw [ih]
        show j + (cond (Nat.ble (nb Gs n j) T) 1 0 + cond (Nat.ble (nb Gs n j) T) 0 1) = j + 1
        cases Nat.ble (nb Gs n j) T <;> rfl
    exact this n
  rw [sumN_add] at hsplit
  -- low part
  have hlo : sumN lo n ≤ R.length * (T + 1) := by
    have p1 : ∀ w, w < n → lo w ≤ sL (fun v => cond (Nat.beq v w) 1 0 + cond (share Gs w v) 1 0) R := by
      intro w hw
      show cond (Nat.ble (nb Gs n w) T) 1 0 ≤ _
      cases e : Nat.ble (nb Gs n w) T with
      | false => exact Nat.zero_le _
      | true =>
        cases covered Gs n T w hw (Nat.le_of_ble_eq_true e) with
        | inl hm =>
          refine Nat.le_trans ?_ (sL_ge _ w R hm)
          show 1 ≤ cond (Nat.beq w w) 1 0 + _
          rw [beq_self w]; exact Nat.le_add_right 1 _
        | inr hx =>
          obtain ⟨v, hv, sv⟩ := hx
          refine Nat.le_trans ?_ (sL_ge _ v R hv)
          show 1 ≤ _ + cond (share Gs w v) 1 0
          rw [sv]; exact Nat.le_add_left 1 _
    have p2 := sumN_le lo _ n p1
    rw [sL_swap n (fun v w => cond (Nat.beq v w) 1 0 + cond (share Gs w v) 1 0) R] at p2
    refine Nat.le_trans p2 (sL_le _ (T + 1) R ?_)
    intro v hv
    show sumN (fun w => cond (Nat.beq v w) 1 0 + cond (share Gs w v) 1 0) n ≤ T + 1
    rw [sumN_add, Nat.add_comm]
    have c1 : sumN (fun w => cond (share Gs w v) 1 0) n = nb Gs n v :=
      sumN_congr _ _ n (fun w _ => by rw [share_comm])
    rw [c1]
    have pv := chosen_pick Gs n T v (mem_chosen Gs n T v n hv).2
    have lv : nb Gs n v ≤ T := Nat.le_of_ble_eq_true (and_true' pv).1
    exact Nat.add_le_add lv (beq_sum v n)
  -- high part
  have hhi : sumN hi n * (T + 1) ≤ sumN (nb Gs n) n := by
    rw [← sumN_mulR]
    apply sumN_le
    intro w _
    show cond (Nat.ble (nb Gs n w) T) 0 1 * (T + 1) ≤ nb Gs n w
    cases e : Nat.ble (nb Gs n w) T with
    | true => show 0 * (T + 1) ≤ _; rw [Nat.zero_mul]; exact Nat.zero_le _
    | false =>
      show 1 * (T + 1) ≤ _
      rw [Nat.one_mul]
      cases Nat.lt_or_ge T (nb Gs n w) with
      | inl h => exact h
      | inr h => rw [Nat.ble_eq_true_of_le h] at e; exact Bool.noConfusion e
  have hn : n * (T + 1) = (sumN lo n + sumN hi n) * (T + 1) := by rw [hsplit]
  rw [hn, add_mul']
  exact Nat.add_le_add (Nat.mul_le_mul_right (T + 1) hlo) hhi

end LibAccSmallLayer

#print axioms LibAccSmallLayer.and_true'
#print axioms LibAccSmallLayer.share_comm
#print axioms LibAccSmallLayer.share_of_mem
#print axioms LibAccSmallLayer.anyL_true
#print axioms LibAccSmallLayer.anyL_wit
#print axioms LibAccSmallLayer.chosen_step
#print axioms LibAccSmallLayer.chosen_mono
#print axioms LibAccSmallLayer.chosen_le
#print axioms LibAccSmallLayer.mem_chosen
#print axioms LibAccSmallLayer.chosen_pick
#print axioms LibAccSmallLayer.not_any
#print axioms LibAccSmallLayer.indep_lt
#print axioms LibAccSmallLayer.indep
#print axioms LibAccSmallLayer.covered
#print axioms LibAccSmallLayer.beq_self
#print axioms LibAccSmallLayer.sL_ge
#print axioms LibAccSmallLayer.sL_le
#print axioms LibAccSmallLayer.sL_swap
#print axioms LibAccSmallLayer.beq_sum
#print axioms LibAccSmallLayer.small_layer
