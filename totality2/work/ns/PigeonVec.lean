/-
  ns/PigeonVec.lean — T37 cycle 1738 (goal G852b): pigeonhole for vectors of k quantised coordinates.
  If F 0, …, F N are lists of length k with entries < n and N = n^k, two of them are equal: base-n code
  (code (a :: as) = a + n · code as) is < n^k and injective, then Pigeon.pigeon. For finitely many (mode, time)
  coordinates of bounded scheme values on a δ-grid: among more than n^k truncations two are δ-close everywhere.
  Lean 4 core, hand proofs, no axioms.
-/
import ns.Pigeon

namespace PigeonVec

def code (n : Nat) : List Nat → Nat
  | [] => 0
  | a :: as => a + n * code n as

/-- All entries < n. -/
def small (n : Nat) : List Nat → Prop
  | [] => True
  | a :: as => a < n ∧ small n as

theorem cancel_left : ∀ T a b : Nat, T + a = T + b → a = b
  | 0, a, b, h => by rw [Nat.zero_add, Nat.zero_add] at h; exact h
  | T + 1, a, b, h => by
    rw [Nat.succ_add, Nat.succ_add] at h
    exact cancel_left T a b (Nat.succ.inj h)

theorem code_lt (n : Nat) : ∀ (k : Nat) (v : List Nat), v.length = k → small n v → code n v < n ^ k
  | 0, [], _, _ => Nat.lt_succ_self 0
  | 0, _ :: _, h, _ => Nat.noConfusion h
  | _ + 1, [], h, _ => Nat.noConfusion h
  | k + 1, a :: as, h, hs => by
    have ih := code_lt n k as (Nat.succ.inj h) hs.2
    show a + n * code n as < n ^ k * n
    have h1 : a + n * code n as < n + n * code n as := Nat.add_lt_add_right hs.1 _
    have h2 : n + n * code n as = n * (code n as + 1) := by rw [Nat.mul_succ, Nat.add_comm]
    have h3 : n * (code n as + 1) ≤ n * n ^ k := Nat.mul_le_mul_left n ih
    rw [h2] at h1
    rw [Nat.mul_comm (n ^ k) n]
    exact Nat.lt_of_lt_of_le h1 h3

/-- a, b < n and x < y: a + n x < b + n y. -/
theorem lt_mix (n a b x y : Nat) (ha : a < n) (hxy : x < y) : a + n * x < b + n * y := by
  have h1 : a + n * x < n + n * x := Nat.add_lt_add_right ha _
  have h2 : n + n * x = n * (x + 1) := by rw [Nat.mul_succ, Nat.add_comm]
  have h3 : n * (x + 1) ≤ n * y := Nat.mul_le_mul_left n hxy
  have h4 : n * y ≤ b + n * y := Nat.le_add_left _ _
  rw [h2] at h1
  exact Nat.lt_of_lt_of_le h1 (Nat.le_trans h3 h4)

theorem lt_irr : ∀ m : Nat, ¬ m < m
  | 0, h => Nat.not_lt_zero 0 h
  | m + 1, h => lt_irr m (Nat.lt_of_succ_lt_succ h)

theorem code_inj (n : Nat) : ∀ u v : List Nat, u.length = v.length → small n u → small n v →
    code n u = code n v → u = v
  | [], [], _, _, _, _ => rfl
  | [], _ :: _, h, _, _, _ => Nat.noConfusion h
  | _ :: _, [], h, _, _, _ => Nat.noConfusion h
  | a :: as, b :: bs, hl, hu, hv, hc => by
    have hc' : a + n * code n as = b + n * code n bs := hc
    have ex : code n as = code n bs := by
      cases Nat.lt_or_ge (code n as) (code n bs) with
      | inl hlt => exact absurd hc' (fun e => lt_irr _ (by
          have := lt_mix n a b _ _ hu.1 hlt; rw [e] at this; exact this))
      | inr hge =>
        cases Nat.lt_or_ge (code n bs) (code n as) with
        | inl hlt => exact absurd hc' (fun e => lt_irr _ (by
            have := lt_mix n b a _ _ hv.1 hlt; rw [← e] at this; exact this))
        | inr hge' => exact Nat.le_antisymm hge' hge
    rw [ex, Nat.add_comm a, Nat.add_comm b] at hc'
    have ea : a = b := cancel_left _ _ _ hc'
    rw [ea, code_inj n as bs (Nat.succ.inj hl) hu.2 hv.2 ex]

/-- **Vector pigeonhole.** -/
theorem pigeon_vec (n k : Nat) (F : Nat → List Nat)
    (hF : ∀ i, i ≤ n ^ k → (F i).length = k ∧ small n (F i)) :
    ∃ i j, i < j ∧ j ≤ n ^ k ∧ F i = F j := by
  cases Pigeon.pigeon (n ^ k) (fun i => code n (F i))
      (fun i hi => code_lt n k (F i) (hF i hi).1 (hF i hi).2) with
  | intro i hij =>
    cases hij with
    | intro j hj =>
      refine ⟨i, j, hj.1, hj.2.1, ?_⟩
      have hi := hF i (Nat.le_of_lt (Nat.lt_of_lt_of_le hj.1 hj.2.1))
      have hj' := hF j hj.2.1
      exact code_inj n (F i) (F j) (by rw [hi.1, hj'.1]) hi.2 hj'.2 hj.2.2

end PigeonVec

#print axioms PigeonVec.code_lt
#print axioms PigeonVec.lt_mix
#print axioms PigeonVec.code_inj
#print axioms PigeonVec.pigeon_vec
