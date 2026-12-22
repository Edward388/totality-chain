/-
  ym/UVRec — T45 / T45C, steps CL1 and CL2: errors of block steps add up to a bound that does not depend on the starting coupling.
  t k is the inverse-coupling parameter after k block steps (small t = weak coupling).  A step that gains κ t², as the
  one-loop term does, pays for every error of order t²: the sum telescopes.
    tele          κ Σ_{k<n} t_k² + t_0 ≤ t_n
    err_sum       if e_k ≤ C t_k² then κ Σ_{k<n} e_k + C t_0 ≤ C t_n   (no dependence on t_0 or on the number of steps
                  beyond the value t_n that is reached)
    steps         n steps from t_0 >= 0 give t_0 + n·κ t_0² ≤ t_n   (so the number of steps below a level T is finite)
    step_of_model **bridge from a model map**: if the model step gains 2κ t², the true step differs from the model step by
                  at most e, e ≤ C t³ and C t ≤ κ, then the true step gains κ t²
    uv_bridge     the same along a whole trajectory: the true sequence gains at every step, and the errors of all steps
                  together are at most t_n − t_0
  The hypothesis e ≤ C t³ for the true 4D block map is the open part of CL1 / CL2; nothing here proves it.
  Lean 4 core only, no axioms.
-/
import ym.QBinom

namespace UVRec

open YMChain QBinom

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem of_sub (a b : R) (h : O.le K.zero (K.add b (K.neg a))) : O.le a b := by
  have t := O.add_le_add _ _ _ _ h (O.le_refl a)
  have e1 : K.add K.zero a = a := by lib_ring
  have e2 : K.add (K.add b (K.neg a)) a = b := by lib_ring
  rw [e1, e2] at t
  exact t

theorem to_sub (a b : R) (h : O.le a b) : O.le K.zero (K.add b (K.neg a)) := by
  have t := O.add_le_add _ _ _ _ h (O.le_refl (K.neg a))
  have e1 : K.add a (K.neg a) = K.zero := by lib_ring
  rw [e1] at t
  exact t

theorem nn_add (a b : R) (ha : O.le K.zero a) (hb : O.le K.zero b) : O.le K.zero (K.add a b) := by
  have t := O.add_le_add _ _ _ _ ha hb
  have e : K.add K.zero K.zero = K.zero := by lib_ring
  rw [e] at t
  exact t

/-- a ≤ b from a certificate b − a = c ≥ 0 -/
theorem of_cert (a b c : R) (hc : O.le K.zero c) (e : K.add b (K.neg a) = c) : O.le a b :=
  of_sub K O a b (by rw [e]; exact hc)

/-- **telescoping** -/
theorem tele (κ : R) (t : Nat → R) : ∀ n, (∀ k, k < n → O.le (K.add (t k) (K.mul κ (K.mul (t k) (t k)))) (t (k + 1))) →
    O.le (K.add (K.mul κ (sumN K (fun k => K.mul (t k) (t k)) n)) (t 0)) (t n)
  | 0, _ => by
    show O.le (K.add (K.mul κ K.zero) (t 0)) (t 0)
    have e : K.add (K.mul κ K.zero) (t 0) = t 0 := by lib_ring
    rw [e]
    exact O.le_refl _
  | n + 1, h => by
    have ih := tele κ t n (fun k hk => h k (Nat.lt_succ_of_lt hk))
    have s := h n (Nat.lt_succ_self n)
    show O.le (K.add (K.mul κ (K.add (sumN K (fun k => K.mul (t k) (t k)) n) (K.mul (t n) (t n)))) (t 0)) (t (n + 1))
    exact of_cert K O _ _ _ (nn_add K O _ _ (to_sub K O _ _ ih) (to_sub K O _ _ s)) (by lib_ring)

theorem sum_mono (f g : Nat → R) : ∀ n, (∀ k, k < n → O.le (f k) (g k)) → O.le (sumN K f n) (sumN K g n)
  | 0, _ => O.le_refl _
  | n + 1, h => O.add_le_add _ _ _ _ (sum_mono f g n (fun k hk => h k (Nat.lt_succ_of_lt hk))) (h n (Nat.lt_succ_self n))

/-- **errors of order t² have a total bounded by the distance travelled**, whatever the start -/
theorem err_sum (κ C : R) (hκ : O.le K.zero κ) (hC : O.le K.zero C) (t e : Nat → R) (n : Nat)
    (h : ∀ k, k < n → O.le (K.add (t k) (K.mul κ (K.mul (t k) (t k)))) (t (k + 1)))
    (he : ∀ k, k < n → O.le (e k) (K.mul C (K.mul (t k) (t k)))) :
    O.le (K.add (K.mul κ (sumN K e n)) (K.mul C (t 0))) (K.mul C (t n)) := by
  have a := sum_mono K O e (fun k => K.mul C (K.mul (t k) (t k))) n he
  rw [sumN_mul K C (fun k => K.mul (t k) (t k)) n] at a
  have b := tele K O κ t n h
  exact of_cert K O _ _ _ (nn_add K O _ _ (O.mul_nonneg _ _ hκ (to_sub K O _ _ a)) (O.mul_nonneg _ _ hC (to_sub K O _ _ b)))
    (by lib_ring)

theorem mono (κ : R) (hκ : O.le K.zero κ) (t : Nat → R) (ht0 : O.le K.zero (t 0)) : ∀ n,
    (∀ k, k < n → O.le (K.add (t k) (K.mul κ (K.mul (t k) (t k)))) (t (k + 1))) → O.le (t 0) (t n)
  | 0, _ => O.le_refl _
  | n + 1, h => by
    have ih := mono κ hκ t ht0 n (fun k hk => h k (Nat.lt_succ_of_lt hk))
    have p := O.le_trans _ _ _ ht0 ih
    refine O.le_trans _ _ _ ih (O.le_trans _ _ _ ?_ (h n (Nat.lt_succ_self n)))
    exact of_cert K O _ _ _ (O.mul_nonneg _ _ hκ (O.mul_nonneg _ _ p p)) (by lib_ring)

/-- **n steps from t_0 raise t by at least n·κ t_0²** -/
theorem steps (κ : R) (hκ : O.le K.zero κ) (t : Nat → R) (ht0 : O.le K.zero (t 0)) : ∀ n,
    (∀ k, k < n → O.le (K.add (t k) (K.mul κ (K.mul (t k) (t k)))) (t (k + 1))) →
    O.le (K.add (t 0) (sumN K (fun _ => K.mul κ (K.mul (t 0) (t 0))) n)) (t n)
  | 0, _ => by
    show O.le (K.add (t 0) K.zero) (t 0)
    have e : K.add (t 0) K.zero = t 0 := by lib_ring
    rw [e]
    exact O.le_refl _
  | n + 1, h => by
    have h' := fun k (hk : k < n) => h k (Nat.lt_succ_of_lt hk)
    have ih := steps κ hκ t ht0 n h'
    have m := to_sub K O _ _ (mono K O κ hκ t ht0 n h')
    have p := O.le_trans _ _ _ ht0 (mono K O κ hκ t ht0 n h')
    have s := to_sub K O _ _ (h n (Nat.lt_succ_self n))
    have q := O.mul_nonneg _ _ hκ (O.mul_nonneg _ _ m (nn_add K O _ _ p ht0))
    show O.le (K.add (t 0) (K.add (sumN K (fun _ => K.mul κ (K.mul (t 0) (t 0))) n) (K.mul κ (K.mul (t 0) (t 0))))) (t (n + 1))
    exact of_cert K O _ _ _ (nn_add K O _ _ (to_sub K O _ _ ih) (nn_add K O _ _ s q)) (by lib_ring)

/-- **one step of the bridge**: a model step gaining 2κ t² and an error at most C t³ with C t ≤ κ leave a gain κ t² -/
theorem step_of_model (κ C x m y e : R) (hx : O.le K.zero x)
    (hm : O.le (K.add x (K.add (K.mul κ (K.mul x x)) (K.mul κ (K.mul x x)))) m)
    (hy : O.le (K.add m (K.neg e)) y) (he : O.le e (K.mul C (K.mul (K.mul x x) x))) (hC : O.le (K.mul C x) κ) :
    O.le e (K.mul κ (K.mul x x)) ∧ O.le (K.add x (K.mul κ (K.mul x x))) y := by
  have q := O.mul_nonneg _ _ (to_sub K O _ _ hC) (O.mul_nonneg _ _ hx hx)
  have h1 : O.le e (K.mul κ (K.mul x x)) :=
    of_cert K O _ _ _ (nn_add K O _ _ (to_sub K O _ _ he) q) (by lib_ring)
  exact ⟨h1, of_cert K O _ _ _ (nn_add K O _ _ (nn_add K O _ _ (to_sub K O _ _ hm) (to_sub K O _ _ hy)) (to_sub K O _ _ h1)) (by lib_ring)⟩

/-- **the bridge along a trajectory**: model gains 2κ t², errors at most C t³ while C t ≤ κ.  Then the true sequence gains
  κ t² at every step and the errors of all n steps together are at most t_n − t_0 -/
theorem uv_bridge (κ C : R) (t m e : Nat → R) (n : Nat) (ht : ∀ k, k < n → O.le K.zero (t k))
    (hm : ∀ k, k < n → O.le (K.add (t k) (K.add (K.mul κ (K.mul (t k) (t k))) (K.mul κ (K.mul (t k) (t k))))) (m k))
    (hy : ∀ k, k < n → O.le (K.add (m k) (K.neg (e k))) (t (k + 1)))
    (he : ∀ k, k < n → O.le (e k) (K.mul C (K.mul (K.mul (t k) (t k)) (t k)))) (hC : ∀ k, k < n → O.le (K.mul C (t k)) κ) :
    (∀ k, k < n → O.le (K.add (t k) (K.mul κ (K.mul (t k) (t k)))) (t (k + 1))) ∧
      O.le (K.add (sumN K e n) (t 0)) (t n) := by
  have s := fun k (hk : k < n) => step_of_model K O κ C (t k) (m k) (t (k + 1)) (e k) (ht k hk) (hm k hk) (hy k hk) (he k hk) (hC k hk)
  refine ⟨fun k hk => (s k hk).2, ?_⟩
  have a := sum_mono K O e (fun k => K.mul κ (K.mul (t k) (t k))) n (fun k hk => (s k hk).1)
  rw [sumN_mul K κ (fun k => K.mul (t k) (t k)) n] at a
  exact O.le_trans _ _ _ (O.add_le_add _ _ _ _ a (O.le_refl _)) (tele K O κ t n (fun k hk => (s k hk).2))

end UVRec

#print axioms UVRec.tele
#print axioms UVRec.err_sum
#print axioms UVRec.mono
#print axioms UVRec.steps
#print axioms UVRec.step_of_model
#print axioms UVRec.uv_bridge
