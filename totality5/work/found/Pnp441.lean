/-
  T330 piece 441. found/Pnp441 -- a good restriction for a sequence of DNFs exists (route W,
  algorithmic side: fifteenth counting piece of the extended switching lemma).

  With Pnp440.switchingS: when
      2^m * (16 w l)^s < d^s        (l = k + s stars, n = l + d variables, m DNFs of width w),
  the bad restrictions are fewer than all cR n l of them (Pnp377.cr_pos), so some restriction
  vector of length n with l stars leaves the common canonical tree of the whole sequence
  (Pnp426.seqT) of height below s (good_seq, through Pnp377.exists_fail). This is the existence
  that the nondeterministic version of the switching algorithm guesses.
    * e1, good_seq.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp440
import found.Pnp377

namespace Found.Pnp441

open Found.Pnp337 (Term DNF)
open Found.Pnp339 (DT vs)
open Found.Pnp340 (ht)
open Found.Pnp350 (Cst)
open Found.Pnp365 (get)
open Found.Pnp369 (VK cR len_vk vk_sound)
open Found.Pnp373 (filtB)
open Found.Pnp377 (exists_fail cr_pos lt_of_ble_false)
open Found.Pnp426 (seqT)
open Found.Pnp440 (switchingS)

theorem e1 (P C Q : Nat) : P * (C * Q) = C * (P * Q) := by
  rw [← Found.Owf10.mul_assoc', Nat.mul_comm P, Found.Owf10.mul_assoc']

/-- A restriction good for the whole sequence exists when 2^m (16 w l)^s < d^s. -/
theorem good_seq (h : (Nat -> Option Bool) -> DT) (hh : forall sigma, Exists fun c => h sigma = .leaf c)
    (Ds : List DNF) (k s d w : Nat) (hcs : forall D, D ∈ Ds -> forall t, t ∈ D -> Cst t)
    (hn : forall D, D ∈ Ds -> forall t : Term, t ∈ D -> forall u, u ∈ vs t -> u < k + s + d)
    (hw : forall D, D ∈ Ds -> forall t, t ∈ D -> t.length <= w)
    (hsmall : 2 ^ Ds.length * (16 * w * (k + s)) ^ s < d ^ s) :
    Exists fun v : List (Option Bool) => v.length = k + s + d /\ v ∈ VK (k + s + d) (k + s) /\
      ht (seqT h Ds (get v)) < s := by
  have hl := switchingS h hh Ds k s d w hcs hn hw
  have hc := cr_pos (k + s + d) (k + s) (Nat.le_add_right _ _)
  have hlt : (filtB (fun v => Nat.ble s (ht (seqT h Ds (get v)))) (VK (k + s + d) (k + s))).length <
      (VK (k + s + d) (k + s)).length := by
    rw [len_vk]
    cases Nat.lt_or_ge (filtB (fun v => Nat.ble s (ht (seqT h Ds (get v)))) (VK (k + s + d) (k + s))).length
      (cR (k + s + d) (k + s)) with
    | inl h0 => exact h0
    | inr h0 =>
      have h1 : cR (k + s + d) (k + s) * d ^ s <=
          2 ^ Ds.length * (cR (k + s + d) (k + s) * (16 * w * (k + s)) ^ s) :=
        Nat.le_trans (Nat.mul_le_mul_right _ h0) hl
      rw [e1] at h1
      have h2 : cR (k + s + d) (k + s) * (2 ^ Ds.length * (16 * w * (k + s)) ^ s) <
          cR (k + s + d) (k + s) * d ^ s := Nat.mul_lt_mul_of_pos_left hsmall hc
      exact absurd (Nat.lt_of_le_of_lt h1 h2) (Nat.lt_irrefl _)
  obtain ⟨v, hv, ev⟩ := exists_fail _ _ hlt
  exact ⟨v, (vk_sound _ _ v hv).1, hv, lt_of_ble_false s _ ev⟩

end Found.Pnp441

#print axioms Found.Pnp441.e1
#print axioms Found.Pnp441.good_seq
