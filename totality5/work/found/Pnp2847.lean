/-
  T330 piece 2847. found/Pnp2847 -- H67 path (i), piece K6f-23g2b: the number of query bit patterns.
  The query condition of decide_allF (Pnp2842) counts Q = |qbL (pairsW pts t0)|: one entry for every pair (w, y)
  with a word w of fewer than t0 points and every bit string of length |w| + 1. The words of length t have
  |pts|^t entries (len_words), so |pairsW pts t| + 1 <= (|pts| + 1)^t (len_pairsW), every word in pairsW pts t has
  fewer than t points (pairsW_short), and each pair gives at most pow2 t bit strings (len_qbL). With
  |pts| <= 2^(n+1) this gives Q <= 2^((n+3) t0) (q_bound), so hh = (n+3) t0 + 1 (Pnp2845.par_hh) is polynomial.
    * len_fm, len_words, pw2, pw_mul, pow_mono, len_pairsW, mem_words_len, pairsW_short, len_qbL, q_bound.
  CIC dependence: none.
-/
import found.Pnp2846
namespace Found.Pnp2847
set_option autoImplicit false
open Found.Pnp9 (pow2)
open Found.Pnp2655 (words pairsW)
open Found.Pnp2806 (QP qbL)

theorem len_fm {A B : Type} (f : A -> List B) (c : Nat) (hf : forall a, (f a).length = c) :
    forall l : List A, (l.flatMap f).length = l.length * c
  | [] => (Nat.zero_mul c).symm
  | a :: l => by
    show (f a ++ l.flatMap f).length = (l.length + 1) * c
    rw [Found.Pnp2588.len_app, hf a, len_fm f c hf l, Nat.succ_mul, Nat.add_comm]

theorem len_words {X : Type} (pts : List X) : forall t, (words pts t).length = pts.length ^ t
  | 0 => rfl
  | t + 1 => by
    show ((words pts t).flatMap (fun w => pts.map (fun y => w ++ [y]))).length = pts.length ^ t * pts.length
    rw [len_fm _ pts.length (fun w => Found.Pnp2694.len_map' _ pts), len_words pts t]

theorem pw2 : forall k, pow2 k = 2 ^ k
  | 0 => rfl
  | k + 1 => by
    show pow2 k + pow2 k = 2 ^ k * 2
    rw [pw2 k, Nat.mul_two]

theorem pw_mul (a : Nat) : forall t, (2 ^ a) ^ t = 2 ^ (a * t)
  | 0 => rfl
  | t + 1 => by
    show (2 ^ a) ^ t * 2 ^ a = 2 ^ (a * t + a)
    rw [pw_mul a t, Found.Pnp2845.pw_add]

theorem pow_mono (a b : Nat) (h : a ≤ b) : forall t, a ^ t ≤ b ^ t
  | 0 => Nat.le_refl 1
  | t + 1 => Nat.mul_le_mul (pow_mono a b h t) h

theorem e_step (S W P : Nat) : S + W * P + 1 = (S + 1) + W * P := by lib_nat
theorem e_stp2 (Q P : Nat) : Q + Q * P = Q * (P + 1) := by lib_nat

/-- **|pairsW pts t| + 1 <= (|pts| + 1)^t.** -/
theorem len_pairsW {X : Type} (pts : List X) : forall t, (pairsW pts t).length + 1 ≤ (pts.length + 1) ^ t
  | 0 => Nat.le_refl 1
  | t + 1 => by
    show (pairsW pts t ++ (words pts t).flatMap (fun w => pts.map (fun y => (w, y)))).length + 1 ≤ (pts.length + 1) ^ t * (pts.length + 1)
    rw [Found.Pnp2588.len_app, len_fm _ pts.length (fun w => Found.Pnp2694.len_map' _ pts), len_words, e_step,
      <- e_stp2]
    exact Nat.add_le_add (len_pairsW pts t)
      (Nat.mul_le_mul_right _ (pow_mono _ _ (Nat.le_succ _) t))

theorem mem_words_len {X : Type} (pts : List X) : forall t (w : List X), List.Mem w (words pts t) -> w.length = t
  | 0, w, h => by
    cases h with
    | head => rfl
    | tail _ h' => exact nomatch h'
  | t + 1, w, h => by
    have key : forall l : List (List X), (forall v, List.Mem v l -> v.length = t) ->
        List.Mem w (l.flatMap (fun v => pts.map (fun y => v ++ [y]))) -> w.length = t + 1 := by
      intro l
      induction l with
      | nil => intro _ h; exact nomatch h
      | cons v l ih =>
        intro hl h
        cases Found.Pnp2691.mem_app_inv _ _ _ h with
        | inl h1 =>
          have aux : forall ys : List X, List.Mem w (ys.map (fun y => v ++ [y])) -> w.length = t + 1 := by
            intro ys
            induction ys with
            | nil => intro h; exact nomatch h
            | cons y ys ih2 =>
              intro h
              cases h with
              | head => rw [Found.Pnp2726.len_app1, hl v (.head _)]
              | tail _ h' => exact ih2 h'
          exact aux pts h1
        | inr h2 => exact ih (fun v' hv' => hl v' (.tail _ hv')) h2
    exact key (words pts t) (mem_words_len pts t) h

/-- **Every word in pairsW pts t has fewer than t points.** -/
theorem pairsW_short {X : Type} (pts : List X) : forall t (q : Prod (List X) X), List.Mem q (pairsW pts t) -> q.1.length < t
  | 0, _, h => nomatch h
  | t + 1, q, h => by
    cases Found.Pnp2691.mem_app_inv _ _ _ h with
    | inl h1 => exact Nat.lt_succ_of_lt (pairsW_short pts t q h1)
    | inr h2 =>
      have key : forall l : List (List X), (forall v, List.Mem v l -> v.length = t) ->
          List.Mem q (l.flatMap (fun w => pts.map (fun y => (w, y)))) -> q.1.length < t + 1 := by
        intro l
        induction l with
        | nil => intro _ h; exact nomatch h
        | cons v l ih =>
          intro hl h
          cases Found.Pnp2691.mem_app_inv _ _ _ h with
          | inl h1 =>
            have aux : forall ys : List X, List.Mem q (ys.map (fun y => (v, y))) -> q.1.length < t + 1 := by
              intro ys
              induction ys with
              | nil => intro h; exact nomatch h
              | cons y ys ih2 =>
                intro h
                cases h with
                | head => show v.length < t + 1; rw [hl v (.head _)]; exact Nat.lt_succ_self t
                | tail _ h' => exact ih2 h'
            exact aux pts h1
          | inr h2 => exact ih (fun v' hv' => hl v' (.tail _ hv')) h2
      exact key (words pts t) (mem_words_len pts t) h2

/-- **Each pair gives at most pow2 T bit strings.** -/
theorem len_qbL (T : Nat) : forall qs : List QP, (forall q, List.Mem q qs -> q.1.length < T) -> (qbL qs).length ≤ qs.length * pow2 T
  | [], _ => Nat.zero_le _
  | q :: qs, h => by
    show ((Found.Pnp8.allBits (q.1 ++ [q.2]).length).map (fun b => (q, b)) ++ qbL qs).length ≤ (qs.length + 1) * pow2 T
    rw [Found.Pnp2588.len_app, Found.Pnp2694.len_map', Found.Pnp9.length_allBits, Found.Pnp2726.len_app1, Nat.succ_mul,
      Nat.add_comm (qs.length * pow2 T)]
    refine Nat.add_le_add ?_ (len_qbL T qs (fun q' hq => h q' (.tail _ hq)))
    rw [pw2, pw2]
    exact Nat.pow_le_pow_right (Nat.succ_pos 1) (h q (.head _))

theorem e_q (n t : Nat) : (n + 2) * t + t = (n + 3) * t := by lib_nat

/-- **Q <= 2^((n+3) t0) when there are at most 2^(n+1) points.** -/
theorem q_bound (n t0 : Nat) (pts : List (List Bool)) (hp : pts.length ≤ 2 ^ (n + 1)) :
    (qbL (pairsW pts t0)).length ≤ 2 ^ ((n + 3) * t0) := by
  have h1 := len_qbL t0 (pairsW pts t0) (pairsW_short pts t0)
  have h2 : (pairsW pts t0).length ≤ 2 ^ ((n + 2) * t0) := by
    have hb : pts.length + 1 ≤ 2 ^ (n + 2) := by
      show pts.length + 1 ≤ 2 ^ (n + 1) * 2
      rw [Nat.mul_two]
      exact Nat.add_le_add hp (Found.Pnp2845.pw_pos _)
    rw [<- pw_mul]
    exact Nat.le_trans (Nat.le_of_succ_le (len_pairsW pts t0)) (pow_mono _ _ hb t0)
  rw [pw2] at h1
  rw [<- e_q, Found.Pnp2845.pw_add]
  exact Nat.le_trans h1 (Nat.mul_le_mul_right _ h2)

end Found.Pnp2847

#print axioms Found.Pnp2847.len_fm
#print axioms Found.Pnp2847.len_words
#print axioms Found.Pnp2847.pw2
#print axioms Found.Pnp2847.pw_mul
#print axioms Found.Pnp2847.pow_mono
#print axioms Found.Pnp2847.e_step
#print axioms Found.Pnp2847.e_stp2
#print axioms Found.Pnp2847.len_pairsW
#print axioms Found.Pnp2847.mem_words_len
#print axioms Found.Pnp2847.pairsW_short
#print axioms Found.Pnp2847.len_qbL
#print axioms Found.Pnp2847.e_q
#print axioms Found.Pnp2847.q_bound
