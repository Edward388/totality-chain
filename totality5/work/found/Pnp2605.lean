/-
  T330 piece 2605. found/Pnp2605 -- H67 path (i), piece K3f: OPS Lemma 23 in its contrapositive form.
  OPS 2018 Lemma 23 (hm.pdf, original checked) is used as: if f has no small circuit, then some point y is good, i.e.
  more than a 1/D fraction of the remaining circuits are wrong at y. Pnp2603.lemma23 needed the bound at every y; here
  the bound is only needed on pts (good_wordM, maj_existsM, lemma23M, re-proved with member-restricted sums), and by
  a finite search over pts (split_pts) the contrapositive gives a point of pts where D times the number of wrong
  circuits exceeds |R| (good_point), constructively.
    * sum_leM, good_wordM, maj_existsM, lemma23M, split_pts, good_point.
  CIC dependence: none.
-/
import found.Pnp2603
namespace Found.Pnp2605
set_option autoImplicit false
open Found.Pnp679 (rdW)
open Found.Pnp2512 (NG runN WFC)
open Found.Pnp2591 (wcnt words countB len_words)
open Found.Pnp2592 (anyP sumY union_le exists_not mem_words per_point sum_mul)
open Found.Pnp2600 (GoodV votes voteC voteO nthD vote_thr len_voteC)
open Found.Pnp2601 (wf_voteC out_lt)
open Found.Pnp2603 (GoodR goodV_of sumC_le)

theorem sum_leM {P : Type} (f : P -> Nat) (c : Nat) : forall ys : List P, (forall y, List.Mem y ys -> f y ≤ c) ->
    sumY f ys ≤ ys.length * c
  | [], _ => Nat.zero_le _
  | y :: ys, hf => by
    show f y + sumY f ys ≤ (ys.length + 1) * c
    have e : (ys.length + 1) * c = c + ys.length * c := by lib_nat
    rw [e]; exact Nat.add_le_add (hf y (List.Mem.head _)) (sum_leM f c ys (fun y' h => hf y' (List.Mem.tail _ h)))

theorem good_wordM {A P : Type} (wr : A -> P -> Bool) (R : List A) (pts : List P) (k h D : Nat) (hr : 1 ≤ R.length)
    (hD : forall y, List.Mem y pts -> D * wcnt (fun g => wr g y) R ≤ R.length) (hN : pts.length * 2 ^ k < D ^ h) :
    Exists fun T : List A => T.length = k /\ (forall g, List.Mem g T -> List.Mem g R) /\
      forall y, List.Mem y pts -> wcnt (fun g => wr g y) T < h := by
  let bad : P -> List A -> Bool := fun y T => Nat.ble h (wcnt (fun g => wr g y) T)
  have u := union_le bad (words R k) pts
  have s1 : sumY (fun y => countB (bad y) (words R k)) pts * D ^ h ≤ pts.length * (2 ^ k * R.length ^ k) := by
    rw [sum_mul]
    exact sum_leM _ _ pts (fun y hy => per_point (fun g => wr g y) R k h D hr (hD y hy))
  have hrk : 1 ≤ R.length ^ k := Found.Pnp2581.pow_pos' _ hr k
  have s2 : countB (anyP bad pts) (words R k) < (words R k).length := by
    rw [len_words]
    cases Found.Pnp2581.lt_or_ge' (countB (anyP bad pts) (words R k)) (R.length ^ k) with
    | inl l => exact l
    | inr g =>
      apply False.elim
      have c1 : R.length ^ k * D ^ h ≤ pts.length * (2 ^ k * R.length ^ k) :=
        Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_trans g u)) s1
      have c2 : pts.length * (2 ^ k * R.length ^ k) = (pts.length * 2 ^ k) * R.length ^ k := by lib_nat
      rw [c2] at c1
      have c3 : (pts.length * 2 ^ k + 1) * R.length ^ k ≤ D ^ h * R.length ^ k := Nat.mul_le_mul_right _ hN
      have c4 : (pts.length * 2 ^ k + 1) * R.length ^ k = pts.length * 2 ^ k * R.length ^ k + R.length ^ k := by lib_nat
      rw [c4, Nat.mul_comm (D ^ h)] at c3
      exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right hrk) c3) c1)
  obtain ⟨T, hm, hT⟩ := exists_not (anyP bad pts) (words R k) s2
  obtain ⟨hl, hR⟩ := mem_words R k T hm
  refine ⟨T, hl, hR, fun y hy => ?_⟩
  have any_f : forall ys : List P, anyP bad ys T = false -> List.Mem y ys -> bad y T = false := fun ys => by
    induction ys with
    | nil => intro _ h2; exact nomatch h2
    | cons y' ys ih =>
      intro h1 h2
      have h1' : (bad y' T || anyP bad ys T) = false := h1
      cases hb : bad y' T with
      | true => rw [hb] at h1'; exact Bool.noConfusion h1'
      | false =>
        rw [hb] at h1'
        cases h2 with
        | head => exact hb
        | tail _ h3 => exact ih h1' h3
  have hb := any_f pts hT hy
  cases Found.Pnp2581.lt_or_ge' (wcnt (fun g => wr g y) T) h with
  | inl l => exact l
  | inr g =>
    have : bad y T = true := Nat.ble_eq_true_of_le g
    rw [this] at hb; exact Bool.noConfusion hb

theorem maj_existsM {A P : Type} (ev : A -> P -> Bool) (f : P -> Bool) (R : List A) (pts : List P) (k h D : Nat)
    (hr : 1 ≤ R.length) (hkh : k + 1 = h + h)
    (hD : forall y, List.Mem y pts -> D * wcnt (fun g => xor (ev g y) (f y)) R ≤ R.length) (hN : pts.length * 2 ^ k < D ^ h) :
    Exists fun T : List A => T.length = k /\ (forall g, List.Mem g T -> List.Mem g R) /\
      forall y, List.Mem y pts -> Nat.ble h (wcnt (fun g => ev g y) T) = f y := by
  obtain ⟨T, hl, hR, hw⟩ := good_wordM (fun g y => xor (ev g y) (f y)) R pts k h D hr hD hN
  exact ⟨T, hl, hR, fun y hy => Found.Pnp2594.vote_ok (fun g => ev g y) (f y) T k h hl hkh (hw y hy)⟩

/-- **OPS Lemma 23, majority half, with the bound only on pts.** -/
theorem lemma23M (n s k h D : Nat) (R : List (Prod (List NG) Nat)) (hR : forall V, List.Mem V R -> GoodR (n + 1) s V)
    (hr : 1 ≤ R.length) (f : List Bool -> Bool) (pts : List (List Bool)) (hpts : forall y, List.Mem y pts -> y.length = n + 1)
    (hkh : k + 1 = (h + 1) + (h + 1))
    (hD : forall y, List.Mem y pts -> D * wcnt (fun V => xor (votes y V) (f y)) R ≤ R.length)
    (hN : pts.length * 2 ^ k < D ^ (h + 1)) :
    Exists fun C : List NG => Exists fun o : Nat => WFC (n + 1) 0 C /\ o < n + 1 + C.length /\
      C.length ≤ 3 + k * s + 3 * (h + 1) * k /\ forall y, List.Mem y pts -> rdW (runN y C) o = f y := by
  obtain ⟨T, hl, hT, hv⟩ := maj_existsM (fun V y => votes y V) f R pts k (h + 1) D hr hkh hD hN
  have hg := goodV_of (n + 1) s R hR T hT
  refine ⟨voteC (n + 1) (h + 1) T, nthD (voteO (n + 1) (h + 1) T) h, wf_voteC n (h + 1) T hg, out_lt n h T, ?_, ?_⟩
  · rw [len_voteC, hl]
    have b := sumC_le (n + 1) s R hR T hT
    rw [hl] at b
    exact Nat.add_le_add_right (Nat.add_le_add_left b 3) _
  · intro y hy
    rw [vote_thr y n h (hpts y hy) T hg]
    exact hv y hy

/-- A finite list: either the bound holds at all its points or it fails at one of them. -/
theorem split_pts {P : Type} (a : P -> Nat) (b : Nat) : forall pts : List P,
    (forall y, List.Mem y pts -> a y ≤ b) \/ Exists fun y => List.Mem y pts /\ b < a y
  | [] => Or.inl (fun _ h => nomatch h)
  | y :: ys => by
    cases Found.Pnp2581.lt_or_ge' b (a y) with
    | inl l => exact Or.inr ⟨y, List.Mem.head _, l⟩
    | inr g =>
      cases split_pts a b ys with
      | inl h => exact Or.inl (fun y' hy' => by
          cases hy' with
          | head => exact g
          | tail _ h2 => exact h y' h2)
      | inr h => obtain ⟨y', hm, hl⟩ := h; exact Or.inr ⟨y', List.Mem.tail _ hm, hl⟩

/-- **OPS Lemma 23, contrapositive: without a small circuit for f on pts there is a good point.** -/
theorem good_point (n s k h D : Nat) (R : List (Prod (List NG) Nat)) (hR : forall V, List.Mem V R -> GoodR (n + 1) s V)
    (hr : 1 ≤ R.length) (f : List Bool -> Bool) (pts : List (List Bool)) (hpts : forall y, List.Mem y pts -> y.length = n + 1)
    (hkh : k + 1 = (h + 1) + (h + 1)) (hN : pts.length * 2 ^ k < D ^ (h + 1))
    (hno : forall (C : List NG) (o : Nat), WFC (n + 1) 0 C -> o < n + 1 + C.length -> C.length ≤ 3 + k * s + 3 * (h + 1) * k ->
      Exists fun y => List.Mem y pts /\ rdW (runN y C) o ≠ f y) :
    Exists fun y => List.Mem y pts /\ R.length < D * wcnt (fun V => xor (votes y V) (f y)) R := by
  cases split_pts (fun y => D * wcnt (fun V => xor (votes y V) (f y)) R) R.length pts with
  | inr h2 => exact h2
  | inl hD =>
    apply False.elim
    obtain ⟨C, o, hw, ho, hs, hc⟩ := lemma23M n s k h D R hR hr f pts hpts hkh hD hN
    obtain ⟨y, hy, hne⟩ := hno C o hw ho hs
    exact hne (hc y hy)

end Found.Pnp2605

#print axioms Found.Pnp2605.sum_leM
#print axioms Found.Pnp2605.good_wordM
#print axioms Found.Pnp2605.maj_existsM
#print axioms Found.Pnp2605.lemma23M
#print axioms Found.Pnp2605.split_pts
#print axioms Found.Pnp2605.good_point
