/-
  T330 piece 2592. found/Pnp2592 -- H67 path (i), piece K2b: a word that is good at every point.
  Points y range over a list pts, letters g over R (r = |R| > 0), and wr g y marks the letters wrong at y.
  If D * (number of letters wrong at y) <= r at every point and |pts| * 2^k < D^h, then some word T of length k over
  R has fewer than h wrong letters at every point (good_word). Per point, Pnp2591.big_bound gives
  bigC * D^h <= 2^k r^k (per_point); a union bound over the points (count_or, union_le) leaves fewer bad words than
  words, so some word is bad nowhere (exists_not). With k voters and 2h > k this is the majority step of
  OPS 2018 Lemma 23 (hm.pdf, original checked).
    * pow_le_base, count_or, anyP, sumY, union_le, exists_not, mem_app_or, mem_pre, mem_extW, mem_words,
      per_point, sum_le, good_word.
  CIC dependence: none.
-/
import found.Pnp2591
import found.Pnp101
namespace Found.Pnp2592
set_option autoImplicit false
open Found.Pnp2591 (wcnt pre extW words countB bigC big_bound len_words countB_app)

theorem pow_le_base {a b : Nat} (h : a ≤ b) : forall k : Nat, a ^ k ≤ b ^ k
  | 0 => Nat.le_refl 1
  | k + 1 => by rw [Nat.pow_succ, Nat.pow_succ]; exact Nat.mul_le_mul (pow_le_base h k) h

section
variable {A P : Type}

theorem count_or (p q : List A -> Bool) : forall W : List (List A),
    countB (fun T => p T || q T) W ≤ countB p W + countB q W
  | [] => Nat.le_refl 0
  | T :: W => by
    show cond (p T || q T) 1 0 + countB _ W ≤ cond (p T) 1 0 + countB p W + (cond (q T) 1 0 + countB q W)
    have ih := count_or p q W
    have e : cond (p T) 1 0 + countB p W + (cond (q T) 1 0 + countB q W) =
      (cond (p T) 1 0 + cond (q T) 1 0) + (countB p W + countB q W) := by lib_nat
    rw [e]
    refine Nat.add_le_add ?_ ih
    cases p T <;> cases q T <;> first | exact Nat.le_refl _ | exact Nat.le_succ _

def anyP (bad : P -> List A -> Bool) : List P -> List A -> Bool
  | [], _ => false
  | y :: ys, T => bad y T || anyP bad ys T

def sumY (f : P -> Nat) : List P -> Nat
  | [] => 0
  | y :: ys => f y + sumY f ys

theorem union_le (bad : P -> List A -> Bool) (W : List (List A)) : forall ys : List P,
    countB (anyP bad ys) W ≤ sumY (fun y => countB (bad y) W) ys
  | [] => by
    have e : countB (anyP bad []) W = 0 := by
      have z : forall W' : List (List A), countB (anyP bad []) W' = 0 := fun W' => by
        induction W' with
        | nil => rfl
        | cons T W'' ih => show 0 + countB (anyP bad []) W'' = 0; rw [ih]
      exact z W
    rw [e]; exact Nat.le_refl 0
  | y :: ys => Nat.le_trans (count_or (bad y) (anyP bad ys) W) (Nat.add_le_add_left (union_le bad W ys) _)

theorem exists_not (p : List A -> Bool) : forall W : List (List A), countB p W < W.length ->
    exists T, List.Mem T W /\ p T = false
  | [], h => absurd h (Nat.not_lt_zero _)
  | T :: W, h => by
    cases hp : p T with
    | false => exact ⟨T, List.Mem.head _, hp⟩
    | true =>
      have h' : 1 + countB p W < W.length + 1 := by
        have q : cond (p T) 1 0 + countB p W < W.length + 1 := h
        rw [hp] at q; exact q
      have h2 : countB p W < W.length := Nat.lt_of_succ_lt_succ (by rw [Nat.add_comm] at h'; exact h')
      obtain ⟨T', hm, hT⟩ := exists_not p W h2
      exact ⟨T', List.Mem.tail _ hm, hT⟩

theorem mem_app_or {T : List A} : forall l1 l2 : List (List A), List.Mem T (l1 ++ l2) -> List.Mem T l1 \/ List.Mem T l2
  | [], _, h => Or.inr h
  | a :: l1, l2, h => by
    cases h with
    | head => exact Or.inl (List.Mem.head _)
    | tail _ h2 =>
      cases mem_app_or l1 l2 h2 with
      | inl h3 => exact Or.inl (List.Mem.tail _ h3)
      | inr h3 => exact Or.inr h3

theorem mem_pre {T : List A} (g : A) : forall W : List (List A), List.Mem T (pre g W) ->
    exists T', T = g :: T' /\ List.Mem T' W
  | [], h => nomatch h
  | U :: W, h => by
    cases h with
    | head => exact ⟨U, rfl, List.Mem.head _⟩
    | tail _ h2 =>
      obtain ⟨T', e, hm⟩ := mem_pre g W h2
      exact ⟨T', e, List.Mem.tail _ hm⟩

theorem mem_extW {T : List A} (W : List (List A)) : forall R : List A, List.Mem T (extW R W) ->
    exists g T', List.Mem g R /\ T = g :: T' /\ List.Mem T' W
  | [], h => nomatch h
  | g :: R, h => by
    cases mem_app_or (pre g W) (extW R W) h with
    | inl h1 =>
      obtain ⟨T', e, hm⟩ := mem_pre g W h1
      exact ⟨g, T', List.Mem.head _, e, hm⟩
    | inr h1 =>
      obtain ⟨g', T', hg, e, hm⟩ := mem_extW W R h1
      exact ⟨g', T', List.Mem.tail _ hg, e, hm⟩

/-- Words of length k over R have length k and letters in R. -/
theorem mem_words (R : List A) : forall (k : Nat) (T : List A), List.Mem T (words R k) ->
    T.length = k /\ forall g, List.Mem g T -> List.Mem g R
  | 0, T, h => by
    cases h with
    | head => exact ⟨rfl, fun _ hg => nomatch hg⟩
    | tail _ h2 => exact nomatch h2
  | k + 1, T, h => by
    obtain ⟨g, T', hg, e, hm⟩ := mem_extW (words R k) R h
    obtain ⟨hl, hT⟩ := mem_words R k T' hm
    rw [e]
    refine ⟨by show T'.length + 1 = k + 1; rw [hl], fun g' hg' => ?_⟩
    cases hg' with
    | head => exact hg
    | tail _ h3 => exact hT g' h3

theorem per_point (m : A -> Bool) (R : List A) (k h D : Nat) (hr : 1 ≤ R.length) (hD : D * wcnt m R ≤ R.length) :
    bigC m R k h * D ^ h ≤ 2 ^ k * R.length ^ k := by
  have b := big_bound m R k h
  have p1 : (D * wcnt m R) ^ h ≤ R.length ^ h := pow_le_base hD h
  rw [Found.Pnp2581.pow_mul'] at p1
  have hrh : 1 ≤ R.length ^ h := Found.Pnp2581.pow_pos' _ hr h
  apply Found.Pnp101.cancel_r hrh
  calc bigC m R k h * D ^ h * R.length ^ h = D ^ h * (bigC m R k h * R.length ^ h) := by lib_nat
    _ ≤ D ^ h * (2 ^ k * wcnt m R ^ h * R.length ^ k) := Nat.mul_le_mul_left _ b
    _ = 2 ^ k * R.length ^ k * (D ^ h * wcnt m R ^ h) := by lib_nat
    _ ≤ 2 ^ k * R.length ^ k * R.length ^ h := Nat.mul_le_mul_left _ p1

theorem sum_le (f : P -> Nat) (c : Nat) (hf : forall y, f y ≤ c) : forall ys : List P, sumY f ys ≤ ys.length * c
  | [] => Nat.zero_le _
  | y :: ys => by
    show f y + sumY f ys ≤ (ys.length + 1) * c
    have e : (ys.length + 1) * c = c + ys.length * c := by lib_nat
    rw [e]; exact Nat.add_le_add (hf y) (sum_le f c hf ys)

theorem sum_mul (f : P -> Nat) (c : Nat) : forall ys : List P, sumY f ys * c = sumY (fun y => f y * c) ys
  | [] => Nat.zero_mul _
  | y :: ys => by
    show (f y + sumY f ys) * c = f y * c + sumY (fun y => f y * c) ys
    rw [<- sum_mul f c ys]; lib_nat

/-- **A word of k letters from R with fewer than h wrong letters at every point.** -/
theorem good_word (wr : A -> P -> Bool) (R : List A) (pts : List P) (k h D : Nat) (hr : 1 ≤ R.length)
    (hD : forall y, D * wcnt (fun g => wr g y) R ≤ R.length) (hN : pts.length * 2 ^ k < D ^ h) :
    exists T : List A, T.length = k /\ (forall g, List.Mem g T -> List.Mem g R) /\
      forall y, List.Mem y pts -> wcnt (fun g => wr g y) T < h := by
  let bad : P -> List A -> Bool := fun y T => Nat.ble h (wcnt (fun g => wr g y) T)
  have u := union_le bad (words R k) pts
  have s1 : sumY (fun y => countB (bad y) (words R k)) pts * D ^ h ≤ pts.length * (2 ^ k * R.length ^ k) := by
    rw [sum_mul]
    exact sum_le _ _ (fun y => per_point (fun g => wr g y) R k h D hr (hD y)) pts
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
end

end Found.Pnp2592

#print axioms Found.Pnp2592.pow_le_base
#print axioms Found.Pnp2592.count_or
#print axioms Found.Pnp2592.union_le
#print axioms Found.Pnp2592.exists_not
#print axioms Found.Pnp2592.mem_app_or
#print axioms Found.Pnp2592.mem_pre
#print axioms Found.Pnp2592.mem_extW
#print axioms Found.Pnp2592.mem_words
#print axioms Found.Pnp2592.per_point
#print axioms Found.Pnp2592.sum_le
#print axioms Found.Pnp2592.sum_mul
#print axioms Found.Pnp2592.good_word
