/-
  hodge/CornerCnt.lean — HODGE goal HC-T3d-2 (counting the corners exactly): the corner list corners d n of the
  Riemann sums of stmt/hodgef/Simplex has exactly bin d n entries, where bin is Pascal's triangle
  (bin d n = C(n, d)); and filtering corners d n by sum + d <= m (m <= n) gives corners d m on the nose.
    dec_t, dec_f, dec_iff         decide at a decided proposition, by hand
    filt_t, filt_f                filter at a cons cell
    filter_congr, filter_filter, filter_app, filter_nil, filter_map_cons, filter_fold
    loop_app, range_succ, map_app, range_zero_succ      List.range from either end
    fold_range_ext                a fold over List.range that is empty above m
    corners_filt                  filtering corners d n gives corners d m
    len_shift, len_congr, fold_map_succ                 lengths of appending folds
    corners_succ_zero, corners_pascal                   the two recursions of the count
    bin, corners_cnt              the statement
  Lean 4 core plus hodge/CornerLen, hodge/CornerMem, hodge/CornerSum, hodge/NegKernel. Proofs by hand.
-/
import hodge.CornerLen
import hodge.CornerMem
import hodge.CornerSum
import hodge.NegKernel

namespace CornerCnt
open Open.HodgeF CornerLen

section
variable {α : Type}

theorem dec_t {p : Prop} [inst : Decidable p] (h : p) : decide p = true := by
  cases inst with
  | isTrue _ => rfl
  | isFalse hn => exact absurd h hn

theorem dec_f {p : Prop} [inst : Decidable p] (h : ¬ p) : decide p = false := by
  cases inst with
  | isTrue hp => exact absurd hp h
  | isFalse _ => rfl

theorem dec_iff {p q : Prop} [ip : Decidable p] [iq : Decidable q] (h : p ↔ q) : decide p = decide q := by
  cases iq with
  | isTrue hq => exact dec_t (h.2 hq)
  | isFalse hq => exact dec_f (fun hp => hq (h.1 hp))

theorem filt_t (p : α → Bool) (a : α) (l : List α) (h : p a = true) : (a :: l).filter p = a :: l.filter p := by
  show (match p a with | true => a :: l.filter p | false => l.filter p) = a :: l.filter p
  rw [h]

theorem filt_f (p : α → Bool) (a : α) (l : List α) (h : p a = false) : (a :: l).filter p = l.filter p := by
  show (match p a with | true => a :: l.filter p | false => l.filter p) = l.filter p
  rw [h]

theorem filter_congr (p q : α → Bool) : ∀ l : List α, (∀ x, x ∈ l → p x = q x) → l.filter p = l.filter q
  | [], _ => rfl
  | a :: l, h => by
    have ih := filter_congr p q l (fun x hx => h x (List.Mem.tail _ hx))
    have ha := h a (List.Mem.head _)
    cases hq : q a with
    | true =>
      rw [filt_t p a l (ha.trans hq), filt_t q a l hq, ih]
    | false =>
      rw [filt_f p a l (ha.trans hq), filt_f q a l hq, ih]

theorem filter_filter (p q : α → Bool) (h : ∀ x, q x = true → p x = true) :
    ∀ l : List α, (l.filter p).filter q = l.filter q
  | [] => rfl
  | a :: l => by
    have ih := filter_filter p q h l
    cases hq : q a with
    | true =>
      rw [filt_t p a l (h a hq), filt_t q a (l.filter p) hq, filt_t q a l hq, ih]
    | false =>
      cases hp : p a with
      | true => rw [filt_t p a l hp, filt_f q a (l.filter p) hq, filt_f q a l hq, ih]
      | false => rw [filt_f p a l hp, filt_f q a l hq, ih]

theorem filter_app (p : α → Bool) : ∀ l1 l2 : List α, (l1 ++ l2).filter p = l1.filter p ++ l2.filter p
  | [], _ => rfl
  | a :: l1, l2 => by
    show (a :: (l1 ++ l2)).filter p = (a :: l1).filter p ++ l2.filter p
    cases hp : p a with
    | true =>
      rw [filt_t p a _ hp, filt_t p a _ hp, filter_app p l1 l2]
      all_goals rfl
    | false =>
      rw [filt_f p a _ hp, filt_f p a _ hp, filter_app p l1 l2]

theorem filter_nil (p : α → Bool) : ∀ l : List α, (∀ x, x ∈ l → p x = false) → l.filter p = []
  | [], _ => rfl
  | a :: l, h => by
    rw [filt_f p a l (h a (List.Mem.head _))]
    exact filter_nil p l (fun x hx => h x (List.Mem.tail _ hx))

theorem filter_map_cons (i : Nat) (q : List Nat → Bool) : ∀ l : List (List Nat),
    (l.map (fun c => i :: c)).filter q = (l.filter (fun c => q (i :: c))).map (fun c => i :: c)
  | [] => rfl
  | c :: l => by
    show ((i :: c) :: l.map (fun c => i :: c)).filter q = ((c :: l).filter (fun c => q (i :: c))).map (fun c => i :: c)
    cases hq : q (i :: c) with
    | true =>
      rw [filt_t q (i :: c) _ hq, filt_t (fun c => q (i :: c)) c l hq, filter_map_cons i q l]
      all_goals rfl
    | false =>
      rw [filt_f q (i :: c) _ hq, filt_f (fun c => q (i :: c)) c l hq, filter_map_cons i q l]

theorem filter_fold {β : Type} (F : Nat → List β) (q : β → Bool) : ∀ (l : List Nat) (acc : List β),
    (l.foldl (fun acc i => acc ++ F i) acc).filter q = l.foldl (fun acc i => acc ++ (F i).filter q) (acc.filter q)
  | [], _ => rfl
  | i :: l, acc => by
    show (l.foldl (fun acc i => acc ++ F i) (acc ++ F i)).filter q
      = l.foldl (fun acc i => acc ++ (F i).filter q) (acc.filter q ++ (F i).filter q)
    rw [filter_fold F q l (acc ++ F i), filter_app q acc (F i)]

theorem fold_ext {β : Type} (F G : Nat → List β) : ∀ (l : List Nat) (acc : List β), (∀ i, i ∈ l → F i = G i) →
    l.foldl (fun acc i => acc ++ F i) acc = l.foldl (fun acc i => acc ++ G i) acc
  | [], _, _ => rfl
  | i :: l, acc, h => by
    show l.foldl (fun acc i => acc ++ F i) (acc ++ F i) = l.foldl (fun acc i => acc ++ G i) (acc ++ G i)
    rw [h i (List.Mem.head _)]
    exact fold_ext F G l (acc ++ G i) (fun j hj => h j (List.Mem.tail _ hj))

theorem app_nil : ∀ l : List α, l ++ [] = l
  | [] => rfl
  | a :: l => congrArg (List.cons a) (app_nil l)

theorem app_assoc : ∀ (a b c : List α), (a ++ b) ++ c = a ++ (b ++ c)
  | [], _, _ => rfl
  | x :: a, b, c => congrArg (List.cons x) (app_assoc a b c)

end

/-! ## List.range from either end -/

theorem loop_app : ∀ (m : Nat) (l l' : List Nat), List.range.loop m (l ++ l') = List.range.loop m l ++ l'
  | 0, _, _ => rfl
  | m + 1, l, l' => loop_app m (m :: l) l'

theorem range_succ (n : Nat) : List.range (n + 1) = List.range n ++ [n] := loop_app n [] [n]

theorem map_app {β γ : Type} (f : β → γ) : ∀ l1 l2 : List β, (l1 ++ l2).map f = l1.map f ++ l2.map f
  | [], _ => rfl
  | a :: l1, l2 => congrArg (List.cons (f a)) (map_app f l1 l2)

theorem range_zero_succ : ∀ n : Nat, List.range (n + 1) = 0 :: (List.range n).map Nat.succ
  | 0 => rfl
  | n + 1 => by
    have l1 : List.range (n + 1 + 1) = (0 :: (List.range n).map Nat.succ) ++ [n + 1] := by
      rw [range_succ (n + 1), range_zero_succ n]
    have r1 : (List.range (n + 1)).map Nat.succ = (List.range n).map Nat.succ ++ [n + 1] := by
      rw [range_succ n, map_app]
      all_goals rfl
    rw [l1, r1]
    all_goals rfl

/-- A fold over List.range whose pieces are empty above m stops at m. -/
theorem fold_range_ext {β : Type} (F : Nat → List β) (m : Nat) (hF : ∀ i, m < i → F i = []) :
    ∀ t : Nat, (List.range (m + 1 + t)).foldl (fun acc i => acc ++ F i) []
      = (List.range (m + 1)).foldl (fun acc i => acc ++ F i) []
  | 0 => rfl
  | t + 1 => by
    show (List.range (m + 1 + t + 1)).foldl (fun acc i => acc ++ F i) [] = _
    rw [range_succ (m + 1 + t), CornerSum.foldl_app]
    show (List.range (m + 1 + t)).foldl (fun acc i => acc ++ F i) [] ++ F (m + 1 + t) = _
    rw [hF (m + 1 + t) (Nat.lt_of_lt_of_le (Nat.lt_succ_self m) (Nat.le_add_right (m + 1) t)), app_nil]
    exact fold_range_ext F m hF t

/-! ## Filtering the corners -/

/-- The piece of corners (d + 1) n with first coordinate i. -/
def piece (d n i : Nat) : List (List Nat) :=
  ((corners d n).filter (fun c => decide (i + sumN c + d + 1 ≤ n))).map (fun c => i :: c)

theorem corners_succ (d n : Nat) :
    corners (d + 1) n = (List.range (n + 1)).foldl (fun acc i => acc ++ piece d n i) [] := rfl

theorem le_of_dec {p : Prop} [Decidable p] (h : decide p = true) : p := of_decide_eq_true h

theorem sum_le_part (i s d m : Nat) (h : i + s + d + 1 ≤ m) : s + d ≤ m := by
  have e : i + s + d + 1 = (s + d) + (i + 1) := by
    rw [Nat.add_assoc i s d, Nat.add_comm i (s + d), Nat.add_assoc]
  rw [e] at h
  exact Nat.le_trans (Nat.le_add_right (s + d) (i + 1)) h

/-- **Filtering corners d n by sum + d <= m (m <= n) gives corners d m.** -/
theorem corners_filt : ∀ (d m n : Nat), m ≤ n →
    (corners d n).filter (fun c => decide (sumN c + d ≤ m)) = corners d m
  | 0, m, _, _ => filt_t (fun c => decide (sumN c + 0 ≤ m)) [] [] (dec_t (Nat.zero_le m))
  | d + 1, m, n, hmn => by
    rw [corners_succ d n, corners_succ d m, filter_fold (piece d n) (fun c => decide (sumN c + (d + 1) ≤ m))]
    show (List.range (n + 1)).foldl (fun acc i => acc ++ (piece d n i).filter (fun c => decide (sumN c + (d + 1) ≤ m))) [] = _
    have hp : ∀ i, (piece d n i).filter (fun c => decide (sumN c + (d + 1) ≤ m)) = piece d m i := by
      intro i
      show (((corners d n).filter (fun c => decide (i + sumN c + d + 1 ≤ n))).map (fun c => i :: c)).filter
          (fun c => decide (sumN c + (d + 1) ≤ m)) = piece d m i
      rw [filter_map_cons]
      have e1 : ((corners d n).filter (fun c => decide (i + sumN c + d + 1 ≤ n))).filter
            (fun c => decide (sumN (i :: c) + (d + 1) ≤ m))
          = ((corners d n).filter (fun c => decide (i + sumN c + d + 1 ≤ n))).filter
            (fun c => decide (i + sumN c + d + 1 ≤ m)) := by
        refine filter_congr _ _ _ (fun c _ => ?_)
        show decide (sumN (i :: c) + (d + 1) ≤ m) = decide (i + sumN c + d + 1 ≤ m)
        rw [CornerMem.sumN_cons]
        all_goals rfl
      rw [e1, filter_filter (fun c => decide (i + sumN c + d + 1 ≤ n)) (fun c => decide (i + sumN c + d + 1 ≤ m))
        (fun c h => dec_t (Nat.le_trans (le_of_dec h) hmn))]
      have e2 : (corners d n).filter (fun c => decide (i + sumN c + d + 1 ≤ m))
          = ((corners d n).filter (fun c => decide (sumN c + d ≤ m))).filter
            (fun c => decide (i + sumN c + d + 1 ≤ m)) :=
        (filter_filter (fun c => decide (sumN c + d ≤ m)) (fun c => decide (i + sumN c + d + 1 ≤ m))
          (fun c h => dec_t (sum_le_part i (sumN c) d m (le_of_dec h))) _).symm
      rw [e2, corners_filt d m n hmn]
      all_goals rfl
    rw [fold_ext _ _ (List.range (n + 1)) [] (fun i _ => hp i)]
    obtain ⟨t, ht⟩ := NegKernel.le_ex hmn
    have e3 : n + 1 = m + 1 + t := by
      rw [ht, Nat.add_assoc, Nat.add_comm t 1, ← Nat.add_assoc]
    rw [e3]
    refine fold_range_ext (piece d m) m (fun i hi => ?_) t
    show ((corners d m).filter (fun c => decide (i + sumN c + d + 1 ≤ m))).map (fun c => i :: c) = []
    rw [filter_nil _ _ (fun c _ => dec_f (fun h => Nat.not_le_of_gt hi
      (Nat.le_trans (Nat.le_trans (Nat.le_add_right i (sumN c)) (Nat.le_trans (Nat.le_add_right _ d)
        (Nat.le_succ _))) h)))]
    all_goals rfl

/-! ## Lengths -/

theorem len_shift {β : Type} (F : Nat → List β) : ∀ (l : List Nat) (a b : List β),
    (l.foldl (fun acc i => acc ++ F i) (a ++ b)).length = a.length + (l.foldl (fun acc i => acc ++ F i) b).length
  | [], a, b => len_app a b
  | i :: l, a, b => by
    show (l.foldl (fun acc i => acc ++ F i) ((a ++ b) ++ F i)).length
      = a.length + (l.foldl (fun acc i => acc ++ F i) (b ++ F i)).length
    rw [app_assoc]
    exact len_shift F l a (b ++ F i)

theorem len_congr {β γ : Type} (F : Nat → List β) (G : Nat → List γ) (h : ∀ i, (F i).length = (G i).length) :
    ∀ (l : List Nat) (a : List β) (b : List γ), a.length = b.length →
      (l.foldl (fun acc i => acc ++ F i) a).length = (l.foldl (fun acc i => acc ++ G i) b).length
  | [], _, _, hab => hab
  | i :: l, a, b, hab => by
    refine len_congr F G h l (a ++ F i) (b ++ G i) ?_
    rw [len_app, len_app, hab, h i]

theorem fold_map_succ {β : Type} (F : Nat → List β) : ∀ (l : List Nat) (a : List β),
    (l.map Nat.succ).foldl (fun acc i => acc ++ F i) a = l.foldl (fun acc i => acc ++ F (i + 1)) a
  | [], _ => rfl
  | i :: l, a => fold_map_succ F l (a ++ F (i + 1))

/-- **There are no corners of positive dimension at n = 0.** -/
theorem corners_succ_zero (d : Nat) : (corners (d + 1) 0).length = 0 := by
  rw [corners_succ d 0]
  show (piece d 0 0).length = 0
  show (((corners d 0).filter (fun c => decide (0 + sumN c + d + 1 ≤ 0))).map (fun c => 0 :: c)).length = 0
  rw [filter_nil _ _ (fun c _ => dec_f (Nat.not_succ_le_zero _))]
  all_goals rfl

theorem iff_shift (i s d n : Nat) : i + 1 + s + d + 1 ≤ n + 1 ↔ i + s + d + 1 ≤ n := by
  have e : i + 1 + s + d + 1 = (i + s + d + 1) + 1 := by
    rw [Nat.add_right_comm i 1 s, Nat.add_right_comm (i + s) 1 d]
  rw [e]
  exact ⟨Nat.le_of_succ_le_succ, Nat.succ_le_succ⟩

theorem iff_zero (s d n : Nat) : 0 + s + d + 1 ≤ n + 1 ↔ s + d ≤ n := by
  rw [Nat.zero_add]
  exact ⟨Nat.le_of_succ_le_succ, Nat.succ_le_succ⟩

/-- **Pascal's rule for the corner count.** -/
theorem corners_pascal (d n : Nat) :
    (corners (d + 1) (n + 1)).length = (corners (d + 1) n).length + (corners d n).length := by
  rw [corners_succ d (n + 1), range_zero_succ (n + 1)]
  show (((List.range (n + 1)).map Nat.succ).foldl (fun acc i => acc ++ piece d (n + 1) i)
    ([] ++ piece d (n + 1) 0)).length = _
  rw [fold_map_succ (piece d (n + 1)) (List.range (n + 1)) ([] ++ piece d (n + 1) 0)]
  have e0 : ([] : List (List Nat)) ++ piece d (n + 1) 0 = piece d (n + 1) 0 ++ [] := (app_nil _).symm
  rw [e0]
  have hs : ((List.range (n + 1)).foldl (fun acc i => acc ++ piece d (n + 1) (i + 1)) (piece d (n + 1) 0 ++ [])).length
      = (piece d (n + 1) 0).length + ((List.range (n + 1)).foldl (fun acc i => acc ++ piece d (n + 1) (i + 1)) []).length :=
    len_shift (fun i => piece d (n + 1) (i + 1)) (List.range (n + 1)) (piece d (n + 1) 0) []
  rw [hs]
  have h0 : (piece d (n + 1) 0).length = (corners d n).length := by
    show (((corners d (n + 1)).filter (fun c => decide (0 + sumN c + d + 1 ≤ n + 1))).map (fun c => 0 :: c)).length
      = _
    rw [len_map, filter_congr (fun c => decide (0 + sumN c + d + 1 ≤ n + 1)) (fun c => decide (sumN c + d ≤ n)) _
        (fun c _ => dec_iff (iff_zero (sumN c) d n)),
      corners_filt d n (n + 1) (Nat.le_succ n)]
  have hi : ∀ i, (piece d (n + 1) (i + 1)).length = (piece d n i).length := by
    intro i
    show (((corners d (n + 1)).filter (fun c => decide (i + 1 + sumN c + d + 1 ≤ n + 1))).map (fun c => (i + 1) :: c)).length
      = (((corners d n).filter (fun c => decide (i + sumN c + d + 1 ≤ n))).map (fun c => i :: c)).length
    rw [len_map, len_map,
      filter_congr (fun c => decide (i + 1 + sumN c + d + 1 ≤ n + 1)) (fun c => decide (i + sumN c + d + 1 ≤ n)) _
        (fun c _ => dec_iff (iff_shift i (sumN c) d n))]
    have e : (corners d n).filter (fun c => decide (i + sumN c + d + 1 ≤ n))
        = ((corners d (n + 1)).filter (fun c => decide (sumN c + d ≤ n))).filter
          (fun c => decide (i + sumN c + d + 1 ≤ n)) := by
      rw [corners_filt d n (n + 1) (Nat.le_succ n)]
    rw [e, filter_filter (fun c => decide (sumN c + d ≤ n)) (fun c => decide (i + sumN c + d + 1 ≤ n))
      (fun c h => dec_t (sum_le_part i (sumN c) d n (le_of_dec h)))]
  have hr : ((List.range (n + 1)).foldl (fun acc i => acc ++ piece d (n + 1) (i + 1)) []).length
      = ((List.range (n + 1)).foldl (fun acc i => acc ++ piece d n i) []).length :=
    len_congr (fun i => piece d (n + 1) (i + 1)) (piece d n) hi (List.range (n + 1)) [] [] rfl
  rw [h0, hr]
  exact Nat.add_comm _ _

/-! ## The count -/

/-- Pascal's triangle: bin d n = C(n, d). -/
def bin : Nat → Nat → Nat
  | 0, _ => 1
  | _ + 1, 0 => 0
  | d + 1, n + 1 => bin (d + 1) n + bin d n

/-- **corners d n has exactly C(n, d) entries.** -/
theorem corners_cnt : ∀ d n : Nat, (corners d n).length = bin d n
  | 0, 0 => rfl
  | 0, _ + 1 => rfl
  | d + 1, 0 => corners_succ_zero d
  | d + 1, n + 1 => by
    rw [corners_pascal d n, corners_cnt (d + 1) n, corners_cnt d n]
    all_goals rfl

end CornerCnt

#print axioms CornerCnt.dec_iff
#print axioms CornerCnt.filter_filter
#print axioms CornerCnt.filter_fold
#print axioms CornerCnt.range_zero_succ
#print axioms CornerCnt.fold_range_ext
#print axioms CornerCnt.corners_filt
#print axioms CornerCnt.corners_pascal
#print axioms CornerCnt.corners_cnt
