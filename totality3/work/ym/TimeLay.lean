/-
  ym/TimeLay — T45, CL1-b3, step 4b, route 3, step 3-4c: the place of every block of links in the integral of ym/Unroll.
  The integrand Rt n of the trace of n + 1 steps lives on D n + S links.  The step k (k ≤ n) goes from the slice j to the slice j + 1
  (cyclically) with k + j = n.
    dec       every configuration of the inner links is made of n + 1 blocks of time links and n slices
    pos_t     the time links of the slice j start at j M
    pos_x     the slice j starts at (n + 1) M + (n − j) S
    lay_val   **the integrand at any unit configuration is the product over the steps k of the value of F_k at its three blocks**
  Lean 4 core only, no axioms.
-/
import ym.Unroll

namespace TimeLay

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.RatORing HaarGenP HaarGenI SphPos IntPos LinkOut SlabInt SliceKer Unroll
open TwistBox (inc)

theorem as : ∀ a b d : Cf, (a ++ b) ++ d = a ++ (b ++ d)
  | [], _, _ => rfl
  | σ :: a, b, d => congrArg (List.cons σ) (as a b d)

def Us (L : List Cf) : Prop := ∀ x, x ∈ L → UC x

theorem us_cons {x : Cf} {L : List Cf} (hx : UC x) (h : Us L) : Us (x :: L) := fun y hy => by
  cases hy with
  | head => exact hx
  | tail _ h' => exact h y h'

theorem dec (M S : Nat) : ∀ (n : Nat) (w : Cf), w.length = D M S n → UC w →
    ∃ ts xs : List Cf, ts.length = xs.length + 1 ∧ xs.length = n ∧ Bk M ts ∧ Bk S xs ∧ Us ts ∧ Us xs ∧ w = wc ts xs
  | 0, w, h, u => ⟨[w], [], rfl, rfl, bk_cons h (bk_nil M), bk_nil S, us_cons u (fun _ h => nomatch h), (fun _ h => nomatch h), rfl⟩
  | n + 1, w, h, u => by
    obtain ⟨a, z, e1, ha, hz, ua, uz⟩ := split (M + D M S n) S w h u
    obtain ⟨t, v, e2, ht, hv, ut, uv⟩ := split M (D M S n) a ha ua
    obtain ⟨ts, xs, l1, l2, b1, b2, u1, u2, e3⟩ := dec M S n v hv uv
    refine ⟨t :: ts, z :: xs, congrArg Nat.succ l1, congrArg Nat.succ l2, bk_cons ht b1, bk_cons hz b2, us_cons ut u1, us_cons uz u2, ?_⟩
    rw [e1, e2, e3]
    exact as t (wc ts xs) z

theorem d_eq (M S : Nat) : ∀ n, D M S n = (n + 1) * M + n * S
  | 0 => by
    show M = (0 + 1) * M + 0 * S
    lib_nat
  | n + 1 => by
    show M + D M S n + S = (n + 1 + 1) * M + (n + 1) * S
    rw [d_eq M S n]
    lib_nat

theorem pos_t (M : Nat) : ∀ (xs ts : List Cf) (x : Cf) (j i : Nat), ts.length = xs.length + 1 → Bk M ts → j ≤ xs.length → i < M →
    gt (wc ts xs ++ x) (j * M + i) = gt (nb ts j) i
  | [], [], _, _, _, h, _, _, _ => Nat.noConfusion h
  | _ :: _, [], _, _, _, h, _, _, _ => Nat.noConfusion h
  | [], t :: _, x, 0, i, _, ht, _, hi => by
    rw [Nat.zero_mul, Nat.zero_add]
    exact gt_lo t x i (by rw [ht t (List.Mem.head _)]; exact hi)
  | [], _ :: _, _, j + 1, _, _, _, hj, _ => absurd hj (Nat.not_succ_le_zero j)
  | z :: xs, t :: ts, x, 0, i, _, ht, _, hi => by
    show gt ((t ++ (wc ts xs ++ z)) ++ x) (0 * M + i) = gt t i
    rw [Nat.zero_mul, Nat.zero_add, as]
    exact gt_lo t _ i (by rw [ht t (List.Mem.head _)]; exact hi)
  | z :: xs, t :: ts, x, j + 1, i, h, ht, hj, hi => by
    show gt ((t ++ (wc ts xs ++ z)) ++ x) ((j + 1) * M + i) = gt (nb ts j) i
    have q := gt_hi t (wc ts xs ++ (z ++ x)) (j * M + i)
    rw [ht t (List.Mem.head _)] at q
    rw [as, as, show (j + 1) * M + i = M + (j * M + i) by lib_nat, q]
    exact pos_t M xs ts (z ++ x) j i (Nat.succ.inj h) (fun a ha => ht a (List.Mem.tail _ ha)) (Nat.le_of_succ_le_succ hj) hi

theorem pos_x (M S : Nat) : ∀ (xs ts : List Cf) (x : Cf) (j e i : Nat), ts.length = xs.length + 1 → Bk M ts → Bk S xs → x.length = S → j + e = xs.length → i < S →
    gt (wc ts xs ++ x) ((xs.length + 1) * M + e * S + i) = gt (nb (x :: xs) j) i
  | [], [], _, _, _, _, h, _, _, _, _, _ => Nat.noConfusion h
  | _ :: _, [], _, _, _, _, h, _, _, _, _, _ => Nat.noConfusion h
  | [], t :: _, x, 0, 0, i, _, ht, _, _, _, _ => by
    have q := gt_hi t x i
    rw [ht t (List.Mem.head _)] at q
    show gt (t ++ x) ((0 + 1) * M + 0 * S + i) = gt x i
    rw [show (0 + 1) * M + 0 * S + i = M + i by lib_nat]
    exact q
  | [], _ :: _, _, 0, e + 1, _, _, _, _, _, he, _ => Nat.noConfusion he
  | [], _ :: _, _, j + 1, e, _, _, _, _, _, he, _ => by
    rw [show j + 1 + e = (j + e) + 1 by lib_nat] at he
    exact Nat.noConfusion he
  | z :: xs, t :: ts, x, 0, e, i, h, ht, hs, _, he, _ => by
    have l := wc_len M S (z :: xs) (t :: ts) h ht hs
    have q := gt_hi (wc (t :: ts) (z :: xs)) x i
    rw [l, d_eq] at q
    rw [Nat.zero_add] at he
    rw [he]
    exact q
  | z :: xs, t :: ts, x, j + 1, e, i, h, ht, hs, hx, he, hi => by
    have ht' : Bk M ts := fun a ha => ht a (List.Mem.tail _ ha)
    have hs' : Bk S xs := fun a ha => hs a (List.Mem.tail _ ha)
    have hz := hs z (List.Mem.head _)
    have he' : j + e = xs.length := by
      rw [show j + 1 + e = (j + e) + 1 by lib_nat] at he
      exact Nat.succ.inj he
    have q := gt_hi t ((wc ts xs ++ z) ++ x) ((xs.length + 1) * M + e * S + i)
    rw [ht t (List.Mem.head _)] at q
    show gt ((t ++ (wc ts xs ++ z)) ++ x) ((xs.length + 1 + 1) * M + e * S + i) = gt (nb (z :: xs) j) i
    have lt : (xs.length + 1) * M + e * S + i < (wc ts xs ++ z).length := by
      rw [LinkSign.len_app, wc_len M S xs ts (Nat.succ.inj h) ht' hs', hz, d_eq]
      have a : e ≤ xs.length := by
        rw [← he']
        exact Nat.le_add_left e j
      have b : e * S ≤ xs.length * S := Nat.mul_le_mul a (Nat.le_refl S)
      exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi _) (Nat.add_le_add_right (Nat.add_le_add_left b _) S)
    rw [as, show (xs.length + 1 + 1) * M + e * S + i = M + ((xs.length + 1) * M + e * S + i) by lib_nat, q, gt_lo _ x _ lt]
    exact pos_x M S xs ts z j e i (Nat.succ.inj h) ht' hs' hz he' hi

/-! ## the steps -/

def pr (a : Nat → Q) : Nat → Q
  | 0 => ratR.one
  | n + 1 => ratR.mul (pr a n) (a n)

theorem pr_val (F : Nat → MP) (a : Nat → Q) : ∀ (xs ts : List Cf) (x y : Cf), ts.length = xs.length + 1 →
    (∀ k j, k + j = xs.length → evC SU2.N (F k) (cat [nb ts j, nb (x :: xs) j, nb (xs ++ [y]) j]) = a k) → PR F xs.length ts xs x y = pr a (xs.length + 1)
  | [], [], _, _, h, _ => Nat.noConfusion h
  | _ :: _, [], _, _, h, _ => Nat.noConfusion h
  | [], t :: _, x, y, _, ha => by
    show evC SU2.N (F 0) (cat [t, x, y]) = ratR.mul ratR.one (a 0)
    rw [← ha 0 0 rfl]
    exact (ratR.one_mul _).symm
  | z :: xs, t :: ts, x, y, h, ha => by
    show ratR.mul (PR F xs.length ts xs z y) (evC SU2.N (F (xs.length + 1)) (cat [t, x, z])) = ratR.mul (pr a (xs.length + 1)) (a (xs.length + 1))
    rw [pr_val F a xs ts z y (Nat.succ.inj h) (fun k j e => ha k (j + 1) (congrArg Nat.succ e)), ← ha (xs.length + 1) 0 rfl]
    rfl

theorem nb_lo (y : Cf) : ∀ (xs : List Cf) (j : Nat), j < xs.length → nb (xs ++ [y]) j = nb xs j
  | [], j, h => absurd h (Nat.not_lt_zero j)
  | _ :: _, 0, _ => rfl
  | _ :: xs, j + 1, h => nb_lo y xs j (Nat.lt_of_succ_lt_succ h)

theorem nb_end (y : Cf) : ∀ xs : List Cf, nb (xs ++ [y]) xs.length = y
  | [] => rfl
  | _ :: xs => nb_end y xs

/-- the slice after j, cyclically -/
theorem nb_inc (x : Cf) (xs : List Cf) (j : Nat) (hj : j ≤ xs.length) : nb (xs ++ [x]) j = nb (x :: xs) (inc (xs.length + 1) j) := by
  unfold inc
  cases Nat.lt_or_ge j xs.length with
  | inl g =>
    rw [if_neg (fun e => by
      have e' : j = xs.length := Nat.succ.inj e
      rw [e'] at g
      exact Nat.lt_irrefl _ g)]
    exact nb_lo x xs j g
  | inr g =>
    have e : j = xs.length := Nat.le_antisymm hj g
    rw [if_pos (congrArg Nat.succ e), e]
    exact nb_end x xs

theorem nb_in : ∀ (L : List Cf) (j : Nat), j < L.length → nb L j ∈ L
  | [], j, h => absurd h (Nat.not_lt_zero j)
  | _ :: _, 0, _ => List.Mem.head _
  | _ :: L, j + 1, h => List.Mem.tail _ (nb_in L j (Nat.lt_of_succ_lt_succ h))

/-- **the integrand of the trace as a product over the steps** -/
theorem lay_val (M S : Nat) (F : Nat → MP) (n : Nat) (c : Cf) (hc : c.length = D M S n + S) (uc : UC c) (a : Nat → Q)
    (h : ∀ k j, k + j = n → ∀ t x y : Cf, t.length = M → x.length = S → y.length = S → UC t → UC x → UC y →
      (∀ i, i < M → gt t i = gt c (j * M + i)) → (∀ i, i < S → gt x i = gt c ((n + 1) * M + k * S + i)) →
      (∀ e, inc (n + 1) j + e = n → ∀ i, i < S → gt y i = gt c ((n + 1) * M + e * S + i)) → evC SU2.N (F k) (cat [t, x, y]) = a k) :
    evC SU2.N (Rt M S F n) c = pr a (n + 1) := by
  obtain ⟨w, x, e1, hw, hx, uw, ux⟩ := split (D M S n) S c hc uc
  obtain ⟨ts, xs, l1, l2, b1, b2, u1, u2, e2⟩ := dec M S n w hw uw
  subst l2
  rw [e1, rt_val M S F xs.length w x hw hx, e2, rq_val M S F xs ts x x l1 b1 b2 hx hx]
  refine pr_val F a xs ts x x l1 (fun k j e => ?_)
  have hj : j ≤ xs.length := by
    rw [← e]
    exact Nat.le_add_left j k
  have hj' : j < (x :: xs).length := Nat.lt_succ_of_le hj
  have hi : inc (xs.length + 1) j < (x :: xs).length := TwistBox.inc_lt _ _ (Nat.lt_succ_of_le hj)
  have jt : j < ts.length := by
    rw [l1]
    exact Nat.lt_succ_of_le hj
  have bx := bk_cons hx b2
  have vx := us_cons ux u2
  rw [nb_inc x xs j hj]
  refine h k j e _ _ _ (b1 _ (nb_in ts j jt)) (bx _ (nb_in _ j hj')) (bx _ (nb_in _ _ hi)) (u1 _ (nb_in ts j jt)) (vx _ (nb_in _ j hj')) (vx _ (nb_in _ _ hi)) ?_ ?_ ?_
  · intro i hi
    rw [e1, e2]
    exact (pos_t M xs ts x j i l1 b1 hj hi).symm
  · intro i hi
    rw [e1, e2]
    exact (pos_x M S xs ts x j k i l1 b1 b2 hx (by rw [← e]; exact Nat.add_comm j k) hi).symm
  · intro e' he' i hi
    rw [e1, e2]
    exact (pos_x M S xs ts x _ e' i l1 b1 b2 hx he' hi).symm

end TimeLay

#print axioms TimeLay.dec
#print axioms TimeLay.pos_t
#print axioms TimeLay.pos_x
#print axioms TimeLay.pr_val
#print axioms TimeLay.lay_val
