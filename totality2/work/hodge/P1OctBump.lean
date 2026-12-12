/-
  hodge/P1OctBump.lean — HODGE goal HC-T1c-d (first piece): the coordinate bump t + h e_b of the fixed statements
  (stmt/hodgef/Simplex.bump, a map over List.range) is the structural list setAdd t b h, and the affine values of
  the octahedral maps move exactly linearly under it:
      affQ a₀ as (t + h e_b) = affQ a₀ as t + h (as_b − a₀)     (b < |t|),
  hence q(t + h e_b) = q(t) + h dq_b and m(t + h e_b) = m(t) + h dm_b on every simplex (q_bump, m_bump).
    loop_acc, range_succ, map_app, nthD_app_lt, nthD_app_eq, nthD_range, len_range, list_ext, setAdd, bump_eq,
    aff_set, q_bump, m_bump
  Lean 4 core plus hodge/P1OctFace.
-/
import hodge.P1OctFace

namespace P1OctBump
open Open.HodgeF LibRat Open.RQ P1Oct P1OctMap P1OctPt P1OctFace TriangPt0

theorem app_assoc {α : Type} : ∀ (a b c : List α), a ++ (b ++ c) = (a ++ b) ++ c
  | [], _, _ => rfl
  | x :: a, b, c => congrArg (List.cons x) (app_assoc a b c)

theorem loop_acc : ∀ (n : Nat) (acc : List Nat), List.range.loop n acc = List.range.loop n [] ++ acc
  | 0, _ => rfl
  | n + 1, acc => by
    show List.range.loop n (n :: acc) = List.range.loop n [n] ++ acc
    rw [loop_acc n (n :: acc), loop_acc n [n]]
    exact app_assoc (List.range.loop n []) [n] acc

theorem range_succ (n : Nat) : List.range (n + 1) = List.range n ++ [n] := loop_acc n [n]

theorem map_app {α β : Type} (f : α → β) : ∀ (a b : List α), (a ++ b).map f = a.map f ++ b.map f
  | [], _ => rfl
  | x :: a, b => congrArg (List.cons (f x)) (map_app f a b)

theorem len_app {α : Type} : ∀ (a b : List α), (a ++ b).length = a.length + b.length
  | [], b => (Nat.zero_add _).symm
  | _ :: a, b => by
    show (a ++ b).length + 1 = (a.length + 1) + b.length
    rw [len_app a b, Nat.add_right_comm]

theorem nthD_app_lt {α : Type} : ∀ (a b : List α) (i : Nat) (d : α), i < a.length → nthD (a ++ b) i d = nthD a i d
  | [], _, _, _, h => (Nat.not_lt_zero _ h).elim
  | _ :: _, _, 0, _, _ => rfl
  | _ :: a, b, i + 1, d, h => nthD_app_lt a b i d (Nat.lt_of_succ_lt_succ h)

theorem nthD_app_eq {α : Type} : ∀ (a : List α) (x d : α), nthD (a ++ [x]) a.length d = x
  | [], _, _ => rfl
  | _ :: a, x, d => nthD_app_eq a x d

theorem len_range : ∀ n : Nat, (List.range n).length = n
  | 0 => rfl
  | n + 1 => by
    rw [range_succ, len_app, len_range n]
    try rfl

theorem nthD_app_eq' {α : Type} (a : List α) (x d : α) (k : Nat) (hk : k = a.length) : nthD (a ++ [x]) k d = x := by
  rw [hk]
  exact nthD_app_eq a x d

theorem len_map' {α β : Type} (f : α → β) : ∀ l : List α, (l.map f).length = l.length
  | [] => rfl
  | _ :: l => congrArg Nat.succ (len_map' f l)

theorem nthD_range {β : Type} (f : Nat → β) (d : β) : ∀ (n i : Nat), i < n → nthD ((List.range n).map f) i d = f i
  | 0, _, h => (Nat.not_lt_zero _ h).elim
  | n + 1, i, h => by
    rw [range_succ, map_app]
    cases Nat.lt_or_ge i n with
    | inl hl =>
      rw [nthD_app_lt _ _ i d (by rw [len_map', len_range]; exact hl)]
      exact nthD_range f d n i hl
    | inr hge =>
      have e : i = n := Nat.le_antisymm (Nat.le_of_lt_succ h) hge
      rw [e]
      exact nthD_app_eq' _ (f n) d n (by rw [len_map', len_range])

/-- Lists with the same length and the same entries are equal. -/
theorem list_ext {α : Type} (d : α) : ∀ (a b : List α), a.length = b.length → (∀ i, i < a.length → nthD a i d = nthD b i d) → a = b
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => Nat.noConfusion h
  | _ :: _, [], h, _ => Nat.noConfusion h
  | x :: a, y :: b, h, he => by
    have h0 : x = y := he 0 (Nat.succ_pos _)
    rw [h0, list_ext d a b (Nat.succ.inj h) (fun i hi => he (i + 1) (Nat.succ_lt_succ hi))]

/-- t + h e_b, structurally. -/
def setAdd : List Q → Nat → Q → List Q
  | [], _, _ => []
  | x :: t, 0, h => addQ x h :: t
  | x :: t, b + 1, h => x :: setAdd t b h

theorem len_set : ∀ (t : List Q) (b : Nat) (h : Q), (setAdd t b h).length = t.length
  | [], _, _ => rfl
  | _ :: _, 0, _ => rfl
  | _ :: t, b + 1, h => congrArg Nat.succ (len_set t b h)

theorem nthD_set : ∀ (t : List Q) (b : Nat) (h : Q) (i : Nat), i < t.length →
    nthD (setAdd t b h) i zeroQ = (if i = b then addQ (nthD t i zeroQ) h else nthD t i zeroQ)
  | [], _, _, _, hi => (Nat.not_lt_zero _ hi).elim
  | _ :: _, 0, _, 0, _ => (ite_eq_left rfl).symm
  | _ :: _, 0, _, i + 1, _ => (ite_eq_right (fun e => Nat.noConfusion e)).symm
  | _ :: _, b + 1, _, 0, _ => (ite_eq_right (fun e => Nat.noConfusion e)).symm
  | _ :: t, b + 1, h, i + 1, hi => by
    show nthD (setAdd t b h) i zeroQ = (if i + 1 = b + 1 then addQ (nthD t i zeroQ) h else nthD t i zeroQ)
    rw [nthD_set t b h i (Nat.lt_of_succ_lt_succ hi)]
    cases Nat.decEq i b with
    | isTrue e => rw [ite_eq_left e, ite_eq_left (congrArg Nat.succ e)]
    | isFalse e => rw [ite_eq_right e, ite_eq_right (fun e' => e (Nat.succ.inj e'))]

/-- **bump is setAdd.** -/
theorem bump_eq (t : List Q) (b : Nat) (h : Q) : bump t b h = setAdd t b h := by
  apply list_ext zeroQ
  · show ((List.range t.length).map _).length = (setAdd t b h).length
    rw [len_map', len_range, len_set]
  · intro i hi
    have hi' : i < t.length := by
      have e : (bump t b h).length = t.length := by
        show ((List.range t.length).map _).length = t.length
        rw [len_map', len_range]
      rw [e] at hi
      exact hi
    show nthD ((List.range t.length).map
      (fun i => if i = b then addQ (nthD t i zeroQ) h else nthD t i zeroQ)) i zeroQ = _
    rw [nthD_range _ zeroQ t.length i hi', nthD_set t b h i hi']

theorem ra (x a a0 h r : Q) : addQ (mulQ (addQ x h) (subQ a a0)) r =
    addQ (addQ (mulQ x (subQ a a0)) r) (mulQ h (subQ a a0)) := by
  show ratR.add (ratR.mul (ratR.add x h) (ratR.add a (ratR.neg a0))) r =
    ratR.add (ratR.add (ratR.mul x (ratR.add a (ratR.neg a0))) r) (ratR.mul h (ratR.add a (ratR.neg a0)))
  lib_ring

theorem rb (x c r s : Q) (e : r = addQ s c) : addQ x r = addQ (addQ x s) c := by
  rw [e]
  show ratR.add x (ratR.add s c) = ratR.add (ratR.add x s) c
  lib_ring

/-- **The affine value moves linearly.** -/
theorem aff_set (a0 : Q) : ∀ (as t : List Q) (b : Nat) (h : Q), b < t.length → as.length = t.length →
    affQ a0 as (setAdd t b h) = addQ (affQ a0 as t) (mulQ h (subQ (nthD as b zeroQ) a0))
  | [], [], _, _, hb, _ => (Nat.not_lt_zero _ hb).elim
  | [], _ :: _, _, _, _, hl => Nat.noConfusion hl
  | _ :: _, [], _, _, hb, _ => (Nat.not_lt_zero _ hb).elim
  | a :: as, x :: t, 0, h, _, _ => ra x a a0 h (affQ a0 as t)
  | a :: as, x :: t, b + 1, h, hb, hl => by
    show addQ (mulQ x (subQ a a0)) (affQ a0 as (setAdd t b h)) =
      addQ (addQ (mulQ x (subQ a a0)) (affQ a0 as t)) (mulQ h (subQ (nthD as b zeroQ) a0))
    exact rb _ _ _ _ (aff_set a0 as t b h (Nat.lt_of_succ_lt_succ hb) (Nat.succ.inj hl))

theorem nthD_map0 (f : Nat → Q) : ∀ (l : List Nat) (b : Nat), b < l.length → nthD (l.map f) b zeroQ = f (nthD l b 0)
  | [], _, h => (Nat.not_lt_zero _ h).elim
  | _ :: _, 0, _ => rfl
  | _ :: l, b + 1, h => nthD_map0 f l b (Nat.lt_of_succ_lt_succ h)

/-- **m(t + h e_b) = m(t) + h dm_b.** -/
theorem m_bump (s : Simp) (t : List Q) (b : Nat) (h : Q) (hb : b < t.length) (hl : (dropN 1 s).length = t.length) :
    mOf s (bump t b h) = addQ (mOf s t) (mulQ h (dm s b)) := by
  rw [bump_eq]
  cases s with
  | nil =>
    have h0 : t.length = 0 := hl.symm
    rw [h0] at hb
    exact (Nat.not_lt_zero _ hb).elim
  | cons v rest =>
    have hr : rest.length = t.length := hl
    have hb' : b < rest.length := by rw [hr]; exact hb
    have hl' : (rest.map mv).length = t.length := (len_map' mv rest).trans hl
    show affQ (mv v) (rest.map mv) (setAdd t b h) = addQ (affQ (mv v) (rest.map mv) t)
      (mulQ h (subQ (mv (nthD rest b 0)) (mv v)))
    rw [aff_set (mv v) (rest.map mv) t b h hb hl', nthD_map0 mv rest b hb']
    try rfl

theorem gq (x y : GQ) (e1 : x.1 = y.1) (e2 : x.2 = y.2) : x = y := by
  show (x.1, x.2) = (y.1, y.2)
  rw [e1, e2]

/-- **q(t + h e_b) = q(t) + h dq_b.** -/
theorem q_bump (s : Simp) (t : List Q) (b : Nat) (h : Q) (hb : b < t.length) (hl : (dropN 1 s).length = t.length) :
    qOf s (bump t b h) = gadd (qOf s t) (gscale h (dq s b)) := by
  rw [bump_eq]
  cases s with
  | nil =>
    have h0 : t.length = 0 := hl.symm
    rw [h0] at hb
    exact (Nat.not_lt_zero _ hb).elim
  | cons v rest =>
    have hr : rest.length = t.length := hl
    have hb' : b < rest.length := by rw [hr]; exact hb
    have l1 : (rest.map (fun v => (qv v).1)).length = t.length := (len_map' _ rest).trans hl
    have l2 : (rest.map (fun v => (qv v).2)).length = t.length := (len_map' _ rest).trans hl
    apply gq
    · show (qOf (v :: rest) (setAdd t b h)).1 = addQ (qOf (v :: rest) t).1 (mulQ h (dq (v :: rest) b).1)
      rw [q1_val, q1_val]
      show affQ (qv v).1 (rest.map (fun v => (qv v).1)) (setAdd t b h) =
        addQ (affQ (qv v).1 (rest.map (fun v => (qv v).1)) t) (mulQ h (addQ (qv (nthD rest b 0)).1 (negQ (qv v).1)))
      rw [aff_set _ _ t b h hb l1, nthD_map0 _ rest b hb']
      try rfl
    · show (qOf (v :: rest) (setAdd t b h)).2 = addQ (qOf (v :: rest) t).2 (mulQ h (dq (v :: rest) b).2)
      rw [q2_val, q2_val]
      show affQ (qv v).2 (rest.map (fun v => (qv v).2)) (setAdd t b h) =
        addQ (affQ (qv v).2 (rest.map (fun v => (qv v).2)) t) (mulQ h (addQ (qv (nthD rest b 0)).2 (negQ (qv v).2)))
      rw [aff_set _ _ t b h hb l2, nthD_map0 _ rest b hb']
      try rfl

end P1OctBump

#print axioms P1OctBump.app_assoc
#print axioms P1OctBump.loop_acc
#print axioms P1OctBump.range_succ
#print axioms P1OctBump.map_app
#print axioms P1OctBump.nthD_range
#print axioms P1OctBump.list_ext
#print axioms P1OctBump.nthD_set
#print axioms P1OctBump.bump_eq
#print axioms P1OctBump.aff_set
#print axioms P1OctBump.m_bump
#print axioms P1OctBump.gq
#print axioms P1OctBump.q_bump
