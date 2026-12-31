/-
  T153 ((infinity,1)-categories), part 32. found/IC32 — the opposite
  simplicial set X^op (reverse the order of every [n]: i |-> n - i), its
  faces d_i = d_(n+1-i), and: X quasi-category => X^op quasi-category
  (an inner horn at k becomes an inner horn at n+2-k).

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.IC31

namespace Found

namespace IC

open Simp

universe w

/-! ## arithmetic of reversal -/

theorem le_split' {x N : Nat} (h : x ≤ N) : ∃ d, x + d = N := by
  induction h with
  | refl => exact ⟨0, rfl⟩
  | step _ ih => match ih with | ⟨d, e⟩ => exact ⟨d + 1, congrArg Nat.succ e⟩

theorem sub_of_add : ∀ {a b c : Nat}, a + b = c → c - a = b
  | 0, b, _, e => by rw [← e, Nat.zero_add]; rfl
  | a + 1, b, c, e => match c, e with
    | 0, e => Nat.noConfusion ((Nat.succ_add a b).symm.trans e)
    | c + 1, e => by
      show (c + 1) - (a + 1) = b
      rw [Nat.succ_sub_succ]
      exact sub_of_add (Nat.succ.inj ((Nat.succ_add a b).symm.trans e))

theorem sub_sub' {x N : Nat} (h : x ≤ N) : N - (N - x) = x :=
  match le_split' h with
  | ⟨d, e⟩ => by
    rw [sub_of_add e]
    exact sub_of_add ((Nat.add_comm d x).trans e)

theorem sub_le' {x N : Nat} (h : x ≤ N) : N - x ≤ N :=
  match le_split' h with
  | ⟨d, e⟩ => by rw [sub_of_add e, ← e]; exact Nat.le_add_left d x

theorem sub_anti {x y N : Nat} (hxy : x ≤ y) (hy : y ≤ N) : N - y ≤ N - x :=
  match le_split' hxy, le_split' hy with
  | ⟨t, e1⟩, ⟨d, e2⟩ => by
    have e3 : x + (t + d) = N := by rw [← Nat.add_assoc, e1, e2]
    rw [sub_of_add e2, sub_of_add e3]
    exact Nat.le_add_left d t

theorem le_of_add_le_add_r' {a b : Nat} : ∀ c, a + c ≤ b + c → a ≤ b
  | 0, h => h
  | c + 1, h => le_of_add_le_add_r' c (Nat.le_of_succ_le_succ h)

/-- reversing a face: (n+1) - sk i (n - j) = sk (n+1-i) j -/
theorem rev_face {n i j : Nat} (hi : i ≤ n + 1) (hj : j ≤ n) : (n + 1) - sk i (n - j) = sk (n + 1 - i) j :=
  match le_split' hj, le_split' hi with
  | ⟨d, ed⟩, ⟨c, ec⟩ => by
    have hnj : n - j = d := sub_of_add ed
    have hc : n + 1 - i = c := sub_of_add ec
    rw [hnj, hc]
    match Nat.lt_or_ge d i with
    | .inl h =>
      -- d < i, so c ≤ j
      rw [sk_lt h]
      have e1 : d + (j + 1) = n + 1 := by rw [← Nat.add_assoc, Nat.add_comm d j, ed]
      rw [sub_of_add e1]
      have hcj : c ≤ j := le_of_add_le_add_r' i (by
        rw [Nat.add_comm c i, ec, ← ed, Nat.add_comm j d, Nat.add_comm j i]
        exact Nat.le_trans (Nat.le_of_eq (Nat.succ_add d j).symm) (Nat.add_le_add_right (Nat.succ_le_of_lt h) j))
      rw [sk_ge hcj]
    | .inr h =>
      -- i ≤ d, so j < c
      rw [sk_ge h]
      have e1 : (d + 1) + j = n + 1 := by rw [Nat.succ_add, Nat.add_comm d j, ed]
      rw [sub_of_add e1]
      have hjc : j < c := Nat.lt_of_succ_le (le_of_add_le_add_r' i (by
        rw [Nat.add_comm c i, ec, ← ed, Nat.succ_add, Nat.add_comm j d]
        exact Nat.succ_le_succ (Nat.le_trans (Nat.le_of_eq (Nat.add_comm j i)) (Nat.add_le_add_right h j))))
      rw [sk_lt hjc]

/-! ## the opposite simplicial set -/

/-- the reversed map: i |-> n - g (m - i) -/
def opD {m n : Nat} (g : DHom m n) : DHom m n :=
  ⟨fun i => n - g.f (m - i),
    fun i hi => sub_anti (dmono g (sub_anti (Nat.le_succ i) (Nat.succ_le_of_lt hi)) (sub_le' (Nat.le_of_lt hi)))
      (g.bound _ (sub_le' (Nat.le_of_lt hi))),
    fun _ hi => sub_le' (g.bound _ (sub_le' hi))⟩

theorem opD_comp {a b c : Nat} (f : DHom a b) (g : DHom b c) :
    ∀ i, i ≤ a → (opD (dComp f g)).f i = (dComp (opD f) (opD g)).f i := fun i hi => by
  show c - g.f (f.f (a - i)) = c - g.f (b - (b - f.f (a - i)))
  rw [sub_sub' (f.bound _ (sub_le' hi))]

theorem opD_id (n : Nat) : ∀ i, i ≤ n → (opD (dId n)).f i = i := fun _ hi => sub_sub' hi

theorem opD_resp {m n : Nat} {f g : DHom m n} (h : ∀ i, i ≤ m → f.f i = g.f i) :
    ∀ i, i ≤ m → (opD f).f i = (opD g).f i := fun i hi => by
  show n - f.f (m - i) = n - g.f (m - i)
  rw [h _ (sub_le' hi)]

/-- X^op -/
def Op (X : SSet.{w}) : SSet.{w} where
  obj := X.obj
  map g x := X.map (opD g) x
  map_eqv {_ _} g {_ _} h := X.map_eqv (opD g) h
  map_resp {_ _ _ _} x h := X.map_resp (f := opD _) (g := opD _) x (opD_resp h)
  map_id a x := (X.obj a).trans (X.map_resp (f := opD (Delta.id a)) (g := Delta.id a) x (opD_id a)) (X.map_id a x)
  map_comp f g x := (X.obj _).trans (X.map_resp (f := opD (Delta.comp f g)) (g := Delta.comp (opD f) (opD g)) x
    (opD_comp f g)) (X.map_comp (opD f) (opD g) x)

theorem dd_op (X : SSet.{w}) {n : Nat} {i : Nat} (hi : i ≤ n + 1) (x : (X.obj (n + 1 : Nat)).car) :
    (X.obj (n : Nat)).eqv (dd (Op X) i x) (dd X (n + 1 - i) x) :=
  X.map_resp (f := opD (face n i)) (g := face n (n + 1 - i)) x (fun _ hj => rev_face hi hj)

/-- X quasi-category => X^op quasi-category -/
theorem op_quasi {X : SSet.{w}} (hQ : Quasi X) : Quasi (Op X) := by
  intro n k hk0 hk h
  have mm : ∀ i, i ≤ n + 2 → n + 2 - (n + 2 - i) = i := fun i hi => sub_sub' hi
  have hkle : k ≤ n + 2 := Nat.le_of_lt hk
  have hc0 : 0 < n + 2 - k := by
    obtain ⟨d, ed⟩ := le_split' hkle
    rw [sub_of_add ed]
    cases d with
    | zero => exact absurd (Nat.lt_of_lt_of_le hk (Nat.le_of_eq ed.symm)) (Nat.lt_irrefl _)
    | succ d => exact Nat.succ_pos d
  have hc : n + 2 - k < n + 2 := by
    obtain ⟨d, ed⟩ := le_split' hkle
    rw [sub_of_add ed, ← ed]
    exact Nat.lt_add_of_pos_left hk0
  have inj : ∀ i, i ≤ n + 2 → n + 2 - i = n + 2 - k → i = k := fun i hi e =>
    (mm i hi).symm.trans ((congrArg (fun t => n + 2 - t) e).trans (mm k hkle))
  let h' : Horn X n (n + 2 - k) := ⟨fun i => h.x (n + 2 - i), fun i j hij hj hi hj1 => by
    obtain ⟨b, eb⟩ := le_split' (Nat.le_trans hij hj)
    obtain ⟨a, ea⟩ := le_split' hj
    have e1 : n + 2 - (j + 1) = a := sub_of_add (by rw [Nat.succ_add, ea])
    have e2 : n + 2 - i = b + 1 := sub_of_add (by rw [Nat.add_succ, eb])
    have e3 : n + 1 - a = j := sub_of_add ((Nat.add_comm a j).trans ea)
    have e4 : n + 1 - b = i := sub_of_add ((Nat.add_comm b i).trans eb)
    have hab : a ≤ b := le_of_add_le_add_r' j (by
      rw [Nat.add_comm a j, ea, ← eb, Nat.add_comm i b]
      exact Nat.add_le_add_left hij b)
    have hb : b ≤ n + 1 := by rw [← eb]; exact Nat.le_add_left b i
    have ha : a ≠ k := fun e => hj1 (by rw [← e, ← e1, mm (j + 1) (Nat.succ_le_succ hj)])
    have hb1 : b + 1 ≠ k := fun e => hi (by
      rw [← e, ← e2, mm i (Nat.le_trans (Nat.le_trans hij hj) (Nat.le_succ _))])
    have cpt := h.compat a b hab hb ha hb1
    have d1 := dd_op X (Nat.le_trans hab hb) (h.x (b + 1))
    have d2 := dd_op X hb (h.x a)
    rw [e3] at d1
    rw [e4] at d2
    show (X.obj n).eqv (dd X i (h.x (n + 2 - (j + 1)))) (dd X j (h.x (n + 2 - i)))
    rw [e1, e2]
    exact (X.obj n).trans ((X.obj n).symm d2) ((X.obj n).trans ((X.obj n).symm cpt) d1)⟩
  obtain ⟨σ, hσ⟩ := hQ n (n + 2 - k) hc0 hc h'
  refine ⟨σ, fun i hi hik => ?_⟩
  have hne : n + 2 - i ≠ n + 2 - k := fun e => hik (inj i hi e)
  have f1 := hσ (n + 2 - i) (sub_le' hi) hne
  have f2 : (X.obj (n + 1 : Nat)).eqv (dd X (n + 2 - i) σ) (h.x i) := by
    have e := mm i hi
    show (X.obj (n + 1 : Nat)).eqv (dd X (n + 2 - i) σ) (h.x i)
    rw [← e]
    rw [mm (n + 2 - i) (sub_le' hi)]
    exact f1
  exact (X.obj _).trans (dd_op X (n := n + 1) hi σ) f2

end IC

end Found

#print axioms Found.IC.rev_face
#print axioms Found.IC.Op
#print axioms Found.IC.dd_op
#print axioms Found.IC.op_quasi
#print axioms Found.IC.le_split'
#print axioms Found.IC.sub_of_add
#print axioms Found.IC.sub_sub'
#print axioms Found.IC.sub_le'
#print axioms Found.IC.sub_anti
#print axioms Found.IC.le_of_add_le_add_r'
#print axioms Found.IC.opD_comp
#print axioms Found.IC.opD_id
#print axioms Found.IC.opD_resp
