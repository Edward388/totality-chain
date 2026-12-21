/-
  lib/acc/AccCntPerm.lean — T46 shared library, P vs NP cell 4 (A3-EW), PCP soundness algebra (P3c, step c3a):
  counting is invariant under bijections. Two duplicate-free lists with the same elements give the same count for
  every test (cnt_same, by erasing one element at a time). So for a map that is injective and maps a duplicate-free
  list onto itself, counting the test composed with the map equals counting the test (cnt_bij). The list of all
  points polysL els k is duplicate-free when els is (dist_polysL). This is the uniformity used for random lines:
  for fixed b and invertible c, the points b + c h are as often good as the points h.
    eraseD, mem_eraseD, mem_eraseD_inv, eraseD_ne, dist_eraseD, cnt_eraseD, cnt_same, cnt_map, mem_map_of, mem_map_inv', dist_map, cnt_bij,
    mem_consA_inv, mem_app_inv, mem_bindA_inv, dist_consA, dist_app, dist_bindA, dist_polysL
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccAxisPoly

namespace LibAccCntPerm
open LibPoly LibAccMajVote LibAccLineFit

section
variable {X : Type} [DecidableEq X]

/-- Remove the first copy of a. -/
def eraseD (a : X) : List X → List X
  | [] => []
  | b :: l => match decEq b a with
    | isTrue _ => l
    | isFalse _ => b :: eraseD a l

theorem mem_eraseD (a x : X) (hx : x ≠ a) : ∀ l : List X, x ∈ l → x ∈ eraseD a l
  | [], h => nomatch h
  | b :: l, h => by
    show x ∈ (match decEq b a with | isTrue _ => l | isFalse _ => b :: eraseD a l)
    cases h with
    | head =>
      cases decEq x a with
      | isTrue e => exact absurd e hx
      | isFalse _ => exact List.Mem.head _
    | tail _ h2 =>
      cases decEq b a with
      | isTrue _ => exact h2
      | isFalse _ => exact List.Mem.tail _ (mem_eraseD a x hx l h2)

theorem mem_eraseD_inv (a x : X) : ∀ l : List X, x ∈ eraseD a l → x ∈ l
  | [], h => nomatch h
  | b :: l, h => by
    revert h
    show x ∈ (match decEq b a with | isTrue _ => l | isFalse _ => b :: eraseD a l) → _
    cases decEq b a with
    | isTrue _ => exact fun h => List.Mem.tail _ h
    | isFalse _ =>
      intro h
      cases h with
      | head => exact List.Mem.head _
      | tail _ h2 => exact List.Mem.tail _ (mem_eraseD_inv a x l h2)

theorem eraseD_ne (a x : X) : ∀ l : List X, Dist l → x ∈ eraseD a l → x ≠ a
  | [], _, h => nomatch h
  | b :: l, ⟨h1, h2⟩, h => by
    revert h
    show x ∈ (match decEq b a with | isTrue _ => l | isFalse _ => b :: eraseD a l) → _
    cases decEq b a with
    | isTrue e => intro h; rw [← e]; exact h1 x h
    | isFalse hb =>
      intro h
      cases h with
      | head => exact hb
      | tail _ h3 => exact eraseD_ne a x l h2 h3

theorem dist_eraseD (a : X) : ∀ l : List X, Dist l → Dist (eraseD a l)
  | [], _ => trivial
  | b :: l, ⟨h1, h2⟩ => by
    show Dist (match decEq b a with | isTrue _ => l | isFalse _ => b :: eraseD a l)
    cases decEq b a with
    | isTrue _ => exact h2
    | isFalse _ => exact ⟨fun y hy => h1 y (mem_eraseD_inv a y l hy), dist_eraseD a l h2⟩

theorem cnt_eraseD (c : X → Bool) (a : X) : ∀ l : List X, a ∈ l →
    cntB c l = (match c a with | true => 1 | false => 0) + cntB c (eraseD a l)
  | [], h => nomatch h
  | b :: l, h => by
    show (match c b with | true => 1 | false => 0) + cntB c l =
      (match c a with | true => 1 | false => 0) + cntB c (match decEq b a with | isTrue _ => l | isFalse _ => b :: eraseD a l)
    cases decEq b a with
    | isTrue e => subst e; rfl
    | isFalse hb =>
      cases h with
      | head => exact absurd rfl hb
      | tail _ h2 =>
        show _ = _ + ((match c b with | true => 1 | false => 0) + cntB c (eraseD a l))
        rw [cnt_eraseD c a l h2]
        generalize (match c b with | true => 1 | false => 0) = u
        generalize (match c a with | true => 1 | false => 0) = v
        generalize cntB c (eraseD a l) = w
        exact Nat.add_left_comm u v w

/-- **Two duplicate-free lists with the same elements give the same count.** -/
theorem cnt_same (c : X → Bool) : ∀ l1 l2 : List X, Dist l1 → Dist l2 →
    (∀ x, x ∈ l1 → x ∈ l2) → (∀ x, x ∈ l2 → x ∈ l1) → cntB c l1 = cntB c l2
  | [], [], _, _, _, _ => rfl
  | [], y :: _, _, _, _, h21 => nomatch h21 y (List.Mem.head _)
  | a :: l1, l2, ⟨h1, hd1⟩, hd2, h12, h21 => by
    rw [cnt_eraseD c a l2 (h12 a (List.Mem.head _))]
    show (match c a with | true => 1 | false => 0) + cntB c l1 = _
    rw [cnt_same c l1 (eraseD a l2) hd1 (dist_eraseD a l2 hd2)
      (fun x hx => mem_eraseD a x (h1 x hx) l2 (h12 x (List.Mem.tail _ hx)))
      (fun x hx => by
        have hm := h21 x (mem_eraseD_inv a x l2 hx)
        cases hm with
        | head => exact absurd rfl (eraseD_ne a a l2 hd2 hx)
        | tail _ h3 => exact h3)]

omit [DecidableEq X] in
theorem cnt_map {Y : Type} (c : Y → Bool) (φ : X → Y) : ∀ l : List X, cntB (fun x => c (φ x)) l = cntB c (l.map φ)
  | [] => rfl
  | x :: l => by
    show (match c (φ x) with | true => 1 | false => 0) + cntB (fun x => c (φ x)) l =
      (match c (φ x) with | true => 1 | false => 0) + cntB c (l.map φ)
    rw [cnt_map c φ l]

omit [DecidableEq X] in
theorem mem_map_of {Y : Type} (φ : X → Y) (x : X) : ∀ l : List X, x ∈ l → φ x ∈ l.map φ
  | [], h => nomatch h
  | _ :: l, h => by
    cases h with
    | head => exact List.Mem.head _
    | tail _ h2 => exact List.Mem.tail _ (mem_map_of φ x l h2)

omit [DecidableEq X] in
theorem mem_map_inv' {Y : Type} (φ : X → Y) (y : Y) : ∀ l : List X, y ∈ l.map φ → ∃ x, x ∈ l ∧ φ x = y
  | [], h => nomatch h
  | x :: l, h => by
    cases h with
    | head => exact ⟨x, List.Mem.head _, rfl⟩
    | tail _ h2 => match mem_map_inv' φ y l h2 with
      | ⟨z, hz, e⟩ => exact ⟨z, List.Mem.tail _ hz, e⟩

omit [DecidableEq X] in
theorem dist_map {Y : Type} (φ : X → Y) (hinj : ∀ x y, φ x = φ y → x = y) : ∀ l : List X, Dist l → Dist (l.map φ)
  | [], _ => trivial
  | a :: l, ⟨h1, h2⟩ => ⟨fun y hy e => match mem_map_inv' φ y l hy with
      | ⟨z, hz, ez⟩ => h1 z hz (hinj z a (by rw [ez]; exact e)), dist_map φ hinj l h2⟩

/-- **Counting through a bijection of a duplicate-free list.** -/
theorem cnt_bij (c : X → Bool) (φ : X → X) (l : List X) (hd : Dist l) (hinj : ∀ x y, φ x = φ y → x = y)
    (hin : ∀ x, x ∈ l → φ x ∈ l) (hon : ∀ y, y ∈ l → ∃ x, x ∈ l ∧ φ x = y) :
    cntB (fun x => c (φ x)) l = cntB c l := by
  rw [cnt_map]
  exact cnt_same c _ l (dist_map φ hinj l hd) hd
    (fun y hy => match mem_map_inv' φ y l hy with | ⟨x, hx, e⟩ => by rw [← e]; exact hin x hx)
    (fun y hy => match hon y hy with | ⟨x, hx, e⟩ => by rw [← e]; exact mem_map_of φ x l hx)

end

section
variable {R : Type}

theorem mem_consA_inv (a : R) (p : List R) : ∀ ps : List (List R), p ∈ consA a ps → ∃ q, p = a :: q ∧ q ∈ ps
  | [], h => nomatch h
  | q :: ps, h => by
    cases h with
    | head => exact ⟨q, rfl, List.Mem.head _⟩
    | tail _ h2 => match mem_consA_inv a p ps h2 with
      | ⟨r, e, hr⟩ => exact ⟨r, e, List.Mem.tail _ hr⟩

theorem mem_app_inv (p : List R) : ∀ l1 l2 : List (List R), p ∈ l1 ++ l2 → p ∈ l1 ∨ p ∈ l2
  | [], _, h => Or.inr h
  | _ :: l1, l2, h => by
    cases h with
    | head => exact Or.inl (List.Mem.head _)
    | tail _ h2 => match mem_app_inv p l1 l2 h2 with
      | Or.inl h3 => exact Or.inl (List.Mem.tail _ h3)
      | Or.inr h3 => exact Or.inr h3

theorem mem_bindA_inv (ps : List (List R)) (p : List R) : ∀ els : List R, p ∈ bindA ps els →
    ∃ b q, p = b :: q ∧ b ∈ els ∧ q ∈ ps
  | [], h => nomatch h
  | a :: els, h => match mem_app_inv p _ _ h with
    | Or.inl h1 => match mem_consA_inv a p ps h1 with
      | ⟨q, e, hq⟩ => ⟨a, q, e, List.Mem.head _, hq⟩
    | Or.inr h1 => match mem_bindA_inv ps p els h1 with
      | ⟨b, q, e, hb, hq⟩ => ⟨b, q, e, List.Mem.tail _ hb, hq⟩

theorem dist_consA (a : R) : ∀ ps : List (List R), Dist ps → Dist (consA a ps)
  | [], _ => trivial
  | _ :: ps, ⟨h1, h2⟩ => ⟨fun y hy e => match mem_consA_inv a y ps hy with
      | ⟨r, er, hr⟩ => h1 r hr (List.cons.inj (er.symm.trans e)).2, dist_consA a ps h2⟩

theorem dist_app : ∀ l1 l2 : List (List R), Dist l1 → Dist l2 → (∀ x, x ∈ l1 → x ∈ l2 → False) → Dist (l1 ++ l2)
  | [], _, _, h2, _ => h2
  | a :: l1, l2, ⟨h1, h1'⟩, h2, hdis => ⟨fun y hy e => match mem_app_inv y l1 l2 hy with
      | Or.inl h3 => h1 y h3 e
      | Or.inr h3 => hdis a (List.Mem.head _) (by rw [← e]; exact h3),
    dist_app l1 l2 h1' h2 (fun x hx hx2 => hdis x (List.Mem.tail _ hx) hx2)⟩

theorem dist_bindA (ps : List (List R)) (hp : Dist ps) : ∀ els : List R, Dist els → Dist (bindA ps els)
  | [], _ => trivial
  | a :: els, ⟨h1, h2⟩ => dist_app _ _ (dist_consA a ps hp) (dist_bindA ps hp els h2) (fun x hx hx2 =>
      match mem_consA_inv a x ps hx, mem_bindA_inv ps x els hx2 with
      | ⟨_, e1, _⟩, ⟨b, _, e2, hb, _⟩ => h1 b hb (List.cons.inj (e2.symm.trans e1)).1)

/-- **The list of all points is duplicate-free.** -/
theorem dist_polysL (els : List R) (hd : Dist els) : ∀ k : Nat, Dist (polysL els k)
  | 0 => by show Dist [([] : List R)]; exact ⟨(fun _ h => nomatch h), trivial⟩
  | k + 1 => dist_bindA (polysL els k) (dist_polysL els hd k) els hd

end

end LibAccCntPerm

#print axioms LibAccCntPerm.mem_eraseD
#print axioms LibAccCntPerm.mem_eraseD_inv
#print axioms LibAccCntPerm.eraseD_ne
#print axioms LibAccCntPerm.dist_eraseD
#print axioms LibAccCntPerm.cnt_eraseD
#print axioms LibAccCntPerm.cnt_same
#print axioms LibAccCntPerm.cnt_map
#print axioms LibAccCntPerm.mem_map_of
#print axioms LibAccCntPerm.mem_map_inv'
#print axioms LibAccCntPerm.dist_map
#print axioms LibAccCntPerm.cnt_bij
#print axioms LibAccCntPerm.mem_consA_inv
#print axioms LibAccCntPerm.mem_app_inv
#print axioms LibAccCntPerm.mem_bindA_inv
#print axioms LibAccCntPerm.dist_consA
#print axioms LibAccCntPerm.dist_app
#print axioms LibAccCntPerm.dist_bindA
#print axioms LibAccCntPerm.dist_polysL
