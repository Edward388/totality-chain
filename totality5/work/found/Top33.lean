/-
  T193 (topological), part 33. found/Top33 — separated x-data for an
  interchange step: the canonical data, except that when nothing lies
  between the two boxes the outputs of an input-less second box start at
  the end of the first box's bar. These data are good for D, and the first
  box's bar ends strictly left of where the second box's bar begins.

  Lean 4 core only, hand-written proofs (lib_ring for ring identities), no axioms.
-/
import found.Top32

namespace Found

namespace TP

open DetChain LibRing SD

variable {F : OF} {S : Sig}

/-! ## more on the one-layer step -/

section S

variable {f : Nat → F.K} {o : Option F.K} {a d c r : Nat} (hf : Inc f (a + d + r)) (ho : OvOK f o a d r)
include hf ho

theorem hiB_lt_rv : F.lt (hiB f o a d c r) (rvF f a d r) := by
  have blt := bv_lt_rv hf ho
  unfold hiB
  match c with
  | 0 => match d, blt with
    | 0, blt => exact (mid_in blt).2
    | _ + 1, blt => exact blt
  | c + 1 => exact (chain_in blt c).2

theorem bv_le_hiB : le F (bvF f o a d) (hiB f o a d c r) := by
  have blt := bv_lt_rv hf ho
  unfold hiB
  match c with
  | 0 => match d, blt with
    | 0, blt => exact .inl (mid_in blt).1
    | _ + 1, _ => exact .inr rfl
  | c + 1 => exact .inl (chain_in blt c).1

end S

theorem nextF_congr {f f' : Nat → F.K} (h : ∀ p, f p = f' p) (o : Option F.K) (a d c r p : Nat) :
    nextF f o a d c r p = nextF f' o a d c r p := by
  have hb : bvF f o a d = bvF f' o a d := by
    unfold bvF
    match d with
    | 0 => match o with
      | some _ => rfl
      | none => unfold lvF; match a with
        | 0 => rfl
        | a + 1 => exact h a
    | d + 1 => exact h _
  have hr : rvF f a d r = rvF f' a d r := by
    unfold rvF; match r with
    | 0 => rfl
    | _ + 1 => exact h _
  unfold nextF
  rw [hb, hr]
  match Nat.decLt p a with
  | isTrue _ => exact h p
  | isFalse _ =>
    match Nat.decLt p (a + c) with
    | isTrue _ => rfl
    | isFalse _ => exact h _

theorem xv_agree (A : Ob) (D : List (Ly S)) {ov ov' : Nat → Option F.K} :
    (k : Nat) → (∀ j, j < k → ov j = ov' j) → ∀ p, xv A D ov k p = xv A D ov' k p
  | 0, _, _ => rfl
  | k + 1, h, p => by
    have ih := xv_agree A D k (fun j hj => h j (Nat.lt_succ_of_lt hj))
    show (match lget D k with
      | none => xv A D ov k
      | some l => nextF (xv A D ov k) (ov k) l.L.length (S.dom l.g).length (S.cod l.g).length l.R.length) p =
      (match lget D k with
      | none => xv A D ov' k
      | some l => nextF (xv A D ov' k) (ov' k) l.L.length (S.dom l.g).length (S.cod l.g).length l.R.length) p
    match lget D k with
    | none => exact ih p
    | some l => rw [h k (Nat.lt_succ_self k)]; exact nextF_congr ih _ _ _ _ _ p

/-- a single given value at layer s -/
def ovAt (s : Nat) (v : F.K) (j : Nat) : Option F.K :=
  match Nat.decEq j s with
  | isTrue _ => some v
  | isFalse _ => none

theorem ovAt_ne {s j : Nat} {v : F.K} (h : j ≠ s) : ovAt s v j = none := by
  unfold ovAt
  match Nat.decEq j s with
  | isTrue e => exact absurd e h
  | isFalse _ => rfl

theorem ovAt_eq (s : Nat) (v : F.K) : ovAt s v s = some v := by
  unfold ovAt
  match Nat.decEq s s with
  | isTrue _ => rfl
  | isFalse h => exact absurd rfl h

section Cg

variable {f f' : Nat → F.K} (h : ∀ p, f p = f' p)
include h

theorem lvF_congr (a : Nat) : lvF f a = lvF f' a := by
  unfold lvF; match a with
  | 0 => rfl
  | a + 1 => exact h a

theorem rvF_congr (a d r : Nat) : rvF f a d r = rvF f' a d r := by
  unfold rvF; match r with
  | 0 => rfl
  | _ + 1 => exact h _

theorem bvF_congr (o : Option F.K) (a d : Nat) : bvF f o a d = bvF f' o a d := by
  unfold bvF; match d with
  | 0 => match o with
    | some _ => rfl
    | none => exact lvF_congr h a
  | d + 1 => exact h _

theorem loB_congr (o : Option F.K) (a d r : Nat) : loB f o a d r = loB f' o a d r := by
  unfold loB; match d with
  | 0 => rw [bvF_congr h, rvF_congr h]
  | _ + 1 => exact h a

theorem hiB_congr (o : Option F.K) (a d c r : Nat) : hiB f o a d c r = hiB f' o a d c r := by
  cases c with
  | zero =>
    cases d with
    | zero =>
      show mid (bvF f o a 0) (rvF f a 0 r) = mid (bvF f' o a 0) (rvF f' a 0 r)
      rw [bvF_congr h, rvF_congr h]
    | succ d => show bvF f o a (d + 1) = bvF f' o a (d + 1); exact bvF_congr h o a _
  | succ c =>
    show chain (bvF f o a d) (rvF f a d r) c = chain (bvF f' o a d) (rvF f' a d r) c
    rw [bvF_congr h, rvF_congr h]

end Cg

/-! ## separation in numbers -/

theorem ok_none {f : Nat → F.K} {a d r : Nat} : OvOK f none a d r := fun _ _ e => by cases e

/-- with inputs to the second box, the canonical data separate -/
theorem sep_inputs {f : Nat → F.K} {x d1 c1 m d y : Nat} (hf : Inc f (x + d1 + (m + (d + 1) + y))) (o : Option F.K) :
    F.lt (hiB f none x d1 c1 (m + (d + 1) + y)) (loB (nextF f none x d1 c1 (m + (d + 1) + y)) o (x + c1 + m) (d + 1) y) := by
  have hlt := hiB_lt_rv (c := c1) hf ok_none
  have rvE : rvF f x d1 (m + (d + 1) + y) = f (x + d1) := by
    rw [show m + (d + 1) + y = (m + d + y) + 1 by rw [← Nat.add_assoc, Nat.add_right_comm]]; rfl
  rw [rvE] at hlt
  show F.lt _ (nextF f none x d1 c1 (m + (d + 1) + y) (x + c1 + m))
  rw [nextF_R m]
  exact lt_of_lt_of_le F hlt (le_of_mono hf (Nat.le_add_right _ _)
    (Nat.add_lt_add_left (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.succ_pos d)) (Nat.le_add_right _ _)) _))

/-- with something between the boxes, the canonical data separate -/
theorem sep_between {f : Nat → F.K} {x d1 c1 m y : Nat} (hf : Inc f (x + d1 + (m + 1 + 0 + y))) :
    F.lt (hiB f none x d1 c1 (m + 1 + 0 + y)) (loB (nextF f none x d1 c1 (m + 1 + 0 + y)) none (x + c1 + (m + 1)) 0 y) := by
  have hlt := hiB_lt_rv (c := c1) hf ok_none
  have inc1 : Inc (nextF f none x d1 c1 (m + 1 + 0 + y)) (x + c1 + (m + 1) + 0 + y) := by
    have := next_inc (c := c1) hf ok_none
    rw [show x + c1 + (m + 1 + 0 + y) = x + c1 + (m + 1) + 0 + y by rw [ass4]] at this; exact this
  have blt := bv_lt_rv (o := none) inc1 ok_none
  have lv : lvF (nextF f none x d1 c1 (m + 1 + 0 + y)) (x + c1 + (m + 1)) = f (x + d1 + m) := by
    show nextF f none x d1 c1 (m + 1 + 0 + y) (x + c1 + m) = _; exact nextF_R m
  have rvE : rvF f x d1 (m + 1 + 0 + y) = f (x + d1) := by
    rw [show m + 1 + 0 + y = (m + y) + 1 by rw [Nat.add_zero, Nat.add_right_comm]]; rfl
  rw [rvE] at hlt
  have l2 : le F (f (x + d1)) (f (x + d1 + m)) := le_of_mono hf (Nat.le_add_right _ _)
    (Nat.add_lt_add_left (Nat.lt_of_lt_of_le (Nat.lt_succ_self m) (Nat.le_trans (Nat.le_add_right _ 0) (Nat.le_add_right _ _))) _)
  have blt' : F.lt (f (x + d1 + m)) (rvF (nextF f none x d1 c1 (m + 1 + 0 + y)) (x + c1 + (m + 1)) 0 y) := by
    rw [← lv]; exact blt
  have e : bvF (nextF f none x d1 c1 (m + 1 + 0 + y)) none (x + c1 + (m + 1)) 0 = f (x + d1 + m) := lv
  exact F.trans _ _ _ (lt_of_lt_of_le F hlt l2) (by rw [← e]; exact (mid_in blt).1)

/-- with nothing between and no inputs to the second box, the first bar end is an admissible given value and separates -/
theorem sep_given {f : Nat → F.K} {x d1 c1 y : Nat} (hf : Inc f (x + d1 + (0 + 0 + y))) :
    OvOK (nextF f none x d1 c1 (0 + 0 + y)) (some (hiB f none x d1 c1 (0 + 0 + y))) (x + c1 + 0) 0 y ∧
    F.lt (hiB f none x d1 c1 (0 + 0 + y)) (loB (nextF f none x d1 c1 (0 + 0 + y)) (some (hiB f none x d1 c1 (0 + 0 + y))) (x + c1 + 0) 0 y) := by
  have hlt := hiB_lt_rv (c := c1) hf ok_none
  have vr : F.lt (hiB f none x d1 c1 (0 + 0 + y)) (rvF (nextF f none x d1 c1 (0 + 0 + y)) (x + c1 + 0) 0 y) := by
    match y, hf, hlt with
    | 0, _, hlt => exact hlt
    | y' + 1, hf, hlt =>
      show F.lt _ (nextF f none x d1 c1 (0 + 0 + (y' + 1)) (x + c1 + 0 + 0))
      rw [show x + c1 + 0 + 0 = x + c1 + 0 from rfl, nextF_R 0]
      exact hlt
  have lvv : le F (lvF (nextF f none x d1 c1 (0 + 0 + y)) (x + c1 + 0)) (hiB f none x d1 c1 (0 + 0 + y)) := by
    match c1 with
    | c + 1 =>
      show le F (nextF f none x d1 (c + 1) (0 + 0 + y) (x + c)) _
      rw [nextF_O (Nat.lt_succ_self c)]; exact .inr rfl
    | 0 =>
      match x, hf with
      | 0, hf => exact le_trans' (bv_nn hf ok_none) (bv_le_hiB hf ok_none)
      | x' + 1, hf =>
        show le F (nextF f none (x' + 1) d1 0 (0 + 0 + y) x') _
        rw [nextF_L (Nat.lt_succ_self x')]
        exact .inl (lt_of_lt_of_le F (bar_L hf ok_none (Nat.lt_succ_self x')) (bar_lh (c := 0) hf ok_none))
  refine ⟨fun _ v e => by cases e; exact ⟨lvv, vr⟩, ?_⟩
  show F.lt _ (mid _ _)
  exact (mid_in vr).1

/-! ## separated data for an interchange -/

/-- the given value: when nothing lies between the boxes, the second box's outputs start at the first box's bar end -/
def ovI (A : Ob) (D : List (Ly S)) (i : Nat) (M : Ob) : Nat → Option F.K :=
  match M with
  | [] => ovAt (i + 1) (hic A D (fun _ => none) i)
  | _ :: _ => fun _ => none

theorem ovI_ne (A : Ob) (D : List (Ly S)) (i : Nat) (M : Ob) {j : Nat} (h : j ≠ i + 1) : ovI (F := F) A D i M j = none := by
  unfold ovI
  match M with
  | [] => exact ovAt_ne h
  | _ :: _ => rfl

theorem ovI_cases (A : Ob) (D : List (Ly S)) (i : Nat) (M : Ob) :
    (M.length = 0 ∧ ovI (F := F) A D i M (i + 1) = some (hic A D (fun _ => none) i)) ∨
    (∃ m', M.length = m' + 1 ∧ ovI (F := F) A D i M (i + 1) = none) :=
  match M with
  | [] => .inl ⟨rfl, ovAt_eq _ _⟩
  | _ :: M' => .inr ⟨M'.length, rfl, rfl⟩

section I

variable {A B : Ob} (P : List (Ly S)) (X M Y : Ob) (g1 g2 : S.G) (T : List (Ly S))
  (hD : DTy (P ++ ly1 X M Y g1 g2 :: ly2 X M Y g1 g2 :: T) A B)

local notation "DL" => P ++ ly1 X M Y g1 g2 :: ly2 X M Y g1 g2 :: T

theorem xvI (k : Nat) (hk : k ≤ P.length + 1) (p : Nat) :
    xv A DL (ovI (F := F) A DL P.length M) k p = xv A DL (fun _ => none) k p :=
  xv_agree A _ k (fun _ hj => ovI_ne A _ _ M (Nat.ne_of_lt (Nat.lt_of_lt_of_le hj hk))) p

include hD

theorem sep_data : OvAll A DL (ovI (F := F) A DL P.length M) ∧
    F.lt (hic A DL (ovI A DL P.length M) P.length) (loc A DL (ovI A DL P.length M) (P.length + 1)) := by
  have l1 := gL1 P X M Y g1 g2 T
  have l2 := gL2 P X M Y g1 g2 T
  have hN := lenN P X M Y g1 g2 T
  have iN' := iN P X M Y g1 g2 T
  have inc0 : Inc (xv A DL (fun _ => (none : Option F.K)) P.length) (X.length + (S.dom g1).length + (M ++ S.dom g2 ++ Y).length) := by
    have := xv_inc (F := F) (fun _ => none) hD ov_none P.length iN'
    rw [len_in hD l1] at this; exact this
  have ok0 : OvOK (xv A DL (fun _ => (none : Option F.K)) P.length) none X.length (S.dom g1).length (M ++ S.dom g2 ++ Y).length :=
    fun _ _ e => by cases e
  -- the level i + 1 values (with or without the given value: they agree there)
  have fE : ∀ p, xv A DL (ovI A DL P.length M) (P.length + 1) p =
      nextF (xv A DL (fun _ => (none : Option F.K)) P.length) none X.length (S.dom g1).length (S.cod g1).length (M ++ S.dom g2 ++ Y).length p :=
    fun p => by rw [xvI P X M Y g1 g2 T _ (Nat.le_refl _), xv_some A DL _ l1]; rfl
  have inc1 : Inc (nextF (xv A DL (fun _ => (none : Option F.K)) P.length) none X.length (S.dom g1).length (S.cod g1).length
      (M ++ S.dom g2 ++ Y).length) (X.length + (S.cod g1).length + (M ++ S.dom g2 ++ Y).length) := next_inc inc0 ok0
  -- the bar end of the first box
  have hiE : hic A DL (ovI A DL P.length M) P.length =
      hiB (xv A DL (fun _ => (none : Option F.K)) P.length) none X.length (S.dom g1).length (S.cod g1).length (M ++ S.dom g2 ++ Y).length := by
    rw [hic_some A DL _ l1, ovI_ne A _ _ M (Nat.ne_of_lt (Nat.lt_succ_self _))]
    exact hiB_congr (fun p => xvI P X M Y g1 g2 T P.length (Nat.le_succ _) p) _ _ _ _ _
  have hlt := hiB_lt_rv (c := (S.cod g1).length) inc0 ok0
  have hiv : hic A DL (fun _ => (none : Option F.K)) P.length =
      hiB (xv A DL (fun _ => (none : Option F.K)) P.length) none X.length (S.dom g1).length (S.cod g1).length (M ++ S.dom g2 ++ Y).length :=
    hic_some A DL _ l1
  -- the first right wire of the first box
  have rvE : ∀ m, (M ++ S.dom g2 ++ Y).length = m + 1 →
      rvF (xv A DL (fun _ => (none : Option F.K)) P.length) X.length (S.dom g1).length (M ++ S.dom g2 ++ Y).length =
      xv A DL (fun _ => (none : Option F.K)) P.length (X.length + (S.dom g1).length) := fun m e => by
    rw [e]; rfl
  have e1 : (M ++ S.dom g2 ++ Y).length = M.length + (S.dom g2).length + Y.length := len3 _ _ _
  have e2 : (ly2 X M Y g1 g2).L.length = X.length + (S.cod g1).length + M.length := len3 _ _ _
  rw [e1] at inc0 fE hiE hiv
  have hlo : loc A DL (ovI A DL P.length M) (P.length + 1) =
      loB (nextF (xv A DL (fun _ => (none : Option F.K)) P.length) none X.length (S.dom g1).length (S.cod g1).length
        (M.length + (S.dom g2).length + Y.length)) (ovI A DL P.length M (P.length + 1))
        (X.length + (S.cod g1).length + M.length) (S.dom g2).length Y.length := by
    rw [loc_some A DL _ l2, loB_congr fE, e2]; rfl
  refine ⟨fun k l hl => ?_, ?_⟩
  · match Nat.decEq k (P.length + 1) with
    | isFalse hk => exact fun _ v e => by rw [ovI_ne A _ _ M hk] at e; cases e
    | isTrue hk =>
      subst hk
      rw [l2] at hl; cases hl
      intro hd v e
      match ovI_cases (F := F) A DL P.length M with
      | .inr ⟨_, _, hov⟩ => rw [hov] at e; cases e
      | .inl ⟨hM0, hov⟩ =>
        rw [hov] at e; cases e
        have hd' : (S.dom g2).length = 0 := hd
        rw [hd', hM0] at inc0 fE hiv
        have sg := (sep_given (c1 := (S.cod g1).length) inc0).1 rfl _ rfl
        rw [hiv]
        show le F (lvF _ (X ++ S.cod g1 ++ M).length) _ ∧ F.lt _ (rvF _ (X ++ S.cod g1 ++ M).length (S.dom g2).length Y.length)
        rw [lvF_congr fE, rvF_congr fE, hd', len3, hM0]
        exact sg
  · rw [hiE, hlo]
    match hd : (S.dom g2).length with
    | d + 1 =>
      rw [hd] at inc0
      exact sep_inputs inc0 _
    | 0 =>
      rw [hd] at inc0
      match ovI_cases (F := F) A DL P.length M with
      | .inl ⟨hM0, hov⟩ =>
        rw [hM0] at inc0 ⊢
        rw [hd, hM0] at hiv
        have sg := (sep_given (c1 := (S.cod g1).length) inc0).2
        rw [hov, hiv]; exact sg
      | .inr ⟨m', hm, hov⟩ =>
        rw [hm] at inc0 ⊢
        rw [hov]
        exact sep_between (m := m') inc0

end I

end TP

end Found

#print axioms Found.TP.hiB_lt_rv
#print axioms Found.TP.xv_agree
#print axioms Found.TP.sep_given
#print axioms Found.TP.sep_data
#print axioms Found.TP.bv_le_hiB
#print axioms Found.TP.nextF_congr
#print axioms Found.TP.ovAt_ne
#print axioms Found.TP.ovAt_eq
#print axioms Found.TP.lvF_congr
#print axioms Found.TP.rvF_congr
#print axioms Found.TP.bvF_congr
#print axioms Found.TP.loB_congr
#print axioms Found.TP.hiB_congr
#print axioms Found.TP.ok_none
#print axioms Found.TP.sep_inputs
#print axioms Found.TP.sep_between
#print axioms Found.TP.ovI_ne
#print axioms Found.TP.ovI_cases
#print axioms Found.TP.xvI
