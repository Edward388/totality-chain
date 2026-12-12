/-
  hodge/P1OctFace.lean — HODGE goal HC-T1c (fourth piece): the face clause of the octahedral triangulation of P^1.
  For every simplex s of octK, every face index i and every u in the face simplex, the lift of the face at u and
  the lift of s at faceIncl i u span the same line. Both points have the same q and m: the affine values are
  barycentric sums (aff_bev), and inserting a zero barycentric coordinate at i is erasing the vertex i (bev_ins,
  face_val). If the face and s are on the same side (both upper or both lower) the lifts coincide; otherwise s is
  lower and the face lies on the equator (checked by rfl), where m = 1 and the lower lift 2·conj(q)·(1, q) is a
  multiple of the upper lift (1, q). Two-vectors with vanishing 2×2 minor make angle 0 (angle2, same2).
    fold_shift, sum_cons, bev, aff_bev, bev_ins, sum_ins, sum_bary, bary_of, face_bev, face_val, m_face, q_face,
    angle2, same2, oct_face
  Lean 4 core plus hodge/P1OctPt.
-/
import hodge.P1OctPt

namespace P1OctFace
open Open.HodgeF LibRat Open.RQ P1Oct P1OctMap P1OctPt TriangPt0 TriangWLPO

/-! ## Sums and barycentric values -/

theorem fold_shift : ∀ (t : List Q) (c : Q), t.foldl addQ c = addQ c (sumQL t)
  | [], c => by
    show c = ratR.add c ratR.zero
    lib_ring
  | x :: t, c => by
    show t.foldl addQ (addQ c x) = addQ c (t.foldl addQ (addQ zeroQ x))
    rw [fold_shift t (addQ c x), fold_shift t (addQ zeroQ x)]
    generalize sumQL t = r
    show ratR.add (ratR.add c x) r = ratR.add c (ratR.add (ratR.add ratR.zero x) r)
    lib_ring

theorem sum_cons (x : Q) (t : List Q) : sumQL (x :: t) = addQ x (sumQL t) := by
  show t.foldl addQ (addQ zeroQ x) = addQ x (sumQL t)
  rw [fold_shift t (addQ zeroQ x)]
  generalize sumQL t = r
  show ratR.add (ratR.add ratR.zero x) r = ratR.add x r
  lib_ring

/-- Σ λ_j v_j. -/
def bev : List Q → List Q → Q
  | [], _ => zeroQ
  | _ :: _, [] => zeroQ
  | a :: as, x :: l => addQ (mulQ x a) (bev as l)

theorem bev_nil_r : ∀ vs : List Q, bev vs [] = zeroQ
  | [] => rfl
  | _ :: _ => rfl

/-- **The affine value is the barycentric sum.** -/
theorem aff_bev (a0 : Q) : ∀ (as t : List Q), as.length = t.length → affQ a0 as t = bev (a0 :: as) (bary t)
  | [], [], _ => by
    show a0 = ratR.add (ratR.mul (ratR.add ratR.one (ratR.neg ratR.zero)) a0) ratR.zero
    lib_ring
  | [], _ :: _, h => Nat.noConfusion h
  | _ :: _, [], h => Nat.noConfusion h
  | a :: as, x :: t, h => by
    show addQ (mulQ x (subQ a a0)) (affQ a0 as t) =
      addQ (mulQ (subQ oneQ (sumQL (x :: t))) a0) (addQ (mulQ x a) (bev as t))
    rw [aff_bev a0 as t (Nat.succ.inj h), sum_cons]
    show addQ (mulQ x (subQ a a0)) (addQ (mulQ (subQ oneQ (sumQL t)) a0) (bev as t)) =
      addQ (mulQ (subQ oneQ (addQ x (sumQL t))) a0) (addQ (mulQ x a) (bev as t))
    generalize sumQL t = r
    generalize bev as t = b
    show ratR.add (ratR.mul x (ratR.add a (ratR.neg a0))) (ratR.add (ratR.mul (ratR.add ratR.one (ratR.neg r)) a0) b) =
      ratR.add (ratR.mul (ratR.add ratR.one (ratR.neg (ratR.add x r))) a0) (ratR.add (ratR.mul x a) b)
    lib_ring

theorem z0 (a r : Q) : addQ (mulQ zeroQ a) r = r := by
  show ratR.add (ratR.mul ratR.zero a) r = r
  lib_ring

theorem z1 (a : Q) : addQ (mulQ zeroQ a) zeroQ = zeroQ := by
  show ratR.add (ratR.mul ratR.zero a) ratR.zero = ratR.zero
  lib_ring

/-- **A zero barycentric coordinate at i is the vertex i erased.** -/
theorem bev_ins : ∀ (vals l : List Q) (i : Nat), bev vals (insertAt l i zeroQ) = bev (eraseAt vals i) l
  | [], _, _ => rfl
  | a :: vs, [], 0 => z0 a (bev vs [])
  | a :: vs, y :: l, 0 => z0 a (bev vs (y :: l))
  | a :: vs, [], _ + 1 => by
    show addQ (mulQ zeroQ a) (bev vs []) = zeroQ
    rw [bev_nil_r]
    exact z1 a
  | a :: vs, x :: l, i + 1 => by
    show addQ (mulQ x a) (bev vs (insertAt l i zeroQ)) = addQ (mulQ x a) (bev (eraseAt vs i) l)
    rw [bev_ins vs l i]

theorem sum_ins : ∀ (l : List Q) (i : Nat), sumQL (insertAt l i zeroQ) = sumQL l
  | [], 0 => by
    show sumQL [zeroQ] = zeroQ
    rw [sum_cons]
    show ratR.add ratR.zero ratR.zero = ratR.zero
    lib_ring
  | y :: l, 0 => by
    show sumQL (zeroQ :: y :: l) = sumQL (y :: l)
    rw [sum_cons zeroQ (y :: l)]
    generalize sumQL (y :: l) = r
    show ratR.add ratR.zero r = r
    lib_ring
  | [], _ + 1 => by
    show sumQL [zeroQ] = zeroQ
    rw [sum_cons]
    show ratR.add ratR.zero ratR.zero = ratR.zero
    lib_ring
  | x :: l, i + 1 => by
    show sumQL (x :: insertAt l i zeroQ) = sumQL (x :: l)
    rw [sum_cons, sum_cons, sum_ins l i]

theorem sum_bary (u : List Q) : sumQL (bary u) = oneQ := by
  show sumQL (subQ oneQ (sumQL u) :: u) = oneQ
  rw [sum_cons]
  generalize sumQL u = r
  show ratR.add (ratR.add ratR.one (ratR.neg r)) r = ratR.one
  lib_ring

theorem sub_of_add (x s : Q) (h : addQ x s = oneQ) : subQ oneQ s = x := by
  rw [← h]
  show ratR.add (ratR.add x s) (ratR.neg s) = x
  lib_ring

theorem bary_of (vals l : List Q) (x : Q) (h : sumQL (x :: l) = oneQ) :
    bev vals (bary (ofBary (x :: l))) = bev vals (x :: l) := by
  show bev vals (subQ oneQ (sumQL l) :: l) = bev vals (x :: l)
  rw [sum_cons] at h
  rw [sub_of_add x (sumQL l) h]

theorem ins_cons : ∀ (l : List Q) (i : Nat) (x : Q), ∃ y r, insertAt l i x = y :: r
  | [], 0, x => ⟨x, [], rfl⟩
  | a :: l, 0, x => ⟨x, a :: l, rfl⟩
  | [], _ + 1, x => ⟨x, [], rfl⟩
  | a :: l, i + 1, x => ⟨a, insertAt l i x, rfl⟩

theorem len_ins : ∀ (l : List Q) (i : Nat) (x : Q), (insertAt l i x).length = l.length + 1
  | [], 0, _ => rfl
  | _ :: _, 0, _ => rfl
  | [], _ + 1, _ => rfl
  | _ :: l, i + 1, x => congrArg Nat.succ (len_ins l i x)

theorem face_bev (vals u : List Q) (i : Nat) :
    bev vals (bary (faceIncl i u)) = bev (eraseAt vals i) (bary u) := by
  have hs : sumQL (insertAt (bary u) i zeroQ) = oneQ := (sum_ins (bary u) i).trans (sum_bary u)
  obtain ⟨y, r, e⟩ := ins_cons (bary u) i zeroQ
  show bev vals (bary (ofBary (insertAt (bary u) i zeroQ))) = bev (eraseAt vals i) (bary u)
  rw [e]
  rw [e] at hs
  rw [bary_of vals r y hs, ← e]
  exact bev_ins vals (bary u) i

theorem len_face (u : List Q) (i : Nat) : (faceIncl i u).length = u.length + 1 := by
  obtain ⟨y, r, e⟩ := ins_cons (bary u) i zeroQ
  have hl := len_ins (bary u) i zeroQ
  show (ofBary (insertAt (bary u) i zeroQ)).length = u.length + 1
  rw [e]
  rw [e] at hl
  exact Nat.succ.inj hl

theorem len_erase {α : Type} : ∀ (l : List α) (i : Nat), i < l.length → (eraseAt l i).length + 1 = l.length
  | [], _, h => (Nat.not_lt_zero _ h).elim
  | _ :: _, 0, _ => rfl
  | _ :: l, i + 1, h => congrArg Nat.succ (len_erase l i (Nat.lt_of_succ_lt_succ h))

theorem len_map {α β : Type} (f : α → β) : ∀ l : List α, (l.map f).length = l.length
  | [] => rfl
  | _ :: l => congrArg Nat.succ (len_map f l)

theorem erase_map {α β : Type} (f : α → β) : ∀ (l : List α) (i : Nat), eraseAt (l.map f) i = (eraseAt l i).map f
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | a :: l, i + 1 => congrArg (List.cons (f a)) (erase_map f l i)

theorem map_map' {α β γ : Type} (f : α → β) (g : β → γ) : ∀ l : List α, (l.map f).map g = l.map (fun x => g (f x))
  | [] => rfl
  | a :: l => congrArg (List.cons (g (f a))) (map_map' f g l)

/-- The affine value of a vertex function on a simplex. -/
def val (f : Nat → Q) (s : Simp) (t : List Q) : Q := affQ (f (nthD s 0 0)) ((dropN 1 s).map f) t

theorem val_bev (f : Nat → Q) (v : Nat) (rest : Simp) (t : List Q) (h : rest.length = t.length) :
    val f (v :: rest) t = bev ((v :: rest).map f) (bary t) :=
  aff_bev (f v) (rest.map f) t ((len_map f rest).trans h)

/-- **The value at the face point is the value on the face.** -/
theorem face_val (f : Nat → Q) (s : Simp) (u : List Q) (i : Nat) (hl : s.length = u.length + 2)
    (hi : i < s.length) : val f s (faceIncl i u) = val f (eraseAt s i) u := by
  cases s with
  | nil => exact Nat.noConfusion hl
  | cons v rest =>
    have h1 : rest.length = (faceIncl i u).length := by rw [len_face]; exact Nat.succ.inj hl
    rw [val_bev f v rest _ h1, face_bev, erase_map]
    have he := len_erase (v :: rest) i hi
    cases hE : eraseAt (v :: rest) i with
    | nil => rw [hE] at he; rw [hl] at he; exact Nat.noConfusion (Nat.succ.inj he)
    | cons w r =>
      rw [hE] at he
      have h2 : r.length = u.length := Nat.succ.inj (Nat.succ.inj (he.trans hl))
      exact (val_bev f w r u h2).symm

theorem affG_fst (a0 : GQ) : ∀ (as : List GQ) (t : List Q), (affG a0 as t).1 = affQ a0.1 (as.map (fun g => g.1)) t
  | [], _ => rfl
  | _ :: _, [] => rfl
  | a :: as, x :: t => by
    show addQ (mulQ x (addQ a.1 (negQ a0.1))) (affG a0 as t).1 =
      addQ (mulQ x (subQ a.1 a0.1)) (affQ a0.1 (as.map (fun g => g.1)) t)
    rw [affG_fst a0 as t]
    rfl

theorem affG_snd (a0 : GQ) : ∀ (as : List GQ) (t : List Q), (affG a0 as t).2 = affQ a0.2 (as.map (fun g => g.2)) t
  | [], _ => rfl
  | _ :: _, [] => rfl
  | a :: as, x :: t => by
    show addQ (mulQ x (addQ a.2 (negQ a0.2))) (affG a0 as t).2 =
      addQ (mulQ x (subQ a.2 a0.2)) (affQ a0.2 (as.map (fun g => g.2)) t)
    rw [affG_snd a0 as t]
    rfl

theorem q1_val (s : Simp) (t : List Q) : (qOf s t).1 = val (fun v => (qv v).1) s t := by
  show (affG (qv (nthD s 0 0)) ((dropN 1 s).map qv) t).1 = _
  rw [affG_fst, map_map']
  rfl

theorem q2_val (s : Simp) (t : List Q) : (qOf s t).2 = val (fun v => (qv v).2) s t := by
  show (affG (qv (nthD s 0 0)) ((dropN 1 s).map qv) t).2 = _
  rw [affG_snd, map_map']
  rfl

theorem m_face (s : Simp) (u : List Q) (i : Nat) (hl : s.length = u.length + 2) (hi : i < s.length) :
    mOf s (faceIncl i u) = mOf (eraseAt s i) u := face_val mv s u i hl hi

theorem q_face (s : Simp) (u : List Q) (i : Nat) (hl : s.length = u.length + 2) (hi : i < s.length) :
    qOf s (faceIncl i u) = qOf (eraseAt s i) u := by
  have e1 : (qOf s (faceIncl i u)).1 = (qOf (eraseAt s i) u).1 := by
    rw [q1_val, q1_val]; exact face_val _ s u i hl hi
  have e2 : (qOf s (faceIncl i u)).2 = (qOf (eraseAt s i) u).2 := by
    rw [q2_val, q2_val]; exact face_val _ s u i hl hi
  show ((qOf s (faceIncl i u)).1, (qOf s (faceIncl i u)).2) = ((qOf (eraseAt s i) u).1, (qOf (eraseAt s i) u).2)
  rw [e1, e2]

/-! ## Two-vectors with vanishing minor -/

theorem gn_swap (x y : GQ) : gnorm2 (gsub x y) = gnorm2 (gsub y x) := by
  obtain ⟨a, b⟩ := x
  obtain ⟨c, d⟩ := y
  show ratR.add (ratR.mul (ratR.add a (ratR.neg c)) (ratR.add a (ratR.neg c)))
      (ratR.mul (ratR.add b (ratR.neg d)) (ratR.add b (ratR.neg d))) =
    ratR.add (ratR.mul (ratR.add c (ratR.neg a)) (ratR.add c (ratR.neg a)))
      (ratR.mul (ratR.add d (ratR.neg b)) (ratR.add d (ratR.neg b)))
  lib_ring

theorem gn_nn (a : GQ) : ratPos.nn (gnorm2 a) := ratPos.nn_add _ _ (ratPos.nn_sq _) (ratPos.nn_sq _)

theorem zsum : addQ (addQ (addQ (addQ zeroQ zeroQ) zeroQ) zeroQ) zeroQ = zeroQ := by
  show ratR.add (ratR.add (ratR.add (ratR.add ratR.zero ratR.zero) ratR.zero) ratR.zero) ratR.zero = ratR.zero
  lib_ring

theorem angle2 (a b c d : GQ) (e : Q) (h : gsub (gmul a d) (gmul b c) = gzero) : AngleLeN [a, b] [c, d] e := by
  show leQ (addQ (addQ (addQ (addQ zeroQ (gnorm2 (gsub (gmul a c) (gmul a c))))
      (gnorm2 (gsub (gmul a d) (gmul b c)))) (gnorm2 (gsub (gmul b c) (gmul a d))))
      (gnorm2 (gsub (gmul b d) (gmul b d))))
    (mulQ (mulQ e e) (mulQ (addQ (addQ zeroQ (gnorm2 a)) (gnorm2 b)) (addQ (addQ zeroQ (gnorm2 c)) (gnorm2 d))))
  rw [gsub_self (gmul a c), gsub_self (gmul b d), gn_swap (gmul b c) (gmul a d), h, gnorm2_zero, zsum]
  exact le_zero_of_nn (ratPos.nn_mul _ _ (ratPos.nn_sq e) (ratPos.nn_mul _ _
    (ratPos.nn_add _ _ (ratPos.nn_add _ _ ratPos.nn_zero (gn_nn a)) (gn_nn b))
    (ratPos.nn_add _ _ (ratPos.nn_add _ _ ratPos.nn_zero (gn_nn c)) (gn_nn d))))

theorem same2 (a b c d : GQ) (h : gsub (gmul a d) (gmul b c) = gzero) :
    SameLine ([a, b].map cst) ([c, d].map cst) := fun _ _ => ⟨0, fun _ _ => angle2 a b c d _ h⟩

theorem gcomm (x y : GQ) : gsub (gmul x y) (gmul y x) = gzero := by
  obtain ⟨a, b⟩ := x
  obtain ⟨c, d⟩ := y
  have h1 : addQ (subQ (mulQ a c) (mulQ b d)) (negQ (subQ (mulQ c a) (mulQ d b))) = zeroQ := by
    show ratR.add (ratR.add (ratR.mul a c) (ratR.neg (ratR.mul b d)))
      (ratR.neg (ratR.add (ratR.mul c a) (ratR.neg (ratR.mul d b)))) = ratR.zero
    lib_ring
  have h2 : addQ (addQ (mulQ a d) (mulQ b c)) (negQ (addQ (mulQ c b) (mulQ d a))) = zeroQ := by
    show ratR.add (ratR.add (ratR.mul a d) (ratR.mul b c)) (ratR.neg (ratR.add (ratR.mul c b) (ratR.mul d a))) =
      ratR.zero
    lib_ring
  show (addQ (subQ (mulQ a c) (mulQ b d)) (negQ (subQ (mulQ c a) (mulQ d b))),
    addQ (addQ (mulQ a d) (mulQ b c)) (negQ (addQ (mulQ c b) (mulQ d a)))) = (zeroQ, zeroQ)
  rw [h1, h2]

/-- On the equator the lower lift is a multiple of the upper one. -/
theorem equator (p p' : Q) :
    gsub (gmul (oneQ, zeroQ) (subQ (addQ (addQ (gnorm2 (p, p')) (gnorm2 (p, p'))) (addQ oneQ oneQ)) (addQ oneQ oneQ),
      zeroQ)) (gmul (p, p') (gscale (addQ oneQ oneQ) (gconj (p, p')))) = gzero := by
  have h1 : addQ (subQ (mulQ oneQ (subQ (addQ (addQ (gnorm2 (p, p')) (gnorm2 (p, p'))) (addQ oneQ oneQ))
      (addQ oneQ oneQ))) (mulQ zeroQ zeroQ))
      (negQ (subQ (mulQ p (mulQ (addQ oneQ oneQ) p)) (mulQ p' (mulQ (addQ oneQ oneQ) (negQ p'))))) = zeroQ := by
    show ratR.add (ratR.add (ratR.mul ratR.one (ratR.add (ratR.add (ratR.add (ratR.add (ratR.mul p p) (ratR.mul p' p'))
        (ratR.add (ratR.mul p p) (ratR.mul p' p'))) (ratR.add ratR.one ratR.one))
        (ratR.neg (ratR.add ratR.one ratR.one)))) (ratR.neg (ratR.mul ratR.zero ratR.zero)))
      (ratR.neg (ratR.add (ratR.mul p (ratR.mul (ratR.add ratR.one ratR.one) p))
        (ratR.neg (ratR.mul p' (ratR.mul (ratR.add ratR.one ratR.one) (ratR.neg p')))))) = ratR.zero
    lib_ring
  have h2 : addQ (addQ (mulQ oneQ zeroQ) (mulQ zeroQ (subQ (addQ (addQ (gnorm2 (p, p')) (gnorm2 (p, p')))
      (addQ oneQ oneQ)) (addQ oneQ oneQ))))
      (negQ (addQ (mulQ p (mulQ (addQ oneQ oneQ) (negQ p'))) (mulQ p' (mulQ (addQ oneQ oneQ) p)))) = zeroQ := by
    show ratR.add (ratR.add (ratR.mul ratR.one ratR.zero) (ratR.mul ratR.zero
        (ratR.add (ratR.add (ratR.add (ratR.add (ratR.mul p p) (ratR.mul p' p'))
        (ratR.add (ratR.mul p p) (ratR.mul p' p'))) (ratR.add ratR.one ratR.one))
        (ratR.neg (ratR.add ratR.one ratR.one)))))
      (ratR.neg (ratR.add (ratR.mul p (ratR.mul (ratR.add ratR.one ratR.one) (ratR.neg p')))
        (ratR.mul p' (ratR.mul (ratR.add ratR.one ratR.one) p)))) = ratR.zero
    lib_ring
  show (_, _) = (zeroQ, zeroQ)
  exact congr (congrArg Prod.mk h1) h2

/-! ## The face clause -/

theorem south_mem : ∀ s : Simp, south s = false → ∀ v, v ∈ s → Nat.beq v 5 = false
  | [], _, _, h => nomatch h
  | w :: s, h, v, hv => by
    have h' : (Nat.beq w 5 || south s) = false := h
    cases hw : Nat.beq w 5 with
    | true => rw [hw] at h'; exact Bool.noConfusion h'
    | false =>
      rw [hw] at h'
      cases hv with
      | head => exact hw
      | tail _ m => exact south_mem s h' v m

theorem south_of_mem : ∀ s : Simp, ∀ v, v ∈ s → Nat.beq v 5 = true → south s = true
  | [], _, h, _ => nomatch h
  | w :: s, v, hv, h5 => by
    show (Nat.beq w 5 || south s) = true
    cases hv with
    | head => rw [h5]; rfl
    | tail _ m =>
      cases Nat.beq w 5 with
      | true => rfl
      | false => exact south_of_mem s v m h5

theorem mem_erase {α : Type} : ∀ (l : List α) (i : Nat) (v : α), v ∈ eraseAt l i → v ∈ l
  | [], _, _, h => h
  | _ :: _, 0, _, h => List.Mem.tail _ h
  | a :: l, i + 1, v, h => by
    cases h with
    | head => exact List.Mem.head _
    | tail _ m => exact List.Mem.tail _ (mem_erase l i v m)

theorem ex_of : ∀ s : Simp, south s = true → ∃ v, v ∈ s ∧ Nat.beq v 5 = true
  | [], h => Bool.noConfusion h
  | w :: s, h => by
    cases hw : Nat.beq w 5 with
    | true => exact ⟨w, List.Mem.head _, hw⟩
    | false =>
      have h' : (Nat.beq w 5 || south s) = true := h
      rw [hw] at h'
      obtain ⟨v, hv, h5⟩ := ex_of s h'
      exact ⟨v, List.Mem.tail _ hv, h5⟩

theorem south_erase (s : Simp) (i : Nat) (h : south (eraseAt s i) = true) : south s = true := by
  obtain ⟨v, hv, h5⟩ := ex_of _ h
  exact south_of_mem s v (mem_erase s i v hv) h5

/-- In a lower simplex every vertex is the south pole or on the equator. -/
theorem chkS : octK.all (fun s => !south s || s.all (fun v => Nat.beq v 5 || Nat.blt v 4)) = true := rfl

theorem mv_eq : ∀ v : Nat, Nat.blt v 4 = true → mv v = oneQ
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl
  | _ + 4, h => (Nat.not_succ_le_self 4 (Nat.le_trans (Nat.le_add_left 5 _) (Nat.le_of_ble_eq_true h))).elim

theorem bev_ones : ∀ (vals l : List Q), (∀ x, x ∈ vals → x = oneQ) → vals.length = l.length → bev vals l = sumQL l
  | [], [], _, _ => rfl
  | [], _ :: _, _, h => Nat.noConfusion h
  | _ :: _, [], _, h => Nat.noConfusion h
  | a :: vs, x :: l, h1, h => by
    show addQ (mulQ x a) (bev vs l) = sumQL (x :: l)
    rw [h1 a (List.Mem.head _), bev_ones vs l (fun y hy => h1 y (List.Mem.tail _ hy)) (Nat.succ.inj h), sum_cons]
    generalize sumQL l = r
    show ratR.add (ratR.mul x ratR.one) r = ratR.add x r
    lib_ring

theorem mem_map_ex {α β : Type} (f : α → β) : ∀ (l : List α) (y : β), y ∈ l.map f → ∃ x, x ∈ l ∧ y = f x
  | [], _, h => nomatch h
  | a :: l, y, h => by
    cases h with
    | head => exact ⟨a, List.Mem.head _, rfl⟩
    | tail _ m =>
      obtain ⟨x, hx, e⟩ := mem_map_ex f l y m
      exact ⟨x, List.Mem.tail _ hx, e⟩

/-- **The face clause of the octahedral triangulation.** -/
theorem oct_face (s : Simp) (hs : s ∈ octK) (h2 : 2 ≤ s.length) (i : Nat) (hi : i < s.length) (u : List Q)
    (hu : InSimplex ((octSig s).d - 1) u) :
    SameLine ((octSig (eraseAt s i)).map u) ((octSig s).map (faceIncl i u)) := by
  have hl : s.length = u.length + 2 := by
    cases s with
    | nil => exact (Nat.not_succ_le_zero 1 h2).elim
    | cons a s' =>
      cases s' with
      | nil => exact (Nat.not_succ_le_self 1 h2).elim
      | cons b r => exact congrArg (fun k => k + 2) hu.1.symm
  have hm := m_face s u i hl hi
  have hq := q_face s u i hl hi
  show SameLine (sigMap (eraseAt s i) u) (sigMap s (faceIncl i u))
  unfold sigMap
  rw [hm, hq]
  cases hF : south (eraseAt s i) with
  | true =>
    rw [south_erase s i hF]
    refine same2 _ _ _ _ ?_
    exact gcomm _ _
  | false =>
    cases hS : south s with
    | false =>
      refine same2 _ _ _ _ ?_
      exact gcomm _ _
    | true =>
      -- the face lies on the equator: m = 1
      have hall0 := mem_of_all (fun s => !south s || s.all (fun v => Nat.beq v 5 || Nat.blt v 4)) chkS hs
      rw [hS] at hall0
      have hall : s.all (fun v => Nat.beq v 5 || Nat.blt v 4) = true := hall0
      have h4 : ∀ v, v ∈ eraseAt s i → Nat.blt v 4 = true := fun v hv => by
        have hv5 := south_mem _ hF v hv
        have hb := mem_of_all _ hall (mem_erase s i v hv)
        rw [hv5] at hb
        exact hb
      have he := len_erase s i hi
      have m1 : mOf (eraseAt s i) u = oneQ := by
        cases hE : eraseAt s i with
        | nil => rw [hE] at he; rw [hl] at he; exact Nat.noConfusion (Nat.succ.inj he)
        | cons w r =>
          rw [hE] at he h4
          have hr : r.length = u.length := Nat.succ.inj (Nat.succ.inj (he.trans hl))
          show val mv (w :: r) u = oneQ
          rw [val_bev mv w r u hr, bev_ones _ _ (fun y hy => by
              obtain ⟨v, hv, e⟩ := mem_map_ex mv (w :: r) y hy
              rw [e]; exact mv_eq v (h4 v hv))
            (by show (r.map mv).length + 1 = u.length + 1; rw [len_map, hr]), sum_bary]
      rw [m1]
      generalize qOf (eraseAt s i) u = q
      obtain ⟨p, p'⟩ := q
      refine same2 _ _ _ _ ?_
      exact equator p p'

end P1OctFace

#print axioms P1OctFace.fold_shift
#print axioms P1OctFace.sum_cons
#print axioms P1OctFace.aff_bev
#print axioms P1OctFace.bev_ins
#print axioms P1OctFace.sum_ins
#print axioms P1OctFace.sum_bary
#print axioms P1OctFace.bary_of
#print axioms P1OctFace.face_bev
#print axioms P1OctFace.face_val
#print axioms P1OctFace.m_face
#print axioms P1OctFace.q_face
#print axioms P1OctFace.angle2
#print axioms P1OctFace.same2
#print axioms P1OctFace.gcomm
#print axioms P1OctFace.equator
#print axioms P1OctFace.ex_of
#print axioms P1OctFace.south_erase
#print axioms P1OctFace.chkS
#print axioms P1OctFace.bev_ones
#print axioms P1OctFace.oct_face
