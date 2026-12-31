/-
  Line dependence logic ↔ ESO, part 8. found/DepE8 — ESO → D, second
  direction: if φ₂ holds then the relation "a_o = b_o at a tuple whose block
  z̄_o is ū" (for an occurrence o of the variable) makes the prefix over the
  matrix true (phi2_elim); it is well defined by the dependence atoms
  =(z̄_o, a_o), =(z̄_o, b_o) and the consistency clause, read at tuples whose
  blocks are chosen to be the occurrence's arguments.

  Lean 4 core only, hand-written proofs, no axioms (classical point K).
-/
import found.DepE7

namespace Found

namespace DE

open CP

variable {D : Type} (d0 : D) (I : Nat → List D → Prop)

theorem len_args' (u : List D) : (is : List Nat) → len (args d0 u is) = len is
  | [] => rfl
  | _ :: is => congrArg (· + 1) (len_args' u is)

theorem len_args_range (x : List D) (b m : Nat) : len (args d0 x (range' b m)) = m := by
  rw [len_args', len_range']

theorem beqN_f {a b : Nat} (h : a ≠ b) : beqN a b = false := by
  cases e : beqN a b with
  | false => rfl
  | true => exact absurd (beqN_t a b e) h

def setAt (l0 : Nat → List D) (o' : Nat) (v : List D) : Nat → List D := fun o => cond (beqN o o') v (l0 o)

theorem setAt_eq (l0 : Nat → List D) (o' : Nat) (v : List D) : setAt l0 o' v o' = v := by
  unfold setAt; rw [beqN_self]; rfl

theorem setAt_ne (l0 : Nat → List D) {o o' : Nat} (v : List D) (h : o ≠ o') : setAt l0 o' v o = l0 o := by
  unfold setAt; rw [beqN_f h]; rfl

/-- reading block o of u ++ z₀ ++ … ++ g -/
theorem blockArgs (n : Nat) (M : NF) (u : List D) (hu : len u = n) (l : Nat → List D)
    (hl : ∀ o, o < qO M → len (l o) = len (isO M o)) (g : List D) (o : Nat) (ho : o < qO M) :
    args d0 (u ++ zcat (fun o => padC d0 (l o) (AO M)) (qO M) ++ g) (zb n M o) = l o := by
  have hA : len (isO M o) ≤ AO M := amax_ge (occ M) o ho
  apply args_range_eq d0 _ _ _ _ (hl o ho)
  intro j hj
  have lz := len_zcat (fun o => padC d0 (l o) (AO M)) (AO M) (fun o => len_padC d0 _ _) (qO M)
  have pos : n + o * AO M + j < len (u ++ zcat (fun o => padC d0 (l o) (AO M)) (qO M)) := by
    rw [len_app, hu, lz, Nat.add_assoc]
    apply Nat.add_lt_add_left
    have h2 : (o + 1) * AO M ≤ qO M * AO M := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt ho)
    rw [Nat.succ_mul] at h2
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.lt_of_lt_of_le hj hA) _) h2
  rw [get_app_l d0 _ g _ pos, ← hu, Nat.add_assoc, get_app_r]
  have := get_zcat d0 (fun o => padC d0 (l o) (AO M)) (AO M) (fun o => len_padC d0 _ _) (qO M) [] o j ho
    (Nat.lt_of_lt_of_le hj hA)
  rw [app_nil'] at this
  rw [this]
  exact get_padC d0 (l o) (AO M) j (by rw [hl o ho]; exact hj) (Nat.lt_of_lt_of_le hj hA)

/-- ESO → D, second direction -/
theorem phi2_elim (K : Classical') (p : List Bool) (M : NF) (hq : QF M) (hs : ScN M (lenB p))
    (h : DTrue d0 I (phi2 (lenB p) M p)) : ∃ J : SVal D, QP p [] (fun v => semN d0 I J v M) := by
  let n := lenB p
  match prefix_elim d0 I _ p (fun u => u = []) 0 h (fun u hu => by rw [hu]; rfl) with
  | ⟨T', hT', lenT', prop⟩ =>
    have lenT : ∀ u, T' u → len u = n := fun u hu => by rw [lenT' u hu, Nat.zero_add]
    match exN_elim d0 I _ (2 * qO M) _ ((allN_ok d0 I _ _ T').1 hT') with
    | ⟨G, _, hbody⟩ =>
      let Tf : Team D := img (dupT T' (qO M * AO M)) G
      have hdeps := (ts_depsD d0 I n M Tf (qO M)).1 hbody.1
      have hflat : ∀ x, Tf x → semN d0 I (fun _ _ => True) x (flatF n M) :=
        (flat d0 I K (fun _ _ => True) (flatF n M) (nos_flat n M hq) Tf).1 hbody.2
      let J : SVal D := fun i ū => ∃ x, Tf x ∧ ∃ o, o < qO M ∧ iO M o = i ∧ args d0 x (zb n M o) = ū ∧
        get d0 x (aL n M o) = get d0 x (bL n M o)
      refine ⟨J, prop _ (fun u hu => ?_) [] rfl⟩
      -- the tuple whose blocks are the arguments of the occurrences, possibly one block changed
      have lu := lenT u hu
      have isLt : ∀ o, o < qO M → AllLt (isO M o) n := fun o ho => occ_sc M n hq hs o ho
      let mk : (Nat → List D) → List D := fun l => u ++ zcat (fun o => padC d0 (l o) (AO M)) (qO M)
      have mkT : ∀ l, Tf (mk l ++ G (mk l)) := fun l =>
        ⟨mk l, ⟨u, _, hu, by rw [len_zcat _ (AO M) (fun o => len_padC d0 _ _)], rfl⟩, rfl⟩
      have isArgs : ∀ l g o, o < qO M → args d0 (mk l ++ g) (isO M o) = args d0 u (isO M o) := fun l g o ho => by
        show args d0 (u ++ _ ++ g) _ = _
        rw [app_assoc'']; exact args_loc d0 u _ _ (by rw [lu]; exact isLt o ho)
      let l0 : Nat → List D := fun o => args d0 u (isO M o)
      have hl0 : ∀ o, o < qO M → len (l0 o) = len (isO M o) := fun o _ => len_args' d0 u _
      let xs := mk l0 ++ G (mk l0)
      have zs : ∀ o, o < qO M → args d0 xs (zb n M o) = args d0 u (isO M o) := fun o ho =>
        blockArgs d0 n M u lu l0 hl0 _ o ho
      have fl := hflat xs (mkT l0)
      -- no escape at xs
      have hrep : semN d0 I (fun _ _ => True) xs (rep (BO n M) M 0).1 := fl.2.elim
        (fun hesc => match (sem_bigOrN d0 I _ xs _ _).1 hesc with
          | ⟨o, ho, hne⟩ => absurd (by rw [zs o ho, isArgs l0 _ o ho])
              ((sem_neqTup d0 I K _ xs _ _ (by unfold zb; rw [len_range'])).1 hne))
        id
      refine (loc_qf d0 I J u (zcat (fun o => padC d0 (l0 o) (AO M)) (qO M) ++ G (mk l0)) M hq (by rw [lu]; exact hs)).1 ?_
      rw [← app_assoc'']
      refine (rep_ok d0 I J (fun _ _ => True) xs (BO n M) M hq 0 (fun j hj => ?_)).1 hrep
      rw [Nat.zero_add]
      show get d0 xs (aL n M j) = get d0 xs (bL n M j) ↔ J (iO M j) (args d0 xs (isO M j))
      rw [isArgs l0 _ j hj]
      constructor
      · intro heq
        exact ⟨xs, mkT l0, j, hj, rfl, zs j hj, heq⟩
      · intro ⟨x, hx, o', ho', ei, ea, eqx⟩
        have lenU : len (args d0 u (isO M j)) = len (isO M o') := by
          rw [← ea]; unfold zb; exact len_args_range d0 x _ _
        let l' : Nat → List D := setAt l0 o' (args d0 u (isO M j))
        have hl' : ∀ o, o < qO M → len (l' o) = len (isO M o) := fun o ho => by
          match Nat.decEq o o' with
          | isTrue e => rw [e]; show len (setAt l0 o' _ o') = _; rw [setAt_eq]; exact lenU
          | isFalse ne => show len (setAt l0 o' _ o) = _; rw [setAt_ne l0 _ ne]; exact hl0 o ho
        let y := mk l' ++ G (mk l')
        have yo' : args d0 y (zb n M o') = args d0 u (isO M j) := by
          rw [blockArgs d0 n M u lu l' hl' (G (mk l')) o' ho']
          exact setAt_eq l0 o' _
        have yj : args d0 y (zb n M j) = args d0 u (isO M j) := by
          rw [blockArgs d0 n M u lu l' hl' (G (mk l')) j hj]
          match Nat.decEq j o' with
          | isTrue e =>
            show setAt l0 o' (args d0 u (isO M j)) j = _
            unfold setAt
            rw [show beqN j o' = true from e ▸ beqN_self j]
            rfl
          | isFalse ne => exact setAt_ne l0 _ ne
        -- consistency at y for (j, o')
        have cons := (sem_bigAndN d0 I _ y _ _).1 (hflat y (mkT l')).1 j hj
        have cp := (sem_bigAndN d0 I _ y _ _).1 cons o' ho'
        unfold cpair at cp
        have cond1 : (beqN (iO M j) (iO M o') && beqN (len (isO M j)) (len (isO M o'))) = true := by
          rw [ei, beqN_self, show len (isO M j) = len (isO M o') from by
            rw [← lenU, len_args'], beqN_self]; rfl
        rw [cond1] at cp
        have ab : get d0 y (aL n M j) = get d0 y (aL n M o') ∧ get d0 y (bL n M j) = get d0 y (bL n M o') :=
          cp.elim (fun hne => absurd (by rw [yj, yo']) ((sem_neqTup d0 I K _ y _ _ (by unfold zb; rw [len_range', len_range',
            show len (isO M j) = len (isO M o') from by rw [← lenU, len_args']])).1 hne)) id
        -- dependence between x and y at o', between y and xs at j
        have dxa := (hdeps o' ho').1 x y hx (mkT l') (by rw [ea, yo'])
        have dxb := (hdeps o' ho').2 x y hx (mkT l') (by rw [ea, yo'])
        have dya := (hdeps j hj).1 y xs (mkT l') (mkT l0) (by rw [yj, zs j hj])
        have dyb := (hdeps j hj).2 y xs (mkT l') (mkT l0) (by rw [yj, zs j hj])
        rw [← dya, ← dyb, ab.1, ab.2, ← dxa, ← dxb]
        exact eqx

end DE

end Found

#print axioms Found.DE.blockArgs
#print axioms Found.DE.phi2_elim
#print axioms Found.DE.len_args'
#print axioms Found.DE.len_args_range
#print axioms Found.DE.beqN_f
#print axioms Found.DE.setAt_eq
#print axioms Found.DE.setAt_ne
