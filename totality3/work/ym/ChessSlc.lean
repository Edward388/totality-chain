/-
  ym/ChessSlc — T45, CL1-b3 (Band0, the change of the loss in β, step 47m-17l14i): the chessboard inequality in time in the box for plaquettes inside the slices.
  b is a list of plaquettes with both sides in the slice, repetitions allowed; the box has 2^(k+1) steps of time.
    kw_ex      a word in the slabs V E V is a word of twice the length in the kernels of single steps
    val_kn     the trace of a word is the normalised trace of the list b placed at the odd times of the inserted letters
    slc_chess  **with ⟨ ⟩ the insertion qd of products of defects 1 − w: ⟨b at the time 1⟩^(2^k) ⟨ ⟩ ≤ ⟨b at every odd time⟩ ⟨ ⟩^(2^k) in the limit of the order of truncation**
  With ym/ChessBox both positions of a plaquette relative to the direction of time are covered in the box.  The exchanges of the directions are in ym/DefSwap; the filling of all four directions
  and the size of the filled mean are not carried out here.  BandPlaq.PlaqB, Band0 and T45 stay open.
  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.ChessBox

namespace ChessSlc

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing HaarGenP HaarGenI SphPos IntPos LinkOut SlabInt PermLink SliceKer SliceTwist LatKer Recode BoxKer StepAct Unroll TimeLay TrunProd TrBox TrFlux LimLe GSeq BoxIter
open TwistGap UnitAct IntStar
open TwistBox (St inc inc_lt rg rg_lt pls YL)
open RadMom (ab ab_add)
open ExpProdE (prodR sumR expR)
open LinkIntegral (pwR)
open ExpRat (cfQ)
open SU2Char (cN)
open GBox (nx InS nG ix C4 ccast Act pl pt act_ext lq_eq zg_val Lg)
open PlaqMean (lk re4_cg em ec)
open YMChain (Pos)
open BoxDbl (b2 Vm)
open StepIns (tw tw_val)
open TrIns (int_w cf_st pw_ab sum_ab p3 p6)
open TimeIns (tz tz_lt step_box p_mem pr_xt cat3 fe_no tr_rt)
open MultiIns (kg kg_dom Pc kq_ins)
open OpPow (Dom)
open ObsBox (wp ws wp_sp ws_val beq_r beq_lo beq_hi)
open ObsSwap (Oz OkS)
open DefSwap (qd)
open BoxIns
open BoxIter (ker_ge)
open ChessWord (F rm rp p2 ap_n)
open ChessKer (kw val)
open ChessIns (Ks Dg)
open ChessPlaq (dK df df_val df_nn wv)
open ObsRefl (ve_tr ve_sm)
open ChessBox (nth kw_kn len_rp bq_bd wh_ap sq_ml sq_bd sq_cl sq_ps hp_ap hp_ps pn pn_sq oz_n w0 w1 wa ln0 ln1 lna)

/-! ## words in steps -/

/-- every letter as two steps, the second one with the insertion -/
def ex : List Bool → List Bool
  | [] => []
  | a :: u => false :: a :: ex u

theorem l2 : ∀ (w : List Bool) (m : Nat), w.length = m → (ex w).length = m + m
  | [], m, h => by
    rw [← h]
    rfl
  | a :: u, m, h => by
    have i := l2 u u.length rfl
    rw [← h]
    show (ex u).length + 1 + 1 = (u.length + 1) + (u.length + 1)
    rw [i]
    generalize u.length = r
    lib_nat

theorem kw_ex (S : Nat) (V : MP) (K J : Bool → MP) (hJ : J false = V) (hK : ∀ a, K a = cmp S V (J a)) : ∀ (u : List Bool) (a : Bool), VE S (kw S K a u) (kw S J false (a :: ex u))
  | [], a => by
    show VE S (K a) (cmp S (J false) (J a))
    rw [hK a, hJ]
    exact ve_refl S _
  | c :: u, a => by
    show VE S (cmp S (K a) (kw S K c u)) (cmp S (J false) (cmp S (J a) (kw S J false (c :: ex u))))
    rw [hK a, hJ]
    exact ve_tr S _ _ _ (fun x y hx hy ux uy => assoc S V (J a) (kw S K c u) x y hx hy ux uy)
      (cmp_ext S _ _ _ _ (ve_refl S _) (cmp_ext S _ _ _ _ (ve_refl S _) (kw_ex S V K J hJ hK u c)))

/-! ## the list at the times of a word -/

section
variable (L : Tr) (σ : Tr → Nat × Nat → Q) (h : Q)

/-- the list at the time j -/
def ba (j : Nat) : List (Tr × (Nat × Nat)) → Oz
  | [] => []
  | e :: b => ((e.1.1, e.1.2.1, e.1.2.2, j), e.2) :: ba j b

/-- the list at the times of the letters true, from the time j on -/
def fl (b : List (Tr × (Nat × Nat))) : List Bool → Nat → Oz
  | [], _ => []
  | a :: u, j => cond a (ba j b) [] ++ fl b u (j + 1)

/-- the factor of a step with the list -/
def Wb : List (Tr × (Nat × Nat)) → MP
  | [] => mpC ratR.one
  | e :: b => mpMul (hd h (wp L σ (e.1.1, e.1.2.1, e.1.2.2) e.2)) (Wb b)

/-- the insertion in the links of two slices -/
def Eb : List (Tr × (Nat × Nat)) → MP
  | [] => mpC ratR.one
  | e :: b => mpMul (mpMul (mpC h) (dK L σ e.1 e.2)) (Eb b)

/-- its value -/
def db (x : Cf) : List (Tr × (Nat × Nat)) → Q
  | [] => ratR.one
  | e :: b => ratR.mul (ratR.mul h (df L σ e.1 e.2 x)) (db x b)

variable (c : Cf)

theorem wh_ba (j j0 : Nat) : ∀ b : List (Tr × (Nat × Nat)), evC SU2.N (wh L σ h (ba j0 b) j) c = cond (Nat.beq j j0) (evC SU2.N (Wb L σ h b) c) ratR.one
  | [] => by
    show evC SU2.N (mpC ratR.one) c = cond (Nat.beq j j0) (evC SU2.N (mpC ratR.one) c) ratR.one
    rw [ec]
    cases Nat.beq j j0 with
    | true => rfl
    | false => rfl
  | e :: b => by
    have ih := wh_ba j j0 b
    show evC SU2.N (mpMul (cond (Nat.beq j j0) (hd h (wp L σ (e.1.1, e.1.2.1, e.1.2.2) e.2)) (mpC ratR.one)) (wh L σ h (ba j0 b) j)) c = _
    rw [em, ih]
    cases Nat.beq j j0 with
    | true => exact (em _ _ c).symm
    | false =>
      show ratR.mul (evC SU2.N (mpC ratR.one) c) ratR.one = ratR.one
      rw [ec]
      exact ratR.one_mul _

theorem wh_f0 (b : List (Tr × (Nat × Nat))) : ∀ (u : List Bool) (j d : Nat), evC SU2.N (wh L σ h (fl b u (j + d + 1)) j) c = ratR.one
  | [], _, _ => ec _ _
  | a :: u, j, d => by
    have t := wh_f0 b u j (d + 1)
    show evC SU2.N (wh L σ h (cond a (ba (j + d + 1) b) [] ++ fl b u (j + (d + 1) + 1)) j) c = ratR.one
    rw [wh_ap, t]
    cases a with
    | true =>
      show ratR.mul (evC SU2.N (wh L σ h (ba (j + d + 1) b) j) c) ratR.one = ratR.one
      rw [wh_ba, beq_lo]
      exact ratR.one_mul _
    | false =>
      show ratR.mul (evC SU2.N (mpC ratR.one) c) ratR.one = ratR.one
      rw [ec]
      exact ratR.one_mul _

theorem wh_fl (b : List (Tr × (Nat × Nat))) : ∀ (u : List Bool) (j i : Nat), evC SU2.N (wh L σ h (fl b u j) (j + i)) c = cond (nth u i) (evC SU2.N (Wb L σ h b) c) ratR.one
  | [], _, _ => ec _ _
  | a :: u, j, 0 => by
    have t := wh_f0 L σ h c b u j 0
    show evC SU2.N (wh L σ h (cond a (ba j b) [] ++ fl b u (j + 0 + 1)) j) c = cond a _ _
    rw [wh_ap, t]
    cases a with
    | true =>
      show ratR.mul (evC SU2.N (wh L σ h (ba j b) j) c) ratR.one = evC SU2.N (Wb L σ h b) c
      rw [wh_ba, beq_r]
      show ratR.mul (evC SU2.N (Wb L σ h b) c) ratR.one = evC SU2.N (Wb L σ h b) c
      lib_ring
    | false =>
      show ratR.mul (evC SU2.N (mpC ratR.one) c) ratR.one = ratR.one
      rw [ec]
      exact ratR.one_mul _
  | a :: u, j, i + 1 => by
    have t := wh_fl b u (j + 1) i
    rw [show j + 1 + i = j + i + 1 by lib_nat] at t
    show evC SU2.N (wh L σ h (cond a (ba j b) [] ++ fl b u (j + 1)) (j + i + 1)) c = cond (nth u i) _ _
    rw [wh_ap, t]
    refine Eq.trans (congrArg (fun q => ratR.mul q _) (?_ : _ = ratR.one)) (ratR.one_mul _)
    cases a with
    | true =>
      show evC SU2.N (wh L σ h (ba j b) (j + i + 1)) c = ratR.one
      rw [wh_ba, beq_hi]
      rfl
    | false => exact ec _ _

end

section
variable (L : Tr) (σ : Tr → Nat × Nat → Q) (h : Q) (h0 : ratO.le ratR.zero h) (hσ : ∀ z p, ab ratR ratO (σ z p) ratR.one) (b : List (Tr × (Nat × Nat))) (hb : ∀ e, e ∈ b → In L e.1 ∧ e.2 ∈ pl3) (g : Q)

theorem eb_val : ∀ b : List (Tr × (Nat × Nat)), (∀ e, e ∈ b → In L e.1 ∧ e.2 ∈ pl3) → Dg (Sl L) (Eb L σ h b) (fun x => db L σ h x b)
  | [], _ => fun _ _ _ _ _ _ => ec _ _
  | e :: b, hb => fun x y hx hy ux uy => by
    have e1 := hb e (List.Mem.head _)
    show evC SU2.N (mpMul (mpMul (mpC h) (dK L σ e.1 e.2)) (Eb L σ h b)) (cat [x, y]) = ratR.mul (ratR.mul h (df L σ e.1 e.2 x)) (db L σ h x b)
    rw [em, em, ec, df_val L σ e.1 e1.1 e.2 e1.2 x y hx hy ux uy, eb_val b (fun a ha => hb a (List.Mem.tail _ ha)) x y hx hy ux uy]

include h0 hσ in
theorem db_nn (x : Cf) (hx : x.length = Sl L) (ux : UC x) : ∀ b : List (Tr × (Nat × Nat)), ratO.le ratR.zero (db L σ h x b)
  | [] => one_nn
  | e :: b => ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ h0 (df_nn L σ e.1 e.2 (hσ _ _) x hx ux)) (db_nn x hx ux b)

theorem wb_val (t x y : Cf) (ht : t.length = L.1 * L.2.1 * L.2.2) (hx : x.length = L.1 * L.2.1 * L.2.2 * 3) (ut : UC t) (ux : UC x) (uy : UC y) :
    ∀ b : List (Tr × (Nat × Nat)), (∀ e, e ∈ b → In L e.1 ∧ e.2 ∈ pl3) → evC SU2.N (Wb L σ h b) (t ++ (x ++ y)) = db L σ h x b
  | [], _ => ec _ _
  | e :: b, hb => by
    have e1 := hb e (List.Mem.head _)
    have w := ws_val L σ e.1 e1.1 e.2 e1.2 t x y ht hx ut ux uy
    show evC SU2.N (mpMul (hd h (wp L σ e.1 e.2)) (Wb L σ h b)) (t ++ (x ++ y)) = ratR.mul (ratR.mul h (df L σ e.1 e.2 x)) (db L σ h x b)
    rw [em, hd_val, wp_sp L σ e.1 e.2 e1.2, w, wb_val t x y ht hx ut ux uy b (fun a ha => hb a (List.Mem.tail _ ha))]
    rfl

/-- the kernels of single steps -/
def Js (q : Nat) : Bool → MP
  | true => mpMul (Eb L σ h b) (Vb L q g σ)
  | false => Vb L q g σ

include hb in
theorem ve_J (w : List Bool) (q i : Nat) : VE (Sl L) (Kf L g σ (wh L σ h (fl b w 0)) q i) (Js L σ h b g q (nth w i)) := by
  have e : ∀ c, evC SU2.N (wh L σ h (fl b w 0) i) c = cond (nth w i) (evC SU2.N (Wb L σ h b) c) ratR.one := fun c => by
    have t := wh_fl L σ h c b w 0 i
    rw [Nat.zero_add] at t
    exact t
  revert e
  cases nth w i with
  | true =>
    intro e x y hx hy ux uy
    have a := ObsRP.kg_av (L.1 * L.2.1 * L.2.2) (L.1 * L.2.1 * L.2.2 * 3) (od q) g (Ps L σ) (Ts L) (wh L σ h (fl b w 0) i) (mpC ratR.one) (fun x => db L σ h x b) (fun t x y ht hx hy ut ux uy => by
      rw [e, ec]
      show evC SU2.N (Wb L σ h b) (t ++ (x ++ y)) = ratR.mul (db L σ h x b) ratR.one
      rw [wb_val L σ h t x y ht hx ut ux uy b hb]
      generalize db L σ h x b = z
      lib_ring) x y hx hy ux uy
    have o := ObsRP.kg_one (L.1 * L.2.1 * L.2.2) (L.1 * L.2.1 * L.2.2 * 3) (od q) g (Ps L σ) (Ts L) (mpC ratR.one) (fun _ _ _ _ _ _ _ _ _ => ec _ _) x y hx hy ux uy
    show evC SU2.N (kg (L.1 * L.2.1 * L.2.2) (L.1 * L.2.1 * L.2.2 * 3) (od q) g (Ps L σ) (Ts L) (wh L σ h (fl b w 0) i)) (cat [x, y]) = evC SU2.N (mpMul (Eb L σ h b) (Vb L q g σ)) (cat [x, y])
    rw [a, o, em, eb_val L σ h b hb x y hx hy ux uy]
    rfl
  | false => exact fun e => ObsRP.kg_one (L.1 * L.2.1 * L.2.2) (L.1 * L.2.1 * L.2.2 * 3) (od q) g (Ps L σ) (Ts L) _ (fun t x y _ _ _ _ _ _ => e _)

include hb in
/-- **the trace of a word** -/
theorem val_kn (w : List Bool) (n : Nat) (hl : (ex w).length = n + 1) (q : Nat) :
    nt L n g σ (wh L σ h (fl b (ex w) 0)) q = ratR.mul (pr (fun _ => cfQ (od q)) (n + 1)) (val (Sl L) (Ks (Sl L) (Vb L q g σ) (Eb L σ h b) 0) w) := by
  cases w with
  | nil => exact Nat.noConfusion hl
  | cons a u =>
    have e : (a :: ex u).length = n := Nat.succ.inj hl
    subst e
    have x := kw_ex (Sl L) (Vb L q g σ) (Ks (Sl L) (Vb L q g σ) (Eb L σ h b) 0) (Js L σ h b g q) rfl (fun a => by
      cases a with
      | true => rfl
      | false => rfl) u a
    exact congrArg (ratR.mul _) (tr_ext _ _ _ (ve_tr _ _ _ _ x (kw_kn (Sl L) (Js L σ h b g q) (a :: ex u) false (Kf L g σ (wh L σ h (fl b (ex (a :: u)) 0)) q) (fun i => ve_J L σ h b hb g (ex (a :: u)) q i)))).symm

variable (n k : Nat) (hk : p2 k + p2 k = n + 1)

include h0 hσ hb hk in
/-- **the inequality for the normalised traces** -/
theorem ch_nt (q : Nat) :
    ratO.le (ratR.mul (ChessWord.sq (nt L n g σ (wh L σ h (fl b (ex (w1 k)) 0)) q) k) (nt L n g σ (wh L σ h (fl b (ex (w0 k)) 0)) q))
      (ratR.mul (nt L n g σ (wh L σ h (fl b (ex (wa k)) 0)) q) (ChessWord.sq (nt L n g σ (wh L σ h (fl b (ex (w0 k)) 0)) q) k)) := by
  have g1 : BoxIter.G1 (Sl L) (Vb L q g σ) := ker_ge _ _ q g _ _
  have sy : Sy (Sl L) (Vb L q g σ) := ker_sy _ _ _ g _ _ (ps_lt L σ) (ts_lt L)
  have c := ChessIns.chess (Sl L) (Vb L q g σ) sy (fun x y hx hy ux uy => ratO.le_trans _ _ _ one_nn (g1 x y hx hy ux uy)) (Eb L σ h b) (fun x => db L σ h x b) (eb_val L σ h b hb)
    (fun x hx ux => db_nn L σ h h0 hσ x hx ux b) 0 k (ChessPlaq.tr_pos (Sl L) _ _ g1 0 k)
  rw [val_kn L σ h b hb g (w1 k) n ((l2 _ _ (ln1 k)).trans hk) q, val_kn L σ h b hb g (w0 k) n ((l2 _ _ (ln0 k)).trans hk) q, val_kn L σ h b hb g (wa k) n ((l2 _ _ (lna k)).trans hk) q, sq_ml, sq_ml]
  have p0 : ratO.le ratR.zero (pr (fun _ => cfQ (od q)) (n + 1)) := (BoxDbl.pr_pos _ (BoxDbl.cf_pos _) (n + 1)).1
  have d := le_mulr _ _ _ (ratO.mul_nonneg _ _ (ChessWord.sq_nn _ p0 k) p0) c
  refine ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ ?_) (ratO.le_trans _ _ _ d (R2aAbs.leq ratR ratO _ _ ?_))
  · show ratR.mul (ratR.mul _ (ChessWord.sq (F (val (Sl L) (Ks (Sl L) (Vb L q g σ) (Eb L σ h b) 0)) 1 (rm 0 k)) k)) (ratR.mul _ (F (val (Sl L) (Ks (Sl L) (Vb L q g σ) (Eb L σ h b) 0)) 0 (p2 k))) = _
    generalize ChessWord.sq (F (val (Sl L) (Ks (Sl L) (Vb L q g σ) (Eb L σ h b) 0)) 1 (rm 0 k)) k = x
    generalize F (val (Sl L) (Ks (Sl L) (Vb L q g σ) (Eb L σ h b) 0)) 0 (p2 k) = y
    generalize ChessWord.sq (pr (fun _ => cfQ (od q)) (n + 1)) k = z
    generalize pr (fun _ => cfQ (od q)) (n + 1) = w
    lib_ring
  · show _ = ratR.mul (ratR.mul _ (F (val (Sl L) (Ks (Sl L) (Vb L q g σ) (Eb L σ h b) 0)) (p2 k) 0)) (ratR.mul _ (ChessWord.sq (F (val (Sl L) (Ks (Sl L) (Vb L q g σ) (Eb L σ h b) 0)) 0 (p2 k)) k))
    generalize ChessWord.sq (F (val (Sl L) (Ks (Sl L) (Vb L q g σ) (Eb L σ h b) 0)) 0 (p2 k)) k = x
    generalize F (val (Sl L) (Ks (Sl L) (Vb L q g σ) (Eb L σ h b) 0)) (p2 k) 0 = y
    generalize ChessWord.sq (pr (fun _ => cfQ (od q)) (n + 1)) k = z
    generalize pr (fun _ => cfQ (od q)) (n + 1) = w
    lib_ring

end

theorem hp_ba (h : Q) (b : List (Tr × (Nat × Nat))) (i j : Nat) : hp h (ba i b) = hp h (ba j b) := by
  induction b with
  | nil => rfl
  | cons e b ih => exact congrArg (ratR.mul h) ih

theorem hp_fl (h : Q) (b : List (Tr × (Nat × Nat))) : ∀ m j, hp h (fl b (ex (rp true m)) j) = pn (hp h (ba 0 b)) m
  | 0, _ => rfl
  | m + 1, j => by
    show hp h (ba (j + 1) b ++ fl b (ex (rp true m)) (j + 1 + 1)) = ratR.mul (hp h (ba 0 b)) (pn (hp h (ba 0 b)) m)
    rw [hp_ap, hp_fl h b m (j + 1 + 1), hp_ba h b (j + 1) 0]

theorem fl_f (b : List (Tr × (Nat × Nat))) : ∀ m j, fl b (ex (rp false m)) j = []
  | 0, _ => rfl
  | m + 1, j => fl_f b m (j + 1 + 1)

section
variable (L : Tr) (n : Nat) (b : List (Tr × (Nat × Nat))) (hb : ∀ e, e ∈ b → In L e.1 ∧ e.2 ∈ pl3)

theorem ok_ba (j : Nat) (hj : j < n + 1) : ∀ b : List (Tr × (Nat × Nat)), (∀ e, e ∈ b → In L e.1 ∧ e.2 ∈ pl3) → OkS (bx L n) (ba j b)
  | [], _ => fun _ h => nomatch h
  | e :: b, hb => fun a ha => by
    have e1 := hb e (List.Mem.head _)
    cases ha with
    | head => exact ⟨⟨e1.1.1, e1.1.2.1, e1.1.2.2, hj⟩, TrIns.p6 e.2 e1.2⟩
    | tail _ h => exact ok_ba j hj b (fun a ha => hb a (List.Mem.tail _ ha)) a h

include hb in
theorem ok_fl : ∀ (u : List Bool) (j : Nat), j + u.length ≤ n + 1 → OkS (bx L n) (fl b u j)
  | [], _, _ => fun _ h => nomatch h
  | a :: u, j, hj => fun x hx => by
    have hj' : j + 1 + u.length ≤ n + 1 := by
      rw [show j + 1 + u.length = j + (u.length + 1) by lib_nat]
      exact hj
    cases mem_app x _ _ hx with
    | inr h => exact ok_fl u (j + 1) hj' x h
    | inl h =>
      cases a with
      | true => exact ok_ba L n j (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_succ_self j) (Nat.le_add_right _ _)) hj') b hb x h
      | false => exact nomatch h

variable (g : Q) (hg : ratO.le ratR.zero g) (σ : Tr → Nat × Nat → Q) (hσ : ∀ z p, ab ratR ratO (σ z p) ratR.one) (k : Nat) (hk : p2 k + p2 k = n + 1)

include hb hg hσ hk in
/-- **the chessboard inequality in time in the box, plaquettes in the slices** -/
theorem slc_chess : Le (fun q => ratR.mul (ChessWord.sq (ChessBox.In' L n g σ (ba 1 b) q) k) (ChessBox.In' L n g σ [] q))
    (fun q => ratR.mul (ChessBox.In' L n g σ (fl b (ex (rp true (p2 k))) 0) q) (ChessWord.sq (ChessBox.In' L n g σ [] q) k)) := by
  obtain ⟨h, hh, h2⟩ := half ratR.one LimLe.one_pos
  have e1 : fl b (ex (w1 k)) 0 = ba 1 b := by
    show ba 1 b ++ fl b (ex (rp false (rm 0 k))) 2 = ba 1 b
    rw [fl_f, oz_n]
  have e0 : fl b (ex (w0 k)) 0 = [] := fl_f b (p2 k) 0
  have ea : fl b (ex (wa k)) 0 = fl b (ex (rp true (p2 k))) 0 := congrArg (fun w => fl b (ex w) 0) (ap_n _)
  have ok : ∀ w : List Bool, w.length = p2 k + p2 k → OkS (bx L n) (fl b w 0) := fun w hw => ok_fl L n b hb w 0 (by
    rw [Nat.zero_add, hw, hk]
    exact Nat.le_refl _)
  have o1 := ok (ex (w1 k)) (l2 _ _ (ln1 k))
  have o0 := ok (ex (w0 k)) (l2 _ _ (ln0 k))
  have oa := ok (ex (wa k)) (l2 _ _ (lna k))
  have cl : ∀ w, OkS (bx L n) (fl b w 0) → Eq2 (nt L n g σ (wh L σ h (fl b w 0))) (bq L n g σ (Oh L n σ h (fl b w 0))) := fun w o =>
    box_cl L n g σ _ _ _ _ (fac L n σ h hh.1 h2 hσ _ o) hg hσ
  have bd : ∀ w, OkS (bx L n) (fl b w 0) → Bd (bq L n g σ (Oh L n σ h (fl b w 0))) := fun w o => bq_bd L n g σ hg hσ _ _ _ _ (fac L n σ h hh.1 h2 hσ _ o)
  have m := le_tr _ _ _ _ (ch_nt L σ h hh.1 hσ b hb g n k hk)
    (mul_cl _ _ _ _ (sq_cl _ _ (cl _ o1) (bd _ o1) k) (cl _ o0) (sq_bd _ (bd _ o1) k) (bd _ o0))
    (mul_cl _ _ _ _ (cl _ oa) (sq_cl _ _ (cl _ o0) (bd _ o0) k) (bd _ oa) (sq_bd _ (bd _ o0) k))
  have cp := sq_ps _ (hp_ps h hh (ba 0 b)) k
  refine LimLe.le_cancel _ _ (fun _ => ChessWord.sq (hp h (ba 0 b)) k) _ cp (fun _ => ratO.le_refl _) (fun δ hδ => ?_)
  obtain ⟨M, hM⟩ := m δ hδ
  refine ⟨M, fun i => ?_⟩
  have r := hM i
  revert r
  generalize M + i = q
  intro r
  dsimp only at r ⊢
  rw [k_d L n σ h g _ o1 q, k_d L n σ h g _ o0 q, k_d L n σ h g _ oa q, sq_ml, sq_ml, e1, e0, ea, hp_fl, pn_sq, hp_ba h b 1 0] at r
  have u1 : hp h [] = ratR.one := rfl
  have u2 : ∀ k, ChessWord.sq ratR.one k = ratR.one := fun k => by
    induction k with
    | zero => rfl
    | succ k ih =>
      show ratR.mul (ChessWord.sq ratR.one k) (ChessWord.sq ratR.one k) = ratR.one
      rw [ih]
      exact ratR.one_mul _
  rw [u1, u2] at r
  refine ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ ?_) (ratO.le_trans _ _ _ r (R2aAbs.leq ratR ratO _ _ ?_))
  · unfold ChessBox.In'
    generalize ChessWord.sq (hp h (ba 0 b)) k = x
    generalize ChessWord.sq (qd (bx L n) (sg4 L σ (fun _ => no)) (b2 g) (ba 1 b) q) k = y
    generalize qd (bx L n) (sg4 L σ (fun _ => no)) (b2 g) [] q = z
    lib_ring
  · refine congrArg (fun t => ratR.add t δ) ?_
    unfold ChessBox.In'
    generalize ChessWord.sq (hp h (ba 0 b)) k = x
    generalize qd (bx L n) (sg4 L σ (fun _ => no)) (b2 g) (fl b (ex (rp true (p2 k))) 0) q = y
    generalize ChessWord.sq (qd (bx L n) (sg4 L σ (fun _ => no)) (b2 g) [] q) k = z
    lib_ring
end

end ChessSlc
#print axioms ChessSlc.l2
#print axioms ChessSlc.kw_ex
#print axioms ChessSlc.wh_ba
#print axioms ChessSlc.wh_f0
#print axioms ChessSlc.wh_fl
#print axioms ChessSlc.eb_val
#print axioms ChessSlc.db_nn
#print axioms ChessSlc.wb_val
#print axioms ChessSlc.ve_J
#print axioms ChessSlc.val_kn
#print axioms ChessSlc.ch_nt
#print axioms ChessSlc.hp_ba
#print axioms ChessSlc.hp_fl
#print axioms ChessSlc.fl_f
#print axioms ChessSlc.ok_ba
#print axioms ChessSlc.ok_fl
#print axioms ChessSlc.slc_chess
