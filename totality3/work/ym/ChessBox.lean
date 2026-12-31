/-
  ym/ChessBox — T45, CL1-b3 (Band0, the change of the loss in β, step 47m-17l14h): the chessboard inequality in time for insertions in the box.
  b is a list of plaquettes with one side in time, given by the site of the slice and the direction in the slice, repetitions allowed; the box has 2^k steps of time.
    kw_kn      a product of kernels along a word is a product over all the steps
    bq_bd      the box integrals of ym/BoxIns are bounded uniformly in the order of truncation
    val_kn     the trace of a word is the normalised trace of the list b placed at the times of the inserted letters
    box_chess  **with ⟨ ⟩ the insertion qd of products of defects 1 − w: ⟨b at the time 0⟩^(2^k) ⟨ ⟩ ≤ ⟨b at every time⟩ ⟨ ⟩^(2^k) in the limit of the order of truncation**
  The insertions qd have exact exchanges of the directions (ym/DefSwap), so this can be read in each direction in which the plaquettes have a side; this, and the directions orthogonal to the
  plaquettes, are not carried out here.  BandPlaq.PlaqB, Band0 and T45 stay open.
  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.BoxIns
import ym.ChessTime

namespace ChessBox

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
open GSeq (int_ab ab_exp)
open GBox (stG)
open ObsBox (wp beq_r beq_lo beq_hi)
open ObsSwap (Oz OkS)
open DefSwap (qd)
open BoxIns
open ChessWord (F rm rp p2 ap_n)
open ChessKer (kw val)
open ChessTime (Kt Wg wg_one wg_mul wg_def)
open ObsRefl (ve_tr ve_sm)

/-! ## words and steps -/

/-- the letter at the place i -/
def nth : List Bool → Nat → Bool
  | [], _ => false
  | a :: _, 0 => a
  | _ :: u, i + 1 => nth u i

section
variable (S : Nat)

theorem kn_ext (A B : Nat → MP) : ∀ m, (∀ k, k ≤ m → VE S (A k) (B k)) → VE S (Kn S A m) (Kn S B m)
  | 0, h => h 0 (Nat.le_refl 0)
  | m + 1, h => cmp_ext S _ _ _ _ (h (m + 1) (Nat.le_refl _)) (kn_ext A B m (fun k hk => h k (Nat.le_succ_of_le hk)))

theorem kw_kn (K : Bool → MP) : ∀ (u : List Bool) (a : Bool) (K' : Nat → MP), (∀ i, VE S (K' i) (K (nth (a :: u) i))) → VE S (kw S K a u) (Kn S (fun k => K' (u.length - k)) u.length)
  | [], _, _, h => ve_sm S _ _ (h 0)
  | b :: u, a, K', h => by
    have p : VE S (K a) (K' ((u.length + 1) - (u.length + 1))) := by
      rw [sub_of (u.length + 1) (u.length + 1) 0 rfl]
      exact ve_sm S _ _ (h 0)
    refine cmp_ext S _ _ _ _ p (ve_tr S _ _ _ (kw_kn K u b (fun i => K' (i + 1)) (fun i => h (i + 1))) (kn_ext S _ _ _ (fun k hk => ?_)))
    obtain ⟨j, e⟩ := LibNatSub.le_ex hk
    show VE S (K' (u.length - k + 1)) (K' ((u.length + 1) - k))
    rw [sub_of u.length k j e.symm, sub_of (u.length + 1) k (j + 1) (congrArg Nat.succ e.symm)]
    exact ve_refl S _
end

theorem len_rp (a : Bool) : ∀ n, (rp a n).length = n
  | 0 => rfl
  | n + 1 => congrArg Nat.succ (len_rp a n)

/-! ## the box integrals are bounded -/

section
variable (L : Tr) (n : Nat) (g : Q) (σ : Tr → Nat × Nat → Q) (hg : ratO.le ratR.zero g) (hσ : ∀ z p, ab ratR ratO (σ z p) ratR.one)

include hg hσ in
theorem bq_bd (F : Nat → MP) (O : MP) (vj : (St → Nat → H4 Q) → Nat → Q) (vo : (St → Nat → H4 Q) → Q) (hF : Fac L n F O vj vo) : Bd (bq L n g σ O) := by
  have hs := BoxDbl.sg4_ab L σ hσ (fun _ => no)
  have hβ := BoxDbl.b2_nn g hg
  have pb : ∀ (u : St → Nat → H4 Q), (∀ z μ, qn ratR (u z μ) = ratR.one) → ∀ (z : St) (p : Nat × Nat), ab ratR ratO (pt (bx L n) (sg4 L σ (fun _ => no)) (b2 g) u z p) (ratR.mul (ratR.mul (b2 g) ratR.one) ratR.one) :=
    fun u hu z p => ab_mul2 _ _ _ _ (ab_mul2 _ _ _ _ (ab_self _ hβ) (hs z p)) (re4_ab _ _ _ _ (hu _ _) (hu _ _) (hu _ _) (hu _ _))
  let X : Q := ss (fun _ => ss (fun _ => ratR.mul (ratR.mul (b2 g) ratR.one) ratR.one) pls) (stG (bx L n))
  have xb : ∀ u : St → Nat → H4 Q, (∀ z μ, qn ratR (u z μ) = ratR.one) → ab ratR ratO (Act (bx L n) (sg4 L σ (fun _ => no)) (b2 g) u) X := fun u hu =>
    ab_ss _ _ _ (fun z _ => ab_ss _ _ _ (fun p _ => pb u hu z p))
  have X0 : ratO.le ratR.zero X := RadMom.ab_nn ratR ratO _ _ (xb (fun _ _ => ⟨ratR.one, ⟨ratR.zero, ratR.zero, ratR.zero⟩⟩) (fun _ _ => RectStokes.qo_un ratR))
  obtain ⟨N1, h1⟩ := ZNGBound.expR_unif X X0
  have k : ∀ q, ab ratR ratO (bq L n g σ O q) (ratR.add (expR ratR cfQ N1 X) (ratR.add ratR.one ratR.one)) := fun q => by
    refine int_ab _ _ _ (fun c hc uc => ?_)
    unfold bI
    rw [em, em, ec, GBox.zg_val (bx L n) _ (b2 g) _ c hc uc, hF.box c hc uc, show ratR.mul (cfQ (od q)) (cN ratR (od q)) = cfQ (2 * q + 1) from cf_st (2 * q + 1)]
    have a := ab_mul2 _ _ _ _ (hF.bd (fun z μ => lq c (ix (bx L n) z μ)) (fun _ _ => lq_un c _ uc))
      (RadMom.ab_le ratR ratO _ _ _ (ab_exp (2 * q + 1) _ _ (xb (fun z μ => lq c (ix (bx L n) z μ)) (fun _ _ => lq_un c _ uc))) (h1 (2 * q + 1)))
    rw [← e_norm] at a
    generalize ratR.add (expR ratR cfQ N1 X) (ratR.add ratR.one ratR.one) = b at a ⊢
    generalize cfQ (2 * q + 1) = x1 at a ⊢
    generalize vo (fun z μ => lq c (ix (bx L n) z μ)) = x2 at a ⊢
    generalize PolyJensen.E ratR (Act (bx L n) (sg4 L σ (fun _ => no)) (b2 g) (fun z μ => lq c (ix (bx L n) z μ))) (2 * q + 1) = x3 at a ⊢
    rw [show ratR.mul x1 (ratR.mul x2 x3) = ratR.mul x2 (ratR.mul x1 x3) by lib_ring, show b = ratR.mul ratR.one b from (ratR.one_mul b).symm]
    exact a
  exact ⟨_, RadMom.ab_nn ratR ratO _ _ (k 0), k⟩
end

/-! ## the list at the times of a word -/

section
variable (L : Tr) (σ : Tr → Nat × Nat → Q) (h : Q)

/-- the list at the time j -/
def ba (j : Nat) : List (Tr × Nat) → Oz
  | [] => []
  | e :: b => ((e.1.1, e.1.2.1, e.1.2.2, j), (e.2, 3)) :: ba j b

/-- the list at the times of the letters true, from the time j on -/
def fl (b : List (Tr × Nat)) : List Bool → Nat → Oz
  | [], _ => []
  | a :: u, j => cond a (ba j b) [] ++ fl b u (j + 1)

/-- the factor of a step with the list -/
def Wb : List (Tr × Nat) → MP
  | [] => mpC ratR.one
  | e :: b => mpMul (hd h (tw (L.1 * L.2.1 * L.2.2) (L.1 * L.2.1 * L.2.2 * 3) (tz L e.1 e.2))) (Wb b)

variable (c : Cf)

theorem wh_ap (j : Nat) (l' : Oz) : ∀ l : Oz, evC SU2.N (wh L σ h (l ++ l') j) c = ratR.mul (evC SU2.N (wh L σ h l j) c) (evC SU2.N (wh L σ h l' j) c)
  | [] => by
    show evC SU2.N (wh L σ h l' j) c = ratR.mul (evC SU2.N (mpC ratR.one) c) _
    rw [ec]
    exact (ratR.one_mul _).symm
  | e :: l => by
    show evC SU2.N (mpMul _ (wh L σ h (l ++ l') j)) c = ratR.mul (evC SU2.N (mpMul _ (wh L σ h l j)) c) _
    rw [em, em, wh_ap j l' l]
    exact (ratR.mul_assoc _ _ _).symm

theorem wh_ba (j j0 : Nat) : ∀ b : List (Tr × Nat), evC SU2.N (wh L σ h (ba j0 b) j) c = cond (Nat.beq j j0) (evC SU2.N (Wb L h b) c) ratR.one
  | [] => by
    show evC SU2.N (mpC ratR.one) c = cond (Nat.beq j j0) (evC SU2.N (mpC ratR.one) c) ratR.one
    rw [ec]
    cases Nat.beq j j0 with
    | true => rfl
    | false => rfl
  | e :: b => by
    have ih := wh_ba j j0 b
    show evC SU2.N (mpMul (cond (Nat.beq j j0) (hd h (wp L σ (e.1.1, e.1.2.1, e.1.2.2) (e.2, 3))) (mpC ratR.one)) (wh L σ h (ba j0 b) j)) c = _
    rw [em, ih]
    cases Nat.beq j j0 with
    | true => exact (em _ _ c).symm
    | false =>
      show ratR.mul (evC SU2.N (mpC ratR.one) c) ratR.one = ratR.one
      rw [ec]
      exact ratR.one_mul _

theorem wh_f0 (b : List (Tr × Nat)) : ∀ (u : List Bool) (j d : Nat), evC SU2.N (wh L σ h (fl b u (j + d + 1)) j) c = ratR.one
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

theorem wh_fl (b : List (Tr × Nat)) : ∀ (u : List Bool) (j i : Nat), evC SU2.N (wh L σ h (fl b u j) (j + i)) c = cond (nth u i) (evC SU2.N (Wb L h b) c) ratR.one
  | [], _, _ => ec _ _
  | a :: u, j, 0 => by
    have t := wh_f0 L σ h c b u j 0
    show evC SU2.N (wh L σ h (cond a (ba j b) [] ++ fl b u (j + 0 + 1)) j) c = cond a _ _
    rw [wh_ap, t]
    cases a with
    | true =>
      show ratR.mul (evC SU2.N (wh L σ h (ba j b) j) c) ratR.one = evC SU2.N (Wb L h b) c
      rw [wh_ba, beq_r]
      show ratR.mul (evC SU2.N (Wb L h b) c) ratR.one = evC SU2.N (Wb L h b) c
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
variable (L : Tr) (σ : Tr → Nat × Nat → Q) (h : Q) (h0 : ratO.le ratR.zero h) (b : List (Tr × Nat)) (hb : ∀ e, e ∈ b → In L e.1 ∧ e.2 < 3) (g : Q)

include h0 in
theorem wg_b : ∀ b : List (Tr × Nat), (∀ e, e ∈ b → In L e.1 ∧ e.2 < 3) → ∃ v, Wg (L.1 * L.2.1 * L.2.2) (Sl L) (Wb L h b) v
  | [], _ => ⟨_, wg_one _ _⟩
  | e :: b, hb => by
    obtain ⟨v, hv⟩ := wg_b b (fun a ha => hb a (List.Mem.tail _ ha))
    have e1 := hb e (List.Mem.head _)
    have w0 : Wg (L.1 * L.2.1 * L.2.2) (Sl L) (mpC h) (fun _ _ _ => h) := ⟨fun _ _ _ _ _ _ _ _ _ => ec _ _, fun _ _ _ _ _ _ _ _ _ => h0, fun _ _ _ _ _ => rfl⟩
    exact ⟨_, wg_mul _ _ _ _ _ _ (wg_mul _ _ _ _ _ _ w0 (wg_def (L.1 * L.2.1 * L.2.2) (Sl L) (tz L e.1 e.2) (tz_lt L e.1 e1.1 e.2 e1.2))) hv⟩

/-- the kernels of the steps are the two slabs -/
theorem ve_K (w : List Bool) (q i : Nat) : VE (Sl L) (Kf L g σ (wh L σ h (fl b w 0)) q i) ((Kt (L.1 * L.2.1 * L.2.2) (Sl L) q g (Ps L σ) (Ts L) (Wb L h b)) (nth w i)) := by
  have e : ∀ c, evC SU2.N (wh L σ h (fl b w 0) i) c = cond (nth w i) (evC SU2.N (Wb L h b) c) ratR.one := fun c => by
    have t := wh_fl L σ h c b w 0 i
    rw [Nat.zero_add] at t
    exact t
  revert e
  cases nth w i with
  | true => exact fun e => ObsRP.kg_ve (L.1 * L.2.1 * L.2.2) (L.1 * L.2.1 * L.2.2 * 3) (od q) g (Ps L σ) (Ts L) _ _ (fun t x y _ _ _ _ _ _ => e _)
  | false => exact fun e => ObsRP.kg_one (L.1 * L.2.1 * L.2.2) (L.1 * L.2.1 * L.2.2 * 3) (od q) g (Ps L σ) (Ts L) _ (fun t x y _ _ _ _ _ _ => e _)

/-- **the trace of a word** -/
theorem val_kn (w : List Bool) (n : Nat) (hl : w.length = n + 1) (q : Nat) :
    nt L n g σ (wh L σ h (fl b w 0)) q = ratR.mul (pr (fun _ => cfQ (od q)) (n + 1)) (val (Sl L) (Kt (L.1 * L.2.1 * L.2.2) (Sl L) q g (Ps L σ) (Ts L) (Wb L h b)) w) := by
  cases w with
  | nil => exact Nat.noConfusion hl
  | cons a u =>
    have e : u.length = n := Nat.succ.inj hl
    subst e
    exact congrArg (ratR.mul _) (tr_ext _ _ _ (kw_kn (Sl L) (Kt (L.1 * L.2.1 * L.2.2) (Sl L) q g (Ps L σ) (Ts L) (Wb L h b)) u a (Kf L g σ (wh L σ h (fl b (a :: u) 0)) q) (fun i => ve_K L σ h b g (a :: u) q i))).symm

theorem sq_ml (x y : Q) : ∀ k, ChessWord.sq (ratR.mul x y) k = ratR.mul (ChessWord.sq x k) (ChessWord.sq y k)
  | 0 => rfl
  | k + 1 => by
    show ratR.mul (ChessWord.sq (ratR.mul x y) k) (ChessWord.sq (ratR.mul x y) k) = ratR.mul (ratR.mul _ _) (ratR.mul _ _)
    rw [sq_ml x y k]
    generalize ChessWord.sq x k = a
    generalize ChessWord.sq y k = c
    lib_ring

/-- the three words -/
def w1 (k : Nat) : List Bool := rp true 1 ++ rp false (rm 0 k)
def w0 (k : Nat) : List Bool := rp true 0 ++ rp false (p2 k)
def wa (k : Nat) : List Bool := rp true (p2 k) ++ rp false 0

theorem ln1 (k : Nat) : (w1 k).length = p2 k := by
  unfold w1
  rw [LinkSign.len_app, len_rp, len_rp]
  have a := ChessWord.rm_p 0 k
  rw [Nat.zero_add] at a
  exact a.symm
theorem ln0 (k : Nat) : (w0 k).length = p2 k := len_rp _ _
theorem lna (k : Nat) : (wa k).length = p2 k := by
  unfold wa
  rw [LinkSign.len_app, len_rp, len_rp]
  rfl

variable (n k : Nat) (hk : p2 k = n + 1)

include h0 hb hk in
/-- **the inequality for the normalised traces** -/
theorem ch_nt (q : Nat) :
    ratO.le (ratR.mul (ChessWord.sq (nt L n g σ (wh L σ h (fl b (w1 k) 0)) q) k) (nt L n g σ (wh L σ h (fl b (w0 k) 0)) q))
      (ratR.mul (nt L n g σ (wh L σ h (fl b (wa k) 0)) q) (ChessWord.sq (nt L n g σ (wh L σ h (fl b (w0 k) 0)) q) k)) := by
  obtain ⟨v, hv⟩ := wg_b L h h0 b hb
  have c := ChessTime.chess (L.1 * L.2.1 * L.2.2) (Sl L) q g (Ps L σ) (Ts L) (ps_lt L σ) (ts_lt L) (Wb L h b) v hv k
  rw [val_kn L σ h b g (w1 k) n ((ln1 k).trans hk) q, val_kn L σ h b g (w0 k) n ((ln0 k).trans hk) q, val_kn L σ h b g (wa k) n ((lna k).trans hk) q, sq_ml, sq_ml]
  have p0 : ratO.le ratR.zero (pr (fun _ => cfQ (od q)) (n + 1)) := (BoxDbl.pr_pos _ (BoxDbl.cf_pos _) (n + 1)).1
  have d := le_mulr _ _ _ (ratO.mul_nonneg _ _ (ChessWord.sq_nn _ p0 k) p0) c
  refine ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ ?_) (ratO.le_trans _ _ _ d (R2aAbs.leq ratR ratO _ _ ?_))
  · show ratR.mul (ratR.mul _ (ChessWord.sq (F (val (Sl L) (Kt (L.1 * L.2.1 * L.2.2) (Sl L) q g (Ps L σ) (Ts L) (Wb L h b))) 1 (rm 0 k)) k)) (ratR.mul _ (F (val (Sl L) (Kt (L.1 * L.2.1 * L.2.2) (Sl L) q g (Ps L σ) (Ts L) (Wb L h b))) 0 (p2 k))) = _
    generalize ChessWord.sq (F (val (Sl L) (Kt (L.1 * L.2.1 * L.2.2) (Sl L) q g (Ps L σ) (Ts L) (Wb L h b))) 1 (rm 0 k)) k = x
    generalize F (val (Sl L) (Kt (L.1 * L.2.1 * L.2.2) (Sl L) q g (Ps L σ) (Ts L) (Wb L h b))) 0 (p2 k) = y
    generalize ChessWord.sq (pr (fun _ => cfQ (od q)) (n + 1)) k = z
    generalize pr (fun _ => cfQ (od q)) (n + 1) = w
    lib_ring
  · show _ = ratR.mul (ratR.mul _ (F (val (Sl L) (Kt (L.1 * L.2.1 * L.2.2) (Sl L) q g (Ps L σ) (Ts L) (Wb L h b))) (p2 k) 0)) (ratR.mul _ (ChessWord.sq (F (val (Sl L) (Kt (L.1 * L.2.1 * L.2.2) (Sl L) q g (Ps L σ) (Ts L) (Wb L h b))) 0 (p2 k)) k))
    generalize ChessWord.sq (F (val (Sl L) (Kt (L.1 * L.2.1 * L.2.2) (Sl L) q g (Ps L σ) (Ts L) (Wb L h b))) 0 (p2 k)) k = x
    generalize F (val (Sl L) (Kt (L.1 * L.2.1 * L.2.2) (Sl L) q g (Ps L σ) (Ts L) (Wb L h b))) (p2 k) 0 = y
    generalize ChessWord.sq (pr (fun _ => cfQ (od q)) (n + 1)) k = z
    generalize pr (fun _ => cfQ (od q)) (n + 1) = w
    lib_ring

end

/-! ## the limit -/

theorem sq_bd (a : Sq) (ha : Bd a) : ∀ k, Bd (fun q => ChessWord.sq (a q) k)
  | 0 => ha
  | k + 1 => bd_mul _ _ (sq_bd a ha k) (sq_bd a ha k)

theorem sq_cl (a z : Sq) (ha : Eq2 a z) (bz : Bd z) : ∀ k, Eq2 (fun q => ChessWord.sq (a q) k) (fun q => ChessWord.sq (z q) k)
  | 0 => ha
  | k + 1 => mul_cl _ _ _ _ (sq_cl a z ha bz k) (sq_cl a z ha bz k) (sq_bd z bz k) (sq_bd z bz k)

theorem pm (x y : Q) (hx : Pos ratR ratO x) (hy : Pos ratR ratO y) : Pos ratR ratO (ratR.mul x y) := ⟨ratO.mul_nonneg _ _ hx.1 hy.1, fun e => hy.2 (by
  have i : ratR.mul x (invQ x) = ratR.one := mul_invQ x hx.2
  have a : ratR.mul (ratR.mul x (invQ x)) y = ratR.mul (invQ x) (ratR.mul x y) := by
    generalize invQ x = j
    lib_ring
  rw [i, e, ratR.one_mul] at a
  rw [a]
  generalize invQ x = j
  lib_ring)⟩

theorem sq_ps (x : Q) (hx : Pos ratR ratO x) : ∀ k, Pos ratR ratO (ChessWord.sq x k)
  | 0 => hx
  | k + 1 => pm _ _ (sq_ps x hx k) (sq_ps x hx k)

section
variable (h : Q)

theorem hp_ap (l' : Oz) : ∀ l : Oz, hp h (l ++ l') = ratR.mul (hp h l) (hp h l')
  | [] => (ratR.one_mul _).symm
  | e :: l => by
    show ratR.mul h (hp h (l ++ l')) = ratR.mul (ratR.mul h (hp h l)) (hp h l')
    rw [hp_ap l' l]
    exact (ratR.mul_assoc _ _ _).symm

theorem hp_ba (b : List (Tr × Nat)) (i j : Nat) : hp h (ba i b) = hp h (ba j b) := by
  induction b with
  | nil => rfl
  | cons e b ih => exact congrArg (ratR.mul h) ih

theorem hp_ps (hh : Pos ratR ratO h) : ∀ l : Oz, Pos ratR ratO (hp h l)
  | [] => LimLe.one_pos
  | _ :: l => pm _ _ hh (hp_ps hh l)

/-- m equal factors -/
def pn (x : Q) : Nat → Q
  | 0 => ratR.one
  | m + 1 => ratR.mul x (pn x m)

theorem pn_ad (x : Q) (m : Nat) : ∀ i, pn x (i + m) = ratR.mul (pn x i) (pn x m)
  | 0 => by
    rw [Nat.zero_add]
    exact (ratR.one_mul _).symm
  | i + 1 => by
    rw [Nat.succ_add]
    show ratR.mul x (pn x (i + m)) = ratR.mul (ratR.mul x (pn x i)) (pn x m)
    rw [pn_ad x m i]
    exact (ratR.mul_assoc _ _ _).symm

theorem pn_sq (x : Q) : ∀ k, pn x (p2 k) = ChessWord.sq x k
  | 0 => by
    show ratR.mul x ratR.one = x
    lib_ring
  | k + 1 => by
    show pn x (p2 k + p2 k) = ratR.mul (ChessWord.sq x k) (ChessWord.sq x k)
    rw [pn_ad, pn_sq x k]

theorem hp_fl (b : List (Tr × Nat)) : ∀ m j, hp h (fl b (rp true m) j) = pn (hp h (ba 0 b)) m
  | 0, _ => rfl
  | m + 1, j => by
    show hp h (ba j b ++ fl b (rp true m) (j + 1)) = ratR.mul (hp h (ba 0 b)) (pn (hp h (ba 0 b)) m)
    rw [hp_ap, hp_fl b m (j + 1), hp_ba h b j 0]
end

theorem fl_f (b : List (Tr × Nat)) : ∀ m j, fl b (rp false m) j = []
  | 0, _ => rfl
  | m + 1, j => fl_f b m (j + 1)

theorem oz_n : ∀ l : Oz, l ++ [] = l
  | [] => rfl
  | e :: l => congrArg (List.cons e) (oz_n l)

section
variable (L : Tr) (n : Nat) (b : List (Tr × Nat)) (hb : ∀ e, e ∈ b → In L e.1 ∧ e.2 < 3)

theorem ok_ba (j : Nat) (hj : j < n + 1) : ∀ b : List (Tr × Nat), (∀ e, e ∈ b → In L e.1 ∧ e.2 < 3) → OkS (bx L n) (ba j b)
  | [], _ => fun _ h => nomatch h
  | e :: b, hb => fun a ha => by
    have e1 := hb e (List.Mem.head _)
    cases ha with
    | head => exact ⟨⟨e1.1.1, e1.1.2.1, e1.1.2.2, hj⟩, p_mem e.2 e1.2⟩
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

variable (g : Q) (hg : ratO.le ratR.zero g) (σ : Tr → Nat × Nat → Q) (hσ : ∀ z p, ab ratR ratO (σ z p) ratR.one) (k : Nat) (hk : p2 k = n + 1)

/-- the insertion in the box -/
abbrev In' (l : Oz) : Sq := qd (bx L n) (sg4 L σ (fun _ => no)) (b2 g) l

include hb hg hσ hk in
/-- **the chessboard inequality in time in the box** -/
theorem box_chess : Le (fun q => ratR.mul (ChessWord.sq (In' L n g σ (ba 0 b) q) k) (In' L n g σ [] q))
    (fun q => ratR.mul (In' L n g σ (fl b (rp true (p2 k)) 0) q) (ChessWord.sq (In' L n g σ [] q) k)) := by
  obtain ⟨h, hh, h2⟩ := half ratR.one LimLe.one_pos
  have e1 : fl b (w1 k) 0 = ba 0 b := by
    show ba 0 b ++ fl b (rp false (rm 0 k)) 1 = ba 0 b
    rw [fl_f, oz_n]
  have e0 : fl b (w0 k) 0 = [] := fl_f b (p2 k) 0
  have ea : fl b (wa k) 0 = fl b (rp true (p2 k)) 0 := congrArg (fun w => fl b w 0) (ap_n _)
  have ok : ∀ w : List Bool, w.length = p2 k → OkS (bx L n) (fl b w 0) := fun w hw => ok_fl L n b hb w 0 (by
    rw [Nat.zero_add, hw, hk]
    exact Nat.le_refl _)
  have o1 := ok (w1 k) (ln1 k)
  have o0 := ok (w0 k) (ln0 k)
  have oa := ok (wa k) (lna k)
  have cl : ∀ w, OkS (bx L n) (fl b w 0) → Eq2 (nt L n g σ (wh L σ h (fl b w 0))) (bq L n g σ (Oh L n σ h (fl b w 0))) := fun w o =>
    box_cl L n g σ _ _ _ _ (fac L n σ h hh.1 h2 hσ _ o) hg hσ
  have bd : ∀ w, OkS (bx L n) (fl b w 0) → Bd (bq L n g σ (Oh L n σ h (fl b w 0))) := fun w o => bq_bd L n g σ hg hσ _ _ _ _ (fac L n σ h hh.1 h2 hσ _ o)
  have m := le_tr _ _ _ _ (ch_nt L σ h hh.1 b hb g n k hk)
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
  rw [k_d L n σ h g _ o1 q, k_d L n σ h g _ o0 q, k_d L n σ h g _ oa q, sq_ml, sq_ml, e1, e0, ea, hp_fl, pn_sq] at r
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
  · unfold In'
    generalize ChessWord.sq (hp h (ba 0 b)) k = x
    generalize ChessWord.sq (qd (bx L n) (sg4 L σ (fun _ => no)) (b2 g) (ba 0 b) q) k = y
    generalize qd (bx L n) (sg4 L σ (fun _ => no)) (b2 g) [] q = z
    lib_ring
  · refine congrArg (fun t => ratR.add t δ) ?_
    unfold In'
    generalize ChessWord.sq (hp h (ba 0 b)) k = x
    generalize qd (bx L n) (sg4 L σ (fun _ => no)) (b2 g) (fl b (rp true (p2 k)) 0) q = y
    generalize ChessWord.sq (qd (bx L n) (sg4 L σ (fun _ => no)) (b2 g) [] q) k = z
    lib_ring
end

end ChessBox
#print axioms ChessBox.kn_ext
#print axioms ChessBox.kw_kn
#print axioms ChessBox.len_rp
#print axioms ChessBox.bq_bd
#print axioms ChessBox.wh_ap
#print axioms ChessBox.wh_ba
#print axioms ChessBox.wh_f0
#print axioms ChessBox.wh_fl
#print axioms ChessBox.wg_b
#print axioms ChessBox.ve_K
#print axioms ChessBox.val_kn
#print axioms ChessBox.sq_ml
#print axioms ChessBox.ln1
#print axioms ChessBox.ln0
#print axioms ChessBox.lna
#print axioms ChessBox.ch_nt
#print axioms ChessBox.sq_bd
#print axioms ChessBox.sq_cl
#print axioms ChessBox.pm
#print axioms ChessBox.sq_ps
#print axioms ChessBox.hp_ap
#print axioms ChessBox.hp_ba
#print axioms ChessBox.hp_ps
#print axioms ChessBox.pn_ad
#print axioms ChessBox.pn_sq
#print axioms ChessBox.hp_fl
#print axioms ChessBox.fl_f
#print axioms ChessBox.oz_n
#print axioms ChessBox.ok_ba
#print axioms ChessBox.ok_fl
#print axioms ChessBox.box_chess
