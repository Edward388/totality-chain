/-
  T330 piece 3584. found/Pnp3584 -- H67 route (i), step 8f-6h: the blocks with no clock within the clocked bounds.
  With the tight call bound of Pnp3583, the body, round, call and copy-and-round blocks with no clock of Pnp3578-3582 run
  within exactly the step bounds of their clocked versions (Pnp3362, Pnp3366, Pnp3403, Pnp3400, Pnp3401) whenever
  pe e (|v| + 1) <= m: bodyT_run, roundT_run, callT_at, roundT_at, blkT_run. Here m is only a bound in the proof; the
  programs (bodyLD, roundAtD, roundBlkD, callAtD) do not contain it.
    * bodyT_run, roundT_run, callT_at, roundT_at, blkT_run.
  CIC dependence: none.
-/
import found.Pnp3583
import found.Pnp3582
namespace Found.Pnp3584
set_option autoImplicit false
open Found.Pnp3 (PE pe)
open Found.Pnp20 (Ins upd upd_same upd_other move revApp)
open Found.Pnp21 (Frag Runs runs_seq shift)
open Found.Pnp56 (beq_lt beq_gt)
open Found.Pnp59 (inpR)
open Found.Pnp67 (relocP)
open Found.Owf127 (maxR)
open Found.Owf129 (Sub)
open Found.Owf148 (mvR)
open Found.Owf169 (clrA rng)
open Found.Owf170 (callB)
open Found.Pnp3352 (CompRMD)
open Found.Pnp3362 (ne_reg)
open Found.Pnp3366 (foldS GoodF bodyB)
open Found.Pnp3578 (eD prepD_run)
open Found.Pnp3579 (BodyD)
open Found.Pnp3580 (bodyLD bodyD_of_sub bodyLD_len callAtD)
open Found.Pnp3581 (z1AD exAD roundAtD)
open Found.Pnp3582 (roundBlkD)
open Found.Pnp2360 (dupP)
open Found.Pnp2346 (memN)

/-- **one body with no clock within the clocked body bound.** -/
theorem bodyT_run (P : List Bool -> Prop) (F : List Ins) (e : PE) (h : List Bool -> List Bool) (hF : CompRMD P F e h)
    (prog : List Ins) (z s S T C Tc U m : Nat) (b : Bool)
    (hSs : S < s) (hTs : T < s) (hCs : C < s) (hTcs : Tc < s) (hUs : U < s)
    (hST : Nat.beq S T = false) (hSC : Nat.beq S C = false) (hSTc : Nat.beq S Tc = false) (hSU : Nat.beq S U = false)
    (hTC : Nat.beq T C = false) (hTTc : Nat.beq T Tc = false) (hTU : Nat.beq T U = false)
    (hCTc : Nat.beq C Tc = false) (hCU : Nat.beq C U = false) (hTcU : Nat.beq Tc U = false)
    (f1 : Frag prog z (move S T)) (f2 : Frag prog (z + 5) (move T (13 + s)))
    (f3 : Found.Pnp20.nthI prog (z + 10) = some (.push (13 + s) b))
    (hb : Frag prog (z + 11) (relocP s F))
    (hm1 : Frag prog (z + 11 + F.length) (move (16 + s) Tc))
    (hm2 : Frag prog (z + 11 + F.length + 5) (move Tc U))
    (hc : Sub prog (z + 11 + F.length + 10) (clrA (z + 11 + F.length + 10) (C :: rng s (maxR F + 17))))
    (f5 : Frag prog (eD z F) (move U T)) (f6 : Frag prog (eD z F + 5) (move T S))
    (v : List Bool) (hy : P (b :: v)) (hm : pe e (b :: v).length <= m)
    (x : Nat -> List Bool) (xS : x S = v) (xT : x T = []) (xC : x C = []) (xTc : x Tc = []) (xU : x U = [])
    (xs : forall d, x (d + s) = []) :
    Exists fun N => Exists fun R2 =>
      N <= ((3 * v.length + 1) + (3 * v.length + 1) + 1 + m) + callB (b :: v).length m (maxR F + 17) +
        ((3 * (h (b :: v)).length + 1) + (3 * (h (b :: v)).length + 1)) /\
      Runs prog N z x (eD z F + 10) R2 /\
      R2 S = h (b :: v) /\ R2 T = [] /\ R2 C = [] /\ R2 Tc = [] /\ R2 U = [] /\ (forall d, R2 (d + s) = []) /\
      (forall i, i < s -> Nat.beq i S = false -> Nat.beq i T = false -> Nat.beq i C = false -> Nat.beq i Tc = false ->
        Nat.beq i U = false -> R2 i = x i) := by
  have hTS := Found.Pnp70.nsym S T hST
  have hUT := Found.Pnp70.nsym T U hTU
  have bSY : Nat.beq S (13 + s) = false := beq_lt S (13 + s) (Nat.lt_of_lt_of_le hSs (Nat.le_add_left s 13))
  have bTY : Nat.beq T (13 + s) = false := beq_lt T (13 + s) (Nat.lt_of_lt_of_le hTs (Nat.le_add_left s 13))
  have hCS := Found.Pnp70.nsym S C hSC
  have hCT := Found.Pnp70.nsym T C hTC
  have xY : x (13 + s) = [] := xs 13
  have ⟨R, rR, RY, RS, RT, Ro⟩ := prepD_run prog z S T (13 + s) b f1 f2 f3 hST bTY bSY v x xS xT xY
  have RC : R C = [] := (Ro C hCS hCT (beq_lt C (13 + s) (Nat.lt_of_lt_of_le hCs (Nat.le_add_left s 13)))).trans xC
  have RTc : R Tc = [] := (Ro Tc (Found.Pnp70.nsym S Tc hSTc) (Found.Pnp70.nsym T Tc hTTc)
    (beq_lt Tc (13 + s) (Nat.lt_of_lt_of_le hTcs (Nat.le_add_left s 13)))).trans xTc
  have RU : R U = [] := (Ro U (Found.Pnp70.nsym S U hSU) (Found.Pnp70.nsym T U hTU)
    (beq_lt U (13 + s) (Nat.lt_of_lt_of_le hUs (Nat.le_add_left s 13)))).trans xU
  have Rin : forall i, R (i + s) = inpR (b :: v) i := by
    refine Found.Pnp3360.inp_ok R s (b :: v) RY ?_
    intro d hd
    have e13 : Nat.beq (d + s) (13 + s) = false := (Found.Pnp56.beq_add_r d 13 s).trans hd
    exact (Ro (d + s) (ne_reg d s S hSs) (ne_reg d s T hTs) e13).trans (xs d)
  have ⟨N, R', hN, rC, R'U, R's, R'C, R'o⟩ := Found.Pnp3583.callT_out P F e h hF prog (z + 11) C s Tc U hCs hTcs hUs hCTc hCU hTcU
    hb hm1 hm2 hc (b :: v) hy R Rin RC RTc RU
  have R'T : R' T = [] := (R'o T hTs hTC hTU).trans RT
  have R'S : R' S = [] := (R'o S hSs hSC hSU).trans RS
  have ⟨R1, r1, R1T, R1U, R1o⟩ := mvR prog (eD z F) U T f5 hUT (h (b :: v)) R' R'U R'T
  have R1S : R1 S = [] := (R1o S hSU hST).trans R'S
  have ⟨R2, r2, R2S, R2T, R2o⟩ := mvR prog (eD z F + 5) T S f6 hTS (revApp (h (b :: v)) []) R1 R1T R1S
  rw [Found.Owf147.len_revApp_nil] at r2
  refine Exists.intro ((3 * v.length + 1 + (3 * v.length + 1) + 1) + N + ((3 * (h (b :: v)).length + 1) + (3 * (h (b :: v)).length + 1)))
    (Exists.intro R2 (And.intro ?_ (And.intro ?_ ?_)))
  · exact Nat.add_le_add (Nat.add_le_add (Nat.le_add_right _ m) (Nat.le_trans hN (Found.Owf216.callB_m _ _ _ _ _ (Nat.le_refl _) hm))) (Nat.le_refl _)
  · have r01 := runs_seq prog _ _ z (z + 11) (eD z F) x R R' rR rC
    have r012 := runs_seq prog _ _ z (eD z F) (eD z F + 5) x R' R1 r01 r1
    have r0123 := runs_seq prog _ _ z (eD z F + 5) (eD z F + 5 + 5) x R1 R2 r012 r2
    have e5 : (3 * v.length + 1 + (3 * v.length + 1) + 1 + N + (3 * (h (b :: v)).length + 1) + (3 * (h (b :: v)).length + 1))
        = (3 * v.length + 1 + (3 * v.length + 1) + 1 + N + ((3 * (h (b :: v)).length + 1) + (3 * (h (b :: v)).length + 1))) :=
      Nat.add_assoc _ _ _
    rw [e5] at r0123
    exact r0123
  · refine And.intro (R2S.trans (Found.Owf125.rev_rev _)) (And.intro R2T ?_)
    have bUS := Found.Pnp70.nsym S U hSU
    have bTcS := Found.Pnp70.nsym S Tc hSTc
    have bTcT := Found.Pnp70.nsym T Tc hTTc
    refine And.intro ((R2o C hCT hCS).trans ((R1o C hCU hCT).trans R'C)) (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_)))
    · exact (R2o Tc bTcT bTcS).trans ((R1o Tc hTcU bTcT).trans ((R'o Tc hTcs (Found.Pnp70.nsym C Tc hCTc) hTcU).trans RTc))
    · exact (R2o U (Found.Pnp70.nsym T U hTU) bUS).trans R1U
    · intro d
      exact (R2o (d + s) (ne_reg d s T hTs) (ne_reg d s S hSs)).trans ((R1o (d + s) (ne_reg d s U hUs) (ne_reg d s T hTs)).trans (R's d))
    · intro i his hiS hiT hiC _ hiU
      have hiY : Nat.beq i (13 + s) = false := beq_lt i (13 + s) (Nat.lt_of_lt_of_le his (Nat.le_add_left s 13))
      exact (R2o i hiT hiS).trans ((R1o i hiU hiT).trans ((R'o i his hiC hiU).trans (Ro i hiS hiT hiY)))

/-- **one round with no clock within the clocked round bound.** -/
theorem roundT_run (P : List Bool -> Prop) (F : List Ins) (e : PE) (h : List Bool -> List Bool) (hF : CompRMD P F e h)
    (prog : List Ins) (z0 z1 o ex s S T C Tc U Tb m L : Nat)
    (hSs : S < s) (hTs : T < s) (hCs : C < s) (hTcs : Tc < s) (hUs : U < s) (hTbs : Tb < s)
    (hST : Nat.beq S T = false) (hSC : Nat.beq S C = false) (hSTc : Nat.beq S Tc = false) (hSU : Nat.beq S U = false)
    (hTC : Nat.beq T C = false) (hTTc : Nat.beq T Tc = false) (hTU : Nat.beq T U = false)
    (hCTc : Nat.beq C Tc = false) (hCU : Nat.beq C U = false) (hTcU : Nat.beq Tc U = false)
    (bTbS : Nat.beq Tb S = false) (bTbT : Nat.beq Tb T = false) (bTbC : Nat.beq Tb C = false)
    (bTbTc : Nat.beq Tb Tc = false) (bTbU : Nat.beq Tb U = false)
    (B0 : BodyD prog z0 s S T C Tc U F false) (B1 : BodyD prog z1 s S T C Tc U F true)
    (hpop : Found.Pnp20.nthI prog o = some (.pop Tb ex z0 z1))
    (hj0 : Found.Pnp20.nthI prog (eD z0 F + 10) = some (.jmp o))
    (hj1 : Found.Pnp20.nthI prog (eD z1 F + 10) = some (.jmp o))
    (v0 l0 : List Bool) (hG : GoodF P e h m L v0 l0) (x : Nat -> List Bool)
    (xS : x S = v0) (xTb : x Tb = l0) (xT : x T = []) (xC : x C = []) (xTc : x Tc = []) (xU : x U = [])
    (xs : forall d, x (d + s) = []) :
    Exists fun n => Exists fun y =>
      n <= (bodyB L m L (maxR F + 17) + 2) * l0.length + 1 /\ Runs prog n o x ex y /\
      y S = foldS h v0 l0 /\ y Tb = [] /\ y T = [] /\ y C = [] /\ y Tc = [] /\ y U = [] /\ (forall d, y (d + s) = []) /\
      (forall i, i < s -> Nat.beq i S = false -> Nat.beq i T = false -> Nat.beq i C = false -> Nat.beq i Tc = false ->
        Nat.beq i U = false -> Nat.beq i Tb = false -> y i = x i) := by
  have bSTb := Found.Pnp70.nsym Tb S bTbS
  have bTTb := Found.Pnp70.nsym Tb T bTbT
  have bCTb := Found.Pnp70.nsym Tb C bTbC
  have bTcTb := Found.Pnp70.nsym Tb Tc bTbTc
  have bUTb := Found.Pnp70.nsym Tb U bTbU
  have key := Found.Pnp3364.loopG_run Tb
    (fun l y => Exists fun v => y S = v /\ foldS h v l = foldS h v0 l0 /\ GoodF P e h m L v l /\ y Tb = l /\
      y T = [] /\ y C = [] /\ y Tc = [] /\ y U = [] /\ (forall d, y (d + s) = []) /\
      (forall i, i < s -> Nat.beq i S = false -> Nat.beq i T = false -> Nat.beq i C = false -> Nat.beq i Tc = false ->
        Nat.beq i U = false -> Nat.beq i Tb = false -> y i = x i))
    prog o z0 z1 (eD z0 F + 10) (eD z1 F + 10) ex (bodyB L m L (maxR F + 17)) hpop hj0 hj1
    (by
      intro b l y hI hy
      have ⟨v, yS, hf, hg, _, yT, yC, yTc, yU, ys, yo⟩ := hI
      have ⟨hP, hm, hvL, hhL, hg'⟩ := hg
      have hBb : BodyD prog (cond b z1 z0) s S T C Tc U F b := by
        cases b with
        | false => exact B0
        | true => exact B1
      have ⟨f1, f2, f3, hb, hm1, hm2, hc, f5, f6⟩ := hBb
      have ⟨N, R2, hN, rr, R2S, R2T, R2C, R2Tc, R2U, R2s, R2o⟩ := bodyT_run P F e h hF prog (cond b z1 z0)
        s S T C Tc U m b hSs hTs hCs hTcs hUs hST hSC hSTc hSU hTC hTTc hTU hCTc hCU hTcU f1 f2 f3 hb hm1 hm2 hc f5 f6
        v hP hm (upd y Tb l) ((upd_other y Tb S l bSTb).trans yS) ((upd_other y Tb T l bTTb).trans yT)
        ((upd_other y Tb C l bCTb).trans yC) ((upd_other y Tb Tc l bTcTb).trans yTc) ((upd_other y Tb U l bUTb).trans yU)
        (fun d => (upd_other y Tb (d + s) l (Found.Pnp3362.ne_reg d s Tb hTbs)).trans (ys d))
      have he : eD (cond b z1 z0) F + 10 = cond b (eD z1 F + 10) (eD z0 F + 10) := by
        cases b with
        | false => rfl
        | true => rfl
      have R2Tb : R2 Tb = l := (R2o Tb hTbs bTbS bTbT bTbC bTbTc bTbU).trans (upd_same y Tb l)
      refine Exists.intro N (Exists.intro R2 (And.intro (Nat.le_trans hN (Found.Pnp3366.body_le _ _ L m _ hvL hhL))
        (And.intro (he ▸ rr) (And.intro ?_ R2Tb))))
      refine Exists.intro (h (b :: v)) (And.intro R2S (And.intro hf (And.intro hg' (And.intro R2Tb
        (And.intro R2T (And.intro R2C (And.intro R2Tc (And.intro R2U (And.intro R2s ?_)))))))))
      intro i his hiS hiT hiC hiTc hiU hiTb
      exact (R2o i his hiS hiT hiC hiTc hiU).trans ((upd_other y Tb i l hiTb).trans (yo i his hiS hiT hiC hiTc hiU hiTb)))
    l0 x (Exists.intro v0 (And.intro xS (And.intro rfl (And.intro hG (And.intro xTb (And.intro xT (And.intro xC
      (And.intro xTc (And.intro xU (And.intro xs (fun _ _ _ _ _ _ _ _ => rfl))))))))))) xTb
  have ⟨n, y, hn, r, v, yS, hf, _, yTb, yT, yC, yTc, yU, ys, yo⟩ := key
  exact Exists.intro n (Exists.intro y (And.intro hn (And.intro r (And.intro (yS.trans hf) (And.intro yTb
    (And.intro yT (And.intro yC (And.intro yTc (And.intro yU (And.intro ys yo))))))))))

/-- **the call block with no clock within the clocked call bound.** -/
theorem callT_at (P : List Bool -> Prop) (F : List Ins) (e : PE) (h : List Bool -> List Bool) (hF : CompRMD P F e h)
    (prog : List Ins) (z s S T C Tc U m : Nat) (hsub : Sub prog z (callAtD z s S T C Tc U F))
    (hSs : S < s) (hTs : T < s) (hCs : C < s) (hTcs : Tc < s) (hUs : U < s)
    (hST : Nat.beq S T = false) (hSC : Nat.beq S C = false) (hSTc : Nat.beq S Tc = false) (hSU : Nat.beq S U = false)
    (hTC : Nat.beq T C = false) (hTTc : Nat.beq T Tc = false) (hTU : Nat.beq T U = false)
    (hCTc : Nat.beq C Tc = false) (hCU : Nat.beq C U = false) (hTcU : Nat.beq Tc U = false)
    (v : List Bool) (hy : P (false :: v)) (hm : pe e (false :: v).length <= m)
    (x : Nat -> List Bool) (xS : x S = v) (xT : x T = []) (xC : x C = []) (xTc : x Tc = []) (xU : x U = [])
    (xs : forall d, x (d + s) = []) :
    Exists fun N => Exists fun R2 =>
      N <= ((3 * v.length + 1) + (3 * v.length + 1) + 1 + m) + callB (false :: v).length m (maxR F + 17) +
        ((3 * (h (false :: v)).length + 1) + (3 * (h (false :: v)).length + 1)) + 1 /\
      Runs prog N z x (eD z F + 11) R2 /\
      R2 S = h (false :: v) /\ R2 T = [] /\ R2 C = [] /\ R2 Tc = [] /\ R2 U = [] /\ (forall d, R2 (d + s) = []) /\
      (forall i, i < s -> Nat.beq i S = false -> Nat.beq i T = false -> Nat.beq i C = false -> Nat.beq i Tc = false ->
        Nat.beq i U = false -> R2 i = x i) := by
  have ⟨⟨f1, f2, f3, hb, hm1, hm2, hc, f5, f6⟩, hj⟩ := bodyD_of_sub prog _ z s S T C Tc U F false hsub
  have ⟨N, R2, hN, hR, r1, r2, r3, r4, r5, r6, r7⟩ := bodyT_run P F e h hF prog z s S T C Tc U m false
    hSs hTs hCs hTcs hUs hST hSC hSTc hSU hTC hTTc hTU hCTc hCU hTcU f1 f2 f3 hb hm1 hm2 hc f5 f6 v hy hm x xS xT xC
    xTc xU xs
  exact ⟨N + 1, R2, Nat.add_le_add_right hN 1,
    runs_seq prog N 1 z (eD z F + 10) (eD z F + 11) x R2 R2 hR (Found.Pnp2869.run1_jmp prog _ _ hj R2),
    r1, r2, r3, r4, r5, r6, r7⟩

/-- **the round with no clock at any address within the clocked bound.** -/
theorem roundT_at (P : List Bool -> Prop) (F : List Ins) (e : PE) (h : List Bool -> List Bool) (hF : CompRMD P F e h)
    (prog : List Ins) (o s S T C Tc U Tb m L : Nat) (hsub : Sub prog o (roundAtD o s S T C Tc U Tb F))
    (hSs : S < s) (hTs : T < s) (hCs : C < s) (hTcs : Tc < s) (hUs : U < s) (hTbs : Tb < s)
    (hST : Nat.beq S T = false) (hSC : Nat.beq S C = false) (hSTc : Nat.beq S Tc = false) (hSU : Nat.beq S U = false)
    (hTC : Nat.beq T C = false) (hTTc : Nat.beq T Tc = false) (hTU : Nat.beq T U = false)
    (hCTc : Nat.beq C Tc = false) (hCU : Nat.beq C U = false) (hTcU : Nat.beq Tc U = false)
    (bTbS : Nat.beq Tb S = false) (bTbT : Nat.beq Tb T = false) (bTbC : Nat.beq Tb C = false)
    (bTbTc : Nat.beq Tb Tc = false) (bTbU : Nat.beq Tb U = false)
    (v0 l0 : List Bool) (hG : GoodF P e h m L v0 l0) (x : Nat -> List Bool)
    (xS : x S = v0) (xTb : x Tb = l0) (xT : x T = []) (xC : x C = []) (xTc : x Tc = []) (xU : x U = [])
    (xs : forall d, x (d + s) = []) :
    Exists fun n => Exists fun y =>
      n <= (bodyB L m L (maxR F + 17) + 2) * l0.length + 1 /\ Runs prog n o x (exAD o F) y /\
      y S = foldS h v0 l0 /\ y Tb = [] /\ y T = [] /\ y C = [] /\ y Tc = [] /\ y U = [] /\ (forall d, y (d + s) = []) /\
      (forall i, i < s -> Nat.beq i S = false -> Nat.beq i T = false -> Nat.beq i C = false -> Nat.beq i Tc = false ->
        Nat.beq i U = false -> Nat.beq i Tb = false -> y i = x i) := by
  have hpop : Found.Pnp20.nthI prog o = some (.pop Tb (exAD o F) (o + 1) (z1AD o F)) := hsub 0 _ rfl
  have hrest : Sub prog (o + 1) (bodyLD o (o + 1) s S T C Tc U F false ++ bodyLD o (z1AD o F) s S T C Tc U F true) :=
    Found.Owf129.sub_app_r prog o [.pop Tb (exAD o F) (o + 1) (z1AD o F)] _ hsub
  have h0 := Found.Owf129.sub_app_l prog (o + 1) _ _ hrest
  have h1 := Found.Owf129.sub_app_r prog (o + 1) _ _ hrest
  rw [bodyLD_len o (o + 1) s S T C Tc U F false] at h1
  have b0 := bodyD_of_sub prog o (o + 1) s S T C Tc U F false h0
  have b1 := bodyD_of_sub prog o (z1AD o F) s S T C Tc U F true h1
  exact roundT_run P F e h hF prog (o + 1) (z1AD o F) o (exAD o F) s S T C Tc U Tb m L
    hSs hTs hCs hTcs hUs hTbs hST hSC hSTc hSU hTC hTTc hTU hCTc hCU hTcU bTbS bTbT bTbC bTbTc bTbU
    b0.1 b1.1 hpop b0.2 b1.2 v0 l0 hG x xS xTb xT xC xTc xU xs

/-- **copy and round with no clock within the clocked bound.** -/
theorem blkT_run (P : List Bool -> Prop) (F : List Ins) (e : PE) (h : List Bool -> List Bool) (hF : CompRMD P F e h)
    (prog : List Ins) (o Tsrc T1 T2 s S T C Tc U Tb m L : Nat)
    (hsub : Sub prog o (roundBlkD o Tsrc T1 T2 s S T C Tc U Tb F))
    (hSs : S < s) (hTs : T < s) (hCs : C < s) (hTcs : Tc < s) (hUs : U < s) (hTbs : Tb < s)
    (hST : Nat.beq S T = false) (hSC : Nat.beq S C = false) (hSTc : Nat.beq S Tc = false) (hSU : Nat.beq S U = false)
    (hTC : Nat.beq T C = false) (hTTc : Nat.beq T Tc = false) (hTU : Nat.beq T U = false)
    (hCTc : Nat.beq C Tc = false) (hCU : Nat.beq C U = false) (hTcU : Nat.beq Tc U = false)
    (bTbS : Nat.beq Tb S = false) (bTbT : Nat.beq Tb T = false) (bTbC : Nat.beq Tb C = false)
    (bTbTc : Nat.beq Tb Tc = false) (bTbU : Nat.beq Tb U = false)
    (d1 : Nat.beq Tsrc Tb = false) (d2 : Nat.beq Tsrc T1 = false) (d3 : Nat.beq Tsrc T2 = false)
    (d4 : Nat.beq Tb T1 = false) (d5 : Nat.beq Tb T2 = false) (d6 : Nat.beq T1 T2 = false)
    (mS : memN S [Tsrc, Tb, T1, T2] = false) (mT : memN T [Tsrc, Tb, T1, T2] = false)
    (mC : memN C [Tsrc, Tb, T1, T2] = false) (mTc : memN Tc [Tsrc, Tb, T1, T2] = false)
    (mU : memN U [Tsrc, Tb, T1, T2] = false) (ms : forall d, memN (d + s) [Tsrc, Tb, T1, T2] = false)
    (rS : Nat.beq Tsrc S = false) (rT : Nat.beq Tsrc T = false) (rC : Nat.beq Tsrc C = false)
    (rTc : Nat.beq Tsrc Tc = false) (rU : Nat.beq Tsrc U = false) (hsrc : Tsrc < s)
    (v0 : List Bool) (x : Nat -> List Bool) (hG : GoodF P e h m L v0 (x Tsrc))
    (xS : x S = v0) (xTb : x Tb = []) (xT1 : x T1 = []) (xT2 : x T2 = []) (xT : x T = []) (xC : x C = [])
    (xTc : x Tc = []) (xU : x U = []) (xs : forall d, x (d + s) = []) :
    Exists fun n => Exists fun y =>
      n <= 10 * (x Tsrc).length + 3 + ((bodyB L m L (maxR F + 17) + 2) * (x Tsrc).length + 1) /\
      Runs prog n o x (exAD (o + 17) F) y /\ y S = foldS h v0 (x Tsrc) /\ y Tsrc = x Tsrc /\ y Tb = [] /\
      y T = [] /\ y C = [] /\ y Tc = [] /\ y U = [] /\ (forall d, y (d + s) = []) := by
  have ⟨y1, R1, a1, b1, t1, t2, k1⟩ := Found.Pnp2360.dup_run prog o Tsrc Tb T1 T2
    (Found.Pnp3401.frag_of prog o _ _ hsub) d1 d2 d3 d4 d5 d6 x xT1 xT2
  have hsub2 : Sub prog (o + 17) (roundAtD (o + 17) s S T C Tc U Tb F) := by
    have := Found.Owf129.sub_app_r prog o _ _ hsub
    rw [Found.Pnp3088.map_len, Found.Pnp3401.len_dup] at this
    exact this
  have b1' : y1 Tb = x Tsrc := by rw [b1, xTb, Found.Pnp2360.app_nil2]
  have ⟨n, y, hn, R2, yS, yTb, yT, yC, yTc, yU, ys, yk⟩ := roundT_at P F e h hF prog (o + 17) s S T C Tc U Tb
    m L hsub2 hSs hTs hCs hTcs hUs hTbs hST hSC hSTc hSU hTC hTTc hTU hCTc hCU hTcU bTbS bTbT bTbC bTbTc bTbU v0 (x Tsrc)
    hG y1 ((k1 S mS).trans xS) b1' ((k1 T mT).trans xT) ((k1 C mC).trans xC) ((k1 Tc mTc).trans xTc)
    ((k1 U mU).trans xU) (fun d => (k1 (d + s) (ms d)).trans (xs d))
  refine ⟨10 * (x Tsrc).length + 3 + n, y, Nat.add_le_add_left hn _, runs_seq prog _ _ o (o + 17) _ x y1 y R1 R2, yS,
    ?_, yTb, yT, yC, yTc, yU, ys⟩
  rw [yk Tsrc hsrc rS rT rC rTc rU d1, a1]

end Found.Pnp3584

#print axioms Found.Pnp3584.bodyT_run
#print axioms Found.Pnp3584.roundT_run
#print axioms Found.Pnp3584.callT_at
#print axioms Found.Pnp3584.roundT_at
#print axioms Found.Pnp3584.blkT_run
