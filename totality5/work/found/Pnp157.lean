/-
  T330 piece 157. found/Pnp157 -- the counting form of the matching switching lemma for
  restrictions extending a base restriction b (proof complexity ladder, step 3: the layer
  induction).

  hyb_codeX: as Pnp153.hyb_code, and the hybrid g agrees with rho on every pigeon matched by
  rho (the new pairs sit on free pigeons), so g extends b whenever rho does. With l + m = N:
      #{rho extending b with l pairs, bad}
        <= sum over k <= m of cntRx N b (l + k) * [s <= 2k] * |codeM w s| * |codeA K s|
  (switch_countX), the same charging as Pnp154 restricted to extensions of b.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp156

namespace Found.Pnp157

open Found.Pnp65 (anyI anyI_true anyI_false)
open Found.Pnp115 (Pw mem_cons_cases beq_eq beq_self anyL anyL_true)
open Found.Pnp116 (mem_app mem_app_l mem_app_r anyL_ex)
open Found.Pnp123 (Dist)
open Found.Pnp124 (allSeq rng mem_rng mem_rng_of rng_dist extF extF_at allSeq_rng)
open Found.Pnp125 (blt_of_lt lt_of_blt)
open Found.Pnp131 (anyI_none)
open Found.Pnp133 (Cons Compat Mt compat_mono)
open Found.Pnp136 (brs)
open Found.Pnp137 (br_mt)
open Found.Pnp139 (bsel)
open Found.Pnp141 (filt mem_filt filt_mem dist_filt not_not_used ct ct_wf consB)
open Found.Pnp142 (and_l)
open Found.Pnp143 (tp mem_tp tp_mem tp_mt)
open Found.Pnp144 (mB freeH inR injB_inj inR_ext exists_agree)
open Found.Pnp145 (extF_ne)
open Found.Pnp146 (diffP rmap mem_diffP matchedB dec)
open Found.Pnp149 (InU vx pair_eq free_of_cons consB_true SP HC)
open Found.Pnp150 (exists_code res_unfold do_unfold)
open Found.Pnp152 (upd upd_in upd_other tp_hyb_l tp_hyb_r tp_hyb_S FVof fv_cover)
open Found.Pnp153 (PgU HlU unm_pig unm_hole hU inU_range br_mtU upd_lt pw_holes)

theorem hyb_codeX (N l w s : Nat) (F : List (List (Nat × Nat)))
    (hFt : forall t, t ∈ F -> Compat t t /\ Pw (fun a c : Nat × Nat => Not (a.1 = c.1)) t /\ t.length <= w)
    (hFr : forall t, t ∈ F -> forall a, a ∈ t -> a.1 < N + 1 /\ a.2 < N)
    (rho : Nat -> Nat) (hA : rho ∈ allSeq (N + 1) (N + 1)) (hR : inR N l rho = true)
    (x : List (Nat × Nat) × Bool) (hx : x ∈ brs (ct (PgU N rho) (HlU N rho) (rmap (tp N rho (N + 1)) F) []))
    (hs : s <= x.1.length) :
    Exists fun k => Exists fun g => g ∈ allSeq (N + 1) (N + 1) /\ (forall i, i < N + 1 -> mB N rho i = true -> g i = rho i) /\ inR N (l + k) g = true /\ s <= k + k /\
      Exists fun masks : List (List Nat) => Exists fun ans : List Nat =>
        masks.length <= s /\ (forall mk, mk ∈ masks -> mk.length <= w /\ forall c, c ∈ mk -> c < 3) /\
        ans.length = s /\ (forall a, a ∈ ans -> a < w + w + (FVof N g).length) /\
        (forall c, c ∈ dec F (FVof N g) masks (tp N g (N + 1)) [] ans s -> c ∈ tp N rho (N + 1)) /\
        (forall c, c ∈ tp N rho (N + 1) -> c ∈ dec F (FVof N g) masks (tp N g (N + 1)) [] ans s) := by
  have inj := injB_inj N rho (and_l hR)
  have hr : Compat (tp N rho (N + 1)) (tp N rho (N + 1)) := (tp_mt N rho inj).cons
  have ⟨S, hSF, hSP, hall⟩ := res_unfold _ _ _ F w [] s
    (exists_code (PgU N rho) (HlU N rho) (tp N rho (N + 1)) F w hr (hU N rho) hFt x hx (br_mtU N rho F hFr x hx) s hs)
  -- the new pairs
  have hSr : forall c, c ∈ S -> c.1 < N + 1 /\ c.2 < N := fun c hc => by
    have ⟨t, ht⟩ := hSF c hc
    exact hFr t ht.1 c ht.2
  have hfree : forall c, c ∈ S -> mB N rho c.1 = false := fun c hc =>
    unm_pig N rho c.1 (hSP.1 c hc (true, c.1) (List.Mem.head _)).2 (hSr c hc).1
  have hfh : forall c, c ∈ S -> freeH N rho c.2 = true := fun c hc =>
    unm_hole N rho c.2 (hSP.1 c hc (false, c.2) (List.Mem.tail _ (List.Mem.head _))).2
  have hSS : Compat S S := compat_mono _ _ S S hSP.2.1 (fun c hc => mem_app_l c _ S hc) (fun c hc => mem_app_l c _ S hc)
  have hin := upd_in N l rho hR S (fun c hc => And.intro (hSr c hc).1 (And.intro (hSr c hc).2
    (And.intro (hfree c hc) (hfh c hc)))) hSP.2.2 (pw_holes S hSS hSP.2.2)
  have ⟨g, hgA, hag⟩ := exists_agree (N + 1) (upd rho S) (N + 1)
    (upd_lt N rho (fun y hy => allSeq_rng (N + 1) (N + 1) rho hA y hy) S
      (fun d hd => Nat.lt_succ_of_lt (hSr d hd).2))
  have hgR : inR N (l + S.length) g = true := (inR_ext N (l + S.length) g (upd rho S) hag).trans hin
  have pres : forall i, i < N + 1 -> mB N rho i = true -> g i = rho i := fun i hi hm =>
    (hag i hi).trans (upd_other rho i S (fun d hd e => by
      rw [e, hfree d hd] at hm
      exact Bool.noConfusion hm))
  -- the hybrid satisfies HC with the free vertices of g
  have hHC : HC (PgU N rho) (HlU N rho) (tp N rho (N + 1)) [] S (FVof N g) (tp N g (N + 1)) := by
    refine And.intro ?_ (And.intro ?_ (And.intro (fun _ h => nomatch h) (And.intro ?_ ?_)))
    · intro c hc
      cases tp_hyb_l N rho g S hSP.2.2 hag c hc with
      | inl h1 => exact Or.inl h1
      | inr h2 => exact Or.inr (Or.inr h2)
    · exact fun c hc => tp_hyb_r N rho g S hfree hag c hc
    · exact fun c hc => tp_hyb_S N rho g S hSP.2.2 hSr hag c hc
    · intro v hv hm
      exact fv_cover N g v (inU_range N rho v hv) hm
  have ⟨masks, ans, hl, hml, hbd, hab, hmk, hd1, hd2⟩ := do_unfold F _ _ w [] S s _ (hall _ _ hHC)
  exact Exists.intro S.length (Exists.intro g (And.intro hgA (And.intro pres (And.intro hgR (And.intro hbd
    (Exists.intro masks (Exists.intro ans (And.intro hml (And.intro hmk (And.intro hl
      (And.intro hab (And.intro hd1 hd2))))))))))))


/-! The charge for restrictions extending a base b. -/

open Found.Pnp65 (bv)
open Found.Pnp115 (lsum lsum_le one_mul')
open Found.Pnp118 (ble_le le_ble)
open Found.Pnp124 (lsum_const_eq lsum_mul_r)
open Found.Pnp145 (cntR bv_and lsum_congr)
open Found.Pnp151 (codeM codeA masks_mem ans_mem lsum_ge_mem lsum_witness)
open Found.Pnp154 (fv_bound eqS eqS_of uniq badB Dc swap_le ar3)
open Found.Pnp156 (extB inRx cntRx extB_get extB_of)

def cgX (N : Nat) (b : Nat -> Nat) (l s k : Nat) (g : Nat -> Nat) : Bool := inRx N b (l + k) g && Nat.ble s (k + k)

def TmX (N : Nat) (b : Nat -> Nat) (l s : Nat) (F : List (List (Nat × Nat))) (rho : Nat -> Nat) (k : Nat)
    (g : Nat -> Nat) (mk : List (List Nat)) (a : List Nat) : Nat :=
  bv (cgX N b l s k g && eqS (tp N rho (N + 1)) (Dc N s F g mk a))

theorem bad_witX (N l m w s : Nat) (b : Nat -> Nat) (hlm : l + m = N) (F : List (List (Nat × Nat)))
    (hFt : forall t, t ∈ F -> Compat t t /\ Pw (fun a c : Nat × Nat => Not (a.1 = c.1)) t /\ t.length <= w)
    (hFr : forall t, t ∈ F -> forall a, a ∈ t -> a.1 < N + 1 /\ a.2 < N) :
    lsum (fun rho => bv (inRx N b l rho && badB N s F rho)) (allSeq (N + 1) (N + 1)) <=
    lsum (fun rho => lsum (fun k => lsum (fun g => lsum (fun mk => lsum (fun a => TmX N b l s F rho k g mk a)
      (codeA (w + w + (m + 1 + m)) s)) (codeM w s)) (allSeq (N + 1) (N + 1))) (rng (m + 1))) (allSeq (N + 1) (N + 1)) :=
  lsum_witness (fun rho => inRx N b l rho && badB N s F rho)
    (fun rho k => lsum (fun g => lsum (fun mk => lsum (fun a => TmX N b l s F rho k g mk a)
      (codeA (w + w + (m + 1 + m)) s)) (codeM w s)) (allSeq (N + 1) (N + 1)))
    (allSeq (N + 1) (N + 1)) (rng (m + 1)) (fun rho hr hb => by
      have hRx : inRx N b l rho = true := and_l hb
      have hR : inR N l rho = true := and_l hRx
      have hxt : extB N b rho = true := Found.Pnp142.and_r hRx
      have hbad : badB N s F rho = true := Found.Pnp142.and_r hb
      have ⟨x, hx⟩ := anyL_ex _ _ hbad
      have hs : s <= x.1.length := ble_le _ _ hx.2
      have ⟨k, g, hgA, pres, hgR, hsk, masks, ans, hml, hmk, hl, hab, hd1, hd2⟩ :=
        hyb_codeX N l w s F hFt hFr rho hr hR x hx.1 hs
      have gx : extB N b g = true := extB_of N b g (fun y hy hby => by
        have ry : rho y = b y := extB_get N b rho hxt y hy hby
        have my : mB N rho y = true := by
          show Nat.blt (rho y) N = true
          rw [ry]
          exact hby
        exact (pres y hy my).trans ry)
      have fb := fv_bound N l m k hlm g hgR
      have hA : ans ∈ codeA (w + w + (m + 1 + m)) s :=
        ans_mem _ s ans hl (fun a ha => Nat.lt_of_lt_of_le (hab a ha) (Nat.add_le_add_left fb.2 (w + w)))
      have hM : masks ∈ codeM w s := masks_mem w s masks hml hmk
      have gR : inRx N b (l + k) g = true := by
        show (inR N (l + k) g && extB N b g) = true
        rw [hgR, gx]
        try rfl
      have ec : (cgX N b l s k g && eqS (tp N rho (N + 1)) (Dc N s F g masks ans)) = true := by
        show ((inRx N b (l + k) g && Nat.ble s (k + k)) && eqS (tp N rho (N + 1)) (Dc N s F g masks ans)) = true
        rw [gR, le_ble s (k + k) hsk, eqS_of (tp N rho (N + 1)) (Dc N s F g masks ans) hd2 hd1]
        try rfl
      have t1 : 1 <= TmX N b l s F rho k g masks ans := Nat.le_of_eq (congrArg bv ec).symm
      have t2 := lsum_ge_mem (fun a => TmX N b l s F rho k g masks a) (codeA (w + w + (m + 1 + m)) s) ans hA
      have t3 := lsum_ge_mem (fun mk => lsum (fun a => TmX N b l s F rho k g mk a) (codeA (w + w + (m + 1 + m)) s))
        (codeM w s) masks hM
      have t4 := lsum_ge_mem (fun g => lsum (fun mk => lsum (fun a => TmX N b l s F rho k g mk a)
        (codeA (w + w + (m + 1 + m)) s)) (codeM w s)) (allSeq (N + 1) (N + 1)) g hgA
      exact Exists.intro k (And.intro (mem_rng_of (m + 1) k (Nat.lt_succ_of_le fb.1))
        (Nat.le_trans t1 (Nat.le_trans t2 (Nat.le_trans t3 t4)))))

theorem tm_sumX (N : Nat) (b : Nat -> Nat) (l s : Nat) (F : List (List (Nat × Nat))) (k : Nat) (g : Nat -> Nat)
    (mk : List (List Nat)) (a : List Nat) :
    lsum (fun rho => TmX N b l s F rho k g mk a) (allSeq (N + 1) (N + 1)) <= bv (cgX N b l s k g) := by
  have e : lsum (fun rho => TmX N b l s F rho k g mk a) (allSeq (N + 1) (N + 1)) =
      lsum (fun rho => bv (eqS (tp N rho (N + 1)) (Dc N s F g mk a)) * bv (cgX N b l s k g)) (allSeq (N + 1) (N + 1)) :=
    lsum_congr _ _ _ (fun rho _ =>
      (bv_and (cgX N b l s k g) (eqS (tp N rho (N + 1)) (Dc N s F g mk a))).trans (Nat.mul_comm _ _))
  rw [e, lsum_mul_r]
  exact Nat.le_trans (Nat.mul_le_mul_right _ (uniq N _)) (Nat.le_of_eq (one_mul' _))

theorem per_kX (N : Nat) (b : Nat -> Nat) (l s : Nat) (F : List (List (Nat × Nat))) (k : Nat)
    (M : List (List (List Nat))) (A : List (List Nat)) :
    lsum (fun rho => lsum (fun g => lsum (fun mk => lsum (fun a => TmX N b l s F rho k g mk a) A) M)
      (allSeq (N + 1) (N + 1))) (allSeq (N + 1) (N + 1)) <=
      cntRx N b (l + k) * bv (Nat.ble s (k + k)) * (M.length * A.length) := by
  have hA : forall g mk, lsum (fun rho => lsum (fun a => TmX N b l s F rho k g mk a) A) (allSeq (N + 1) (N + 1)) <=
      A.length * bv (cgX N b l s k g) := fun g mk =>
    Nat.le_trans (swap_le (fun rho a => TmX N b l s F rho k g mk a) (allSeq (N + 1) (N + 1)) A
      (fun _ => bv (cgX N b l s k g)) (fun a _ => tm_sumX N b l s F k g mk a)) (Nat.le_of_eq (lsum_const_eq _ A))
  have hM : forall g, lsum (fun rho => lsum (fun mk => lsum (fun a => TmX N b l s F rho k g mk a) A) M)
      (allSeq (N + 1) (N + 1)) <= M.length * (A.length * bv (cgX N b l s k g)) := fun g =>
    Nat.le_trans (swap_le (fun rho mk => lsum (fun a => TmX N b l s F rho k g mk a) A) (allSeq (N + 1) (N + 1)) M
      (fun _ => A.length * bv (cgX N b l s k g)) (fun mk _ => hA g mk)) (Nat.le_of_eq (lsum_const_eq _ M))
  have hG := swap_le (fun rho g => lsum (fun mk => lsum (fun a => TmX N b l s F rho k g mk a) A) M)
    (allSeq (N + 1) (N + 1)) (allSeq (N + 1) (N + 1)) (fun g => M.length * (A.length * bv (cgX N b l s k g)))
    (fun g _ => hM g)
  have e1 : lsum (fun g => M.length * (A.length * bv (cgX N b l s k g))) (allSeq (N + 1) (N + 1)) =
      lsum (fun g => bv (cgX N b l s k g) * (M.length * A.length)) (allSeq (N + 1) (N + 1)) :=
    lsum_congr _ _ _ (fun g _ => ar3 _ _ _)
  have e3 : lsum (fun g => bv (cgX N b l s k g)) (allSeq (N + 1) (N + 1)) =
      lsum (fun g => bv (inRx N b (l + k) g) * bv (Nat.ble s (k + k))) (allSeq (N + 1) (N + 1)) :=
    lsum_congr _ _ _ (fun g _ => bv_and (inRx N b (l + k) g) (Nat.ble s (k + k)))
  have e2 := e3.trans (lsum_mul_r (fun g => bv (inRx N b (l + k) g)) (bv (Nat.ble s (k + k))) (allSeq (N + 1) (N + 1)))
  exact Nat.le_trans hG (Nat.le_of_eq (e1.trans ((lsum_mul_r (fun g => bv (cgX N b l s k g)) (M.length * A.length)
    (allSeq (N + 1) (N + 1))).trans (congrArg (fun z => z * (M.length * A.length)) e2))))

/-- The counting form of the matching switching lemma for extensions of a base restriction b. -/
theorem switch_countX (N l m w s : Nat) (b : Nat -> Nat) (hlm : l + m = N) (F : List (List (Nat × Nat)))
    (hFt : forall t, t ∈ F -> Compat t t /\ Pw (fun a c : Nat × Nat => Not (a.1 = c.1)) t /\ t.length <= w)
    (hFr : forall t, t ∈ F -> forall a, a ∈ t -> a.1 < N + 1 /\ a.2 < N) :
    lsum (fun rho => bv (inRx N b l rho && badB N s F rho)) (allSeq (N + 1) (N + 1)) <=
    lsum (fun k => cntRx N b (l + k) * bv (Nat.ble s (k + k)) *
      ((codeM w s).length * (codeA (w + w + (m + 1 + m)) s).length)) (rng (m + 1)) :=
  Nat.le_trans (bad_witX N l m w s b hlm F hFt hFr)
    (swap_le (fun rho k => lsum (fun g => lsum (fun mk => lsum (fun a => TmX N b l s F rho k g mk a)
      (codeA (w + w + (m + 1 + m)) s)) (codeM w s)) (allSeq (N + 1) (N + 1)))
      (allSeq (N + 1) (N + 1)) (rng (m + 1))
      (fun k => cntRx N b (l + k) * bv (Nat.ble s (k + k)) * ((codeM w s).length * (codeA (w + w + (m + 1 + m)) s).length))
      (fun k _ => per_kX N b l s F k (codeM w s) (codeA (w + w + (m + 1 + m)) s)))

end Found.Pnp157

#print axioms Found.Pnp157.hyb_codeX
#print axioms Found.Pnp157.bad_witX
#print axioms Found.Pnp157.tm_sumX
#print axioms Found.Pnp157.per_kX
#print axioms Found.Pnp157.switch_countX
