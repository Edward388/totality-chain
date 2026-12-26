/-
  ym/BgPlaq — T45, CL1-b2x, step 2: the box with the twist of the single plane (1,2) has a field of action 0, the background V with
  V_1 = i on z_1 = 0, V_2 = j on z_2 = 0 and 1 elsewhere.  Near it the action is bounded by the links.
    plaq_prd    the signed plaquette of V·U is a product of four conjugates of the links of U (or their inverses)
    plaq_low    1 − s re(plaquette of V·U) ≤ 4 Σ_{four links} (1 − re U_l)
    lq_mv       the links of a moved configuration
    act_bg      **the same bound for the plaquette variables of the box at every configuration of unit quaternions**
  Lean 4 core only, no axioms.
-/
import ym.LeftInv
import ym.UnitAct
import ym.LinkGauge

namespace BgPlaq

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing HaarGenP HaarGenI IntPos UnitAct LeftInv
open SphPos hiding nP
open TwistGap SheetSum RectStokes TwistBox RpPlaq GaussQuat
open Open.YangMillsC.HaarScale (Lsub)

/-! ## one plaquette -/

theorem plaq_prd (A B U1 U2 U3 U4 : H4 Q) (s : Q) (hA : qn ratR A = ratR.one) (hB : qn ratR B = ratR.one)
    (h : qm ratR (qm ratR (qc ratR B) (qc ratR A)) B = qs ratR s (qc ratR A)) :
    qs ratR s (qm ratR (qm ratR (qm ratR (qm ratR A U1) (qm ratR B U2)) (qc ratR (qm ratR A U3))) (qc ratR (qm ratR B U4))) =
      prd ratR [qm ratR (qm ratR B (qc ratR U4)) (qc ratR B), qm ratR (qm ratR (qm ratR A B) (qc ratR U3)) (qc ratR (qm ratR A B)),
        qm ratR (qm ratR (qm ratR A B) U2) (qc ratR (qm ratR A B)), qm ratR (qm ratR A U1) (qc ratR A)] := by
  have sw : ∀ X, qm ratR (qc ratR B) (qm ratR (qc ratR A) (qm ratR B X)) = qs ratR s (qm ratR (qc ratR A) X) := fun X => by
    rw [← qs_l, ← h, qm_assoc, qm_assoc]
  show _ = qm ratR (qm ratR (qm ratR (qm ratR (qo ratR) (qm ratR (qm ratR A U1) (qc ratR A))) (qm ratR (qm ratR (qm ratR A B) U2) (qc ratR (qm ratR A B))))
    (qm ratR (qm ratR (qm ratR A B) (qc ratR U3)) (qc ratR (qm ratR A B)))) (qm ratR (qm ratR B (qc ratR U4)) (qc ratR B))
  rw [one_qm, qc_qm ratR A B, qc_qm ratR A U3, qc_qm ratR B U4]
  repeat rw [qm_assoc]
  rw [can ratR A _ hA, can ratR A _ hA, can ratR B _ hB, sw]
  repeat rw [qs_r]

theorem df_w (U : H4 Q) (h : qn ratR U = ratR.one) : df ratR (qc ratR U) = df ratR U := by
  rw [df_unit ratR U h, df_unit ratR (qc ratR U) (by rw [qn_qc, h])]
  rfl

/-- **one plaquette near the background** -/
theorem plaq_low (A B U1 U2 U3 U4 : H4 Q) (s : Q) (hs : ratR.mul s s = ratR.one) (hA : qn ratR A = ratR.one) (hB : qn ratR B = ratR.one)
    (h : qm ratR (qm ratR (qc ratR B) (qc ratR A)) B = qs ratR s (qc ratR A))
    (h1 : qn ratR U1 = ratR.one) (h2 : qn ratR U2 = ratR.one) (h3 : qn ratR U3 = ratR.one) (h4 : qn ratR U4 = ratR.one) :
    ratO.le (ratR.add ratR.one (ratR.neg (ratR.mul s (qm ratR (qm ratR (qm ratR (qm ratR A U1) (qm ratR B U2)) (qc ratR (qm ratR A U3))) (qc ratR (qm ratR B U4))).w)))
      (ratR.mul (SU2Char.cN ratR 4) (ratR.add (ratR.add (ratR.add (ratR.add ratR.one (ratR.neg U1.w)) (ratR.add ratR.one (ratR.neg U2.w))) (ratR.add ratR.one (ratR.neg U3.w))) (ratR.add ratR.one (ratR.neg U4.w)))) := by
  have hG := un_mul ratR A B hA hB
  have c3 : qn ratR (qc ratR U3) = ratR.one := by rw [qn_qc, h3]
  have c4 : qn ratR (qc ratR U4) = ratR.one := by rw [qn_qc, h4]
  have cj : ∀ g x : H4 Q, qn ratR g = ratR.one → qn ratR x = ratR.one → qn ratR (qm ratR (qm ratR g x) (qc ratR g)) = ratR.one := fun g x hg hx =>
    un_mul ratR _ _ (un_mul ratR _ _ hg hx) (by rw [qn_qc, hg])
  have L := sheet ratR ratO [qm ratR (qm ratR B (qc ratR U4)) (qc ratR B), qm ratR (qm ratR (qm ratR A B) (qc ratR U3)) (qc ratR (qm ratR A B)),
        qm ratR (qm ratR (qm ratR A B) U2) (qc ratR (qm ratR A B)), qm ratR (qm ratR A U1) (qc ratR A)] (fun q hq => by
    cases hq with
    | head => exact cj _ _ hB c4
    | tail _ hq => cases hq with
      | head => exact cj _ _ hG c3
      | tail _ hq => cases hq with
        | head => exact cj _ _ hG h2
        | tail _ hq => cases hq with
          | head => exact cj _ _ hA h1
          | tail _ hq => exact nomatch hq)
  rw [← plaq_prd A B U1 U2 U3 U4 s hA hB h] at L
  have uP : qn ratR (qs ratR s (qm ratR (qm ratR (qm ratR (qm ratR A U1) (qm ratR B U2)) (qc ratR (qm ratR A U3))) (qc ratR (qm ratR B U4)))) = ratR.one := by
    rw [qn_qs, hs, un_mul ratR _ _ (un_mul ratR _ _ (un_mul ratR _ _ (un_mul ratR _ _ hA h1) (un_mul ratR _ _ hB h2)) (by rw [qn_qc, un_mul ratR _ _ hA h3]))
      (by rw [qn_qc, un_mul ratR _ _ hB h4])]
    exact ratR.one_mul _
  generalize (qm ratR (qm ratR (qm ratR (qm ratR A U1) (qm ratR B U2)) (qc ratR (qm ratR A U3))) (qc ratR (qm ratR B U4))) = Z at L uP ⊢
  rw [df_unit ratR _ uP] at L
  change ratO.le _ (ratR.mul (SU2Char.cN ratR 4) (ratR.add (ratR.add (ratR.add (ratR.add ratR.zero (df ratR (qm ratR (qm ratR A U1) (qc ratR A))))
    (df ratR (qm ratR (qm ratR (qm ratR A B) U2) (qc ratR (qm ratR A B))))) (df ratR (qm ratR (qm ratR (qm ratR A B) (qc ratR U3)) (qc ratR (qm ratR A B)))))
    (df ratR (qm ratR (qm ratR B (qc ratR U4)) (qc ratR B))))) at L
  rw [df_conj ratR _ _ hA, df_conj ratR _ _ hG, df_conj ratR _ _ hG, df_conj ratR _ _ hB, df_w U3 h3, df_w U4 h4,
    df_unit ratR _ h1, df_unit ratR _ h2, df_unit ratR _ h3, df_unit ratR _ h4] at L
  change ratO.le (ratR.add (ratR.add ratR.one (ratR.neg (ratR.mul s Z.w))) (ratR.add ratR.one (ratR.neg (ratR.mul s Z.w)))) _ at L
  generalize ratR.mul s Z.w = X at L ⊢
  generalize SU2Char.cN ratR 4 = C at L ⊢
  generalize U1.w = a at L ⊢
  generalize U2.w = b at L ⊢
  generalize U3.w = c at L ⊢
  generalize U4.w = d at L ⊢
  apply UVRec.of_sub ratR ratO
  apply B2Box.nn_cancel ratR ratO _ _ (ActLog.cN_pos 2 (Nat.succ_pos 1))
  refine ratO.le_trans _ _ _ (UVRec.to_sub ratR ratO _ _ L) (R2aAbs.leq ratR ratO _ _ ?_)
  show _ = ratR.mul (ratR.add ratR.one (ratR.add ratR.one ratR.zero)) _
  lib_ring

/-! ## the background -/

def I4 : H4 Q := ⟨ratR.zero, ⟨ratR.one, ratR.zero, ratR.zero⟩⟩
def J4 : H4 Q := ⟨ratR.zero, ⟨ratR.zero, ratR.one, ratR.zero⟩⟩

/-- **the background** -/
def bg (z : St) : Nat → H4 Q
  | 1 => cond (Nat.beq z.2.1 0) I4 (qo ratR)
  | 2 => cond (Nat.beq z.2.2.1 0) J4 (qo ratR)
  | _ => qo ratR

theorem i_un : qn ratR I4 = ratR.one := by
  dsimp only [I4, qn, nr, dot]
  lib_ring

theorem j_un : qn ratR J4 = ratR.one := by
  dsimp only [J4, qn, nr, dot]
  lib_ring

theorem cd_un (b : Bool) (q : H4 Q) (h : qn ratR q = ratR.one) : qn ratR (cond b q (qo ratR)) = ratR.one := by
  cases b
  · exact qo_un ratR
  · exact h

theorem bg_un (z : St) : ∀ μ, qn ratR (bg z μ) = ratR.one
  | 0 => qo_un ratR
  | 1 => cd_un _ _ i_un
  | 2 => cd_un _ _ j_un
  | _ + 3 => qo_un ratR

/-- the background of direction μ depends on z_μ only -/
theorem bg_up (k : Nat) (z : St) (p : Nat × Nat) (hp : p ∈ pls) : bg (up k z p.1) p.2 = bg z p.2 ∧ bg (up k z p.2) p.1 = bg z p.1 :=
  pls_all (fun p => bg (up k z p.1) p.2 = bg z p.2 ∧ bg (up k z p.2) p.1 = bg z p.1) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ p hp

def F1 : List (Nat × Nat) := [(1, 2)]

theorem qc_o : qc ratR (qo ratR) = qo ratR := by
  apply h4_ext
  · rfl
  · show ratR.neg ratR.zero = ratR.zero
    lib_ring
  · show ratR.neg ratR.zero = ratR.zero
    lib_ring
  · show ratR.neg ratR.zero = ratR.zero
    lib_ring

theorem sw_l (B : H4 Q) (hB : qn ratR B = ratR.one) : qm ratR (qm ratR (qc ratR B) (qc ratR (qo ratR))) B = qs ratR ratR.one (qc ratR (qo ratR)) := by
  rw [qc_o, qm_one, inv_l ratR B hB, qs_one]

theorem sw_r (A : H4 Q) : qm ratR (qm ratR (qc ratR (qo ratR)) (qc ratR A)) (qo ratR) = qs ratR ratR.one (qc ratR A) := by
  rw [qc_o, qm_one, one_qm, qs_one]

theorem sw_ij : qm ratR (qm ratR (qc ratR J4) (qc ratR I4)) J4 = qs ratR (ratR.neg ratR.one) (qc ratR I4) := by
  apply h4_ext <;>
  · dsimp only [I4, J4, qm, qc, qs, dot, cr, ad, ng, sc]
    lib_ring

/-- **the background has the flux of the twist** -/
theorem bg_sw (z : St) (p : Nat × Nat) (hp : p ∈ pls) :
    qm ratR (qm ratR (qc ratR (bg z p.2)) (qc ratR (bg z p.1))) (bg z p.2) = qs ratR (sg F1 z p) (qc ratR (bg z p.1)) := by
  refine pls_all (fun p => qm ratR (qm ratR (qc ratR (bg z p.2)) (qc ratR (bg z p.1))) (bg z p.2) = qs ratR (sg F1 z p) (qc ratR (bg z p.1)))
    (sw_l _ (bg_un z 1)) (sw_l _ (bg_un z 2)) (sw_l _ (bg_un z 3)) ?_ (sw_r _) (sw_r _) p hp
  show qm ratR (qm ratR (qc ratR (cond (Nat.beq z.2.2.1 0) J4 (qo ratR))) (qc ratR (cond (Nat.beq z.2.1 0) I4 (qo ratR)))) (cond (Nat.beq z.2.2.1 0) J4 (qo ratR)) =
    qs ratR (cond (Nat.beq z.2.1 0 && Nat.beq z.2.2.1 0) (ratR.neg ratR.one) ratR.one) (qc ratR (cond (Nat.beq z.2.1 0) I4 (qo ratR)))
  cases Nat.beq z.2.1 0 with
  | false => exact sw_l _ (cd_un _ _ j_un)
  | true =>
    cases Nat.beq z.2.2.1 0 with
    | false => exact sw_r _
    | true => exact sw_ij

/-! ## the moved configuration -/

def hq (ρ : Nat → Q) : H4 Q := ⟨ρ 0, ⟨ρ 1, ρ 2, ρ 3⟩⟩
def co4 (q : H4 Q) : Nat → Q := HomPos.pt4 q.w q.v.x q.v.y q.v.z

theorem n4_hq (ρ : Nat → Q) : n4 ρ = qn ratR (hq ρ) := by
  dsimp only [n4, hq, qn, nr, dot]
  lib_ring

theorem hq_lm (τ ρ : Nat → Q) : hq (lm τ ρ) = qm ratR (hq τ) (hq ρ) := by
  apply h4_ext
  · show ratR.add (ratR.mul (τ 0) (ratR.mul (ρ 0) ratR.one)) (ratR.add (ratR.mul (ratR.neg (τ 1)) (ratR.mul (ρ 1) ratR.one)) (ratR.add (ratR.mul (ratR.neg (τ 2)) (ratR.mul (ρ 2) ratR.one)) (ratR.add (ratR.mul (ratR.neg (τ 3)) (ratR.mul (ρ 3) ratR.one)) ratR.zero))) = _
    dsimp only [hq, qm, dot, cr, ad, sc]
    lib_ring
  · show ratR.add (ratR.mul (τ 1) (ratR.mul (ρ 0) ratR.one)) (ratR.add (ratR.mul (τ 0) (ratR.mul (ρ 1) ratR.one)) (ratR.add (ratR.mul (ratR.neg (τ 3)) (ratR.mul (ρ 2) ratR.one)) (ratR.add (ratR.mul (τ 2) (ratR.mul (ρ 3) ratR.one)) ratR.zero))) = _
    dsimp only [hq, qm, dot, cr, ad, sc]
    lib_ring
  · show ratR.add (ratR.mul (τ 2) (ratR.mul (ρ 0) ratR.one)) (ratR.add (ratR.mul (τ 3) (ratR.mul (ρ 1) ratR.one)) (ratR.add (ratR.mul (τ 0) (ratR.mul (ρ 2) ratR.one)) (ratR.add (ratR.mul (ratR.neg (τ 1)) (ratR.mul (ρ 3) ratR.one)) ratR.zero))) = _
    dsimp only [hq, qm, dot, cr, ad, sc]
    lib_ring
  · show ratR.add (ratR.mul (τ 3) (ratR.mul (ρ 0) ratR.one)) (ratR.add (ratR.mul (ratR.neg (τ 2)) (ratR.mul (ρ 1) ratR.one)) (ratR.add (ratR.mul (τ 1) (ratR.mul (ρ 2) ratR.one)) (ratR.add (ratR.mul (τ 0) (ratR.mul (ρ 3) ratR.one)) ratR.zero))) = _
    dsimp only [hq, qm, dot, cr, ad, sc]
    lib_ring

theorem lm_un (τ ρ : Nat → Q) (h : n4 τ = ratR.one) (h' : n4 ρ = ratR.one) : n4 (lm τ ρ) = ratR.one := by
  rw [n4_hq, hq_lm]
  exact un_mul ratR _ _ (by rw [← n4_hq, h]) (by rw [← n4_hq, h'])

theorem ul_mv (V : Nat → Nat → Q) (hV : ∀ b, n4 (V b) = ratR.one) : ∀ (rs : List (Nat → Q)) (i : Nat), UL rs → UL (mv V i rs)
  | [], _, _ => fun _ h => nomatch h
  | ρ :: rs, i, h => fun σ hσ => by
    cases hσ with
    | head => exact lm_un _ _ (hV i) (h ρ (List.Mem.head _))
    | tail _ k => exact ul_mv V hV rs (i + 1) (fun τ hτ => h τ (List.Mem.tail _ hτ)) σ k

theorem uc_cf : ∀ rs : List (Nat → Q), UL rs → UC (cf rs)
  | [], _ => fun _ h => nomatch h
  | ρ :: rs, h => uc_cons ρ (h ρ (List.Mem.head _)) (cf rs) (uc_cf rs (fun τ hτ => h τ (List.Mem.tail _ hτ)))

theorem len_cf : ∀ rs : List (Nat → Q), (cf rs).length = rs.length
  | [] => rfl
  | _ :: rs => congrArg Nat.succ (len_cf rs)

theorem len_mv (V : Nat → Nat → Q) : ∀ (rs : List (Nat → Q)) (i : Nat), (mv V i rs).length = rs.length
  | [], _ => rfl
  | _ :: rs, i => congrArg Nat.succ (len_mv V rs (i + 1))

theorem lq0 (ρ : Nat → Q) (c : List (Nat → Q)) : lq (qv ρ :: c) 0 = hq ρ := by
  show (⟨evP ρ (mpV 0), ⟨evP ρ (mpV 1), evP ρ (mpV 2), evP ρ (mpV 3)⟩⟩ : H4 Q) = _
  rw [v0, v0, v0, v0]
  rfl

/-- **the links of the moved configuration** -/
theorem lq_mv (V : Nat → Nat → Q) : ∀ (rs : List (Nat → Q)) (i b : Nat), b < rs.length → lq (cf (mv V i rs)) b = qm ratR (hq (V (i + b))) (lq (cf rs) b)
  | [], _, b, h => absurd h (Nat.not_lt_zero b)
  | ρ :: rs, i, 0, _ => by
    show lq (qv (lm (V i) ρ) :: _) 0 = qm ratR (hq (V i)) (lq (qv ρ :: _) 0)
    rw [lq0, lq0, hq_lm]
  | ρ :: rs, i, b + 1, h => by
    show lq (cf (mv V (i + 1) rs)) b = qm ratR (hq (V (i + (b + 1)))) (lq (cf rs) b)
    rw [lq_mv V rs (i + 1) b (Nat.lt_of_succ_lt_succ h), show i + 1 + b = i + (b + 1) from by rw [Nat.add_assoc, Nat.add_comm 1 b]]

/-- the background as a function of the link number -/
def VB (k b : Nat) : Nat → Q := co4 (bg (LinkGauge.dc k b).1 (LinkGauge.dc k b).2)

theorem vb_un (k b : Nat) : n4 (VB k b) = ratR.one := by
  rw [n4_hq]
  exact bg_un _ _

theorem sg1_sq (z : St) (p : Nat × Nat) : ratR.mul (sg F1 z p) (sg F1 z p) = ratR.one := BoxFlux.sgn_sq _

section
variable (k : Nat) (rs : List (Nat → Q)) (hl : rs.length = nL k) (hu : UL rs)

include hl in
theorem lk_bg (z : St) (μ : Nat) (hz : InB k z) (hμ : μ < 4) :
    lq (cf (mv (VB k) 0 rs)) (idx k z μ) = qm ratR (bg z μ) (lq (cf rs) (idx k z μ)) := by
  rw [lq_mv (VB k) rs 0 _ (by rw [hl]; exact idx_lt k z μ hz hμ), Nat.zero_add]
  unfold VB
  rw [LinkGauge.dc_idx k z μ hz hμ]
  rfl

include hl hu in
/-- **the action near the background is bounded by the links** -/
theorem act_bg (z : St) (p : Nat × Nat) (hz : InB k z) (hp : p ∈ pls) :
    ratO.le (ratR.add ratR.one (ratR.neg (ratR.mul (sg F1 z p) (Wv SU2.N k (valOf 8 (cf (mv (VB k) 0 rs))) z p))))
      (ratR.mul (SU2Char.cN ratR 4) (ratR.add (ratR.add (ratR.add (ratR.add ratR.one (ratR.neg (lq (cf rs) (idx k z p.1)).w))
        (ratR.add ratR.one (ratR.neg (lq (cf rs) (idx k (up k z p.1) p.2)).w))) (ratR.add ratR.one (ratR.neg (lq (cf rs) (idx k (up k z p.2) p.1)).w)))
        (ratR.add ratR.one (ratR.neg (lq (cf rs) (idx k z p.2)).w)))) := by
  have h4 := pls_lt p hp
  have L : (cf (mv (VB k) 0 rs)).length = nL k := by rw [len_cf, len_mv, hl]
  have e : Wv SU2.N k (valOf 8 (cf (mv (VB k) 0 rs))) z p = _ := wv_lq (cf (mv (VB k) 0 rs)) (uc_cf _ (ul_mv (VB k) (vb_un k) rs 0 hu))
    (idx k z p.1) (idx k (up k z p.1) p.2) (idx k (up k z p.2) p.1) (idx k z p.2)
    (by rw [L]; exact idx_lt k _ _ hz h4.1) (by rw [L]; exact idx_lt k _ _ (up_in k z hz _) h4.2)
    (by rw [L]; exact idx_lt k _ _ (up_in k z hz _) h4.1) (by rw [L]; exact idx_lt k _ _ hz h4.2)
  rw [e, lk_bg k rs hl z p.1 hz h4.1, lk_bg k rs hl _ p.2 (up_in k z hz _) h4.2, lk_bg k rs hl _ p.1 (up_in k z hz _) h4.1, lk_bg k rs hl z p.2 hz h4.2,
    (bg_up k z p hp).1, (bg_up k z p hp).2]
  have un := fun b => lq_un (cf rs) b (uc_cf rs hu)
  exact plaq_low _ _ _ _ _ _ _ (sg1_sq z p) (bg_un z _) (bg_un z _) (bg_sw z p hp) (un _) (un _) (un _) (un _)

end

end BgPlaq

#print axioms BgPlaq.plaq_prd
#print axioms BgPlaq.plaq_low
#print axioms BgPlaq.bg_sw
#print axioms BgPlaq.lq_mv
#print axioms BgPlaq.act_bg
