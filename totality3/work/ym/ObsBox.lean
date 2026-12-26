/-
  ym/ObsBox — T45, CL3, local observables, step 3: products of plaquettes in the lattice box and in the trace over the time steps.
  An observable is a list l of plaquettes (z, j, p): z a site of the slice, j the time, p the plane, of any of the six kinds.
    wl         the factor of the time j as a polynomial in the links t, x, y of one step;  wl_ab  its values are at most 1
    vO         the product of the plaquettes of the box as a function of the link variables
    pr_vl      the product of the factors over all times is vO
    rt_obs     the integrand of the trace with these factors is vO times the integrand of the trace
    tr_obs     **the trace is that of the product MultiIns.Pc of the kernels of the times 0, ..., m' with a power of the step kernel**
    oq         the insertion of the product of the plaquettes in the box
    obs_cl     **the normalised trace and the insertion oq in the box have the same limit in the order of truncation**
  So ym/MultiIns applies to every product of plaquettes in a time interval of the box.  Lean 4 core only, no axioms.
-/
import ym.TimeIns
import ym.MultiIns

namespace ObsBox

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

/-! ## products over the times -/

theorem beq_r : ∀ k : Nat, Nat.beq k k = true
  | 0 => rfl
  | k + 1 => beq_r k

theorem beq_lo : ∀ k d : Nat, Nat.beq k (k + d + 1) = false
  | 0, d => by
    rw [Nat.zero_add]
    rfl
  | k + 1, d => by
    rw [show k + 1 + d + 1 = (k + d + 1) + 1 by lib_nat]
    exact beq_lo k d

theorem beq_hi : ∀ k d : Nat, Nat.beq (k + d + 1) k = false
  | 0, d => by
    rw [Nat.zero_add]
    rfl
  | k + 1, d => by
    rw [show k + 1 + d + 1 = (k + d + 1) + 1 by lib_nat]
    exact beq_hi k d

theorem beq_mir : ∀ r j k i : Nat, k + r = i + j → Nat.beq r j = Nat.beq k i
  | 0, 0, k, i, h => by
    have e : k = i := h
    rw [e, beq_r i]
    rfl
  | 0, j + 1, k, i, h => by
    have e : k = i + j + 1 := h
    rw [e, beq_hi i j]
    rfl
  | r + 1, 0, k, i, h => by
    have e : k + r + 1 = i := h
    rw [← e, beq_lo k r]
    rfl
  | r + 1, j + 1, k, i, h => beq_mir r j k i (Nat.succ.inj h)

theorem pr_mul (a b : Nat → Q) : ∀ n, pr (fun k => ratR.mul (a k) (b k)) n = ratR.mul (pr a n) (pr b n)
  | 0 => (ratR.one_mul _).symm
  | n + 1 => by
    show ratR.mul (pr (fun k => ratR.mul (a k) (b k)) n) (ratR.mul (a n) (b n)) = ratR.mul (ratR.mul (pr a n) (a n)) (ratR.mul (pr b n) (b n))
    rw [pr_mul a b n]
    generalize pr a n = x
    generalize pr b n = y
    generalize a n = z
    generalize b n = w
    lib_ring

theorem pr_one : ∀ n, pr (fun _ => ratR.one) n = ratR.one
  | 0 => rfl
  | n + 1 => by
    show ratR.mul (pr (fun _ => ratR.one) n) ratR.one = ratR.one
    rw [pr_one n]
    exact ratR.one_mul _

/-- one factor at the place i -/
theorem pr_at (P : Q) (i : Nat) : ∀ d, pr (fun k => cond (Nat.beq k i) P ratR.one) (i + d + 1) = P
  | 0 => by
    show ratR.mul (pr (fun k => cond (Nat.beq k i) P ratR.one) i) (cond (Nat.beq i i) P ratR.one) = P
    rw [pr_xt _ (fun _ => ratR.one) i (fun k hk => by
      obtain ⟨e, he⟩ := LibNatSub.le_ex (show k + 1 ≤ i from hk)
      rw [he, show k + 1 + e = k + e + 1 by lib_nat, beq_lo k e]
      rfl), pr_one, beq_r]
    exact ratR.one_mul _
  | d + 1 => by
    show ratR.mul (pr (fun k => cond (Nat.beq k i) P ratR.one) (i + d + 1)) (cond (Nat.beq (i + d + 1) i) P ratR.one) = P
    rw [pr_at P i d, beq_hi i d]
    show ratR.mul P ratR.one = P
    lib_ring

/-- one factor at the time j -/
theorem pr_tm (P : Q) (n j : Nat) (h : j ≤ n) : pr (fun k => cond (Nat.beq (n - k) j) P ratR.one) (n + 1) = P := by
  obtain ⟨i, hi⟩ := LibNatSub.le_ex h
  rw [pr_xt _ (fun k => cond (Nat.beq k i) P ratR.one) (n + 1) (fun k hk => by
    obtain ⟨r, hr⟩ := LibNatSub.le_ex (Nat.le_of_lt_succ hk)
    rw [sub_of n k r hr.symm, beq_mir r j k i (by rw [← hr, hi, Nat.add_comm])])]
  rw [show n + 1 = i + j + 1 by rw [hi, Nat.add_comm j i]]
  exact pr_at P i j

/-! ## the plaquettes in one step -/

/-- the planes -/
def Pl (p : Nat × Nat) : Prop := p ∈ pl3 ∨ ∃ μ, μ < 3 ∧ p = (μ, 3)

theorem pl_mem (p : Nat × Nat) (h : Pl p) : p ∈ pls := by
  cases h with
  | inl h => exact p6 p h
  | inr h =>
    obtain ⟨μ, hμ, e⟩ := h
    rw [e]
    exact p_mem μ hμ

section
variable (L : Tr) (n N : Nat) (g : Q) (σ : Tr → Nat × Nat → Q)

/-- a plaquette of the slice x in the links t, x, y -/
def ws (z : Tr) (p : Nat × Nat) : MP :=
  YL 2 ratR.one [(σ z p, L.1 * L.2.1 * L.2.2 + li L z p.1, L.1 * L.2.1 * L.2.2 + li L (up3 L z p.1) p.2, L.1 * L.2.1 * L.2.2 + li L (up3 L z p.2) p.1, L.1 * L.2.1 * L.2.2 + li L z p.2)]

theorem ws_val (z : Tr) (hz : In L z) (p : Nat × Nat) (hp : p ∈ pl3) (t x y : Cf) (ht : t.length = (L.1 * L.2.1 * L.2.2)) (hx : x.length = (L.1 * L.2.1 * L.2.2 * 3)) (ut : UC t) (ux : UC x) (uy : UC y) :
    evC SU2.N (ws L σ z p) (t ++ (x ++ y)) = ratR.mul (ratR.mul ratR.one (σ z p))
      (re4 (lq x (li L z p.1)) (lq x (li L (up3 L z p.1) p.2)) (lq x (li L (up3 L z p.2) p.1)) (lq x (li L z p.2))) := by
  have b := p3 p hp
  have l1 := li_lt L z p.1 hz b.1
  have l2 := li_lt L _ p.2 (up3_in L z hz p.1) b.2
  have l3 := li_lt L _ p.1 (up3_in L z hz p.2) b.1
  have l4 := li_lt L z p.2 hz b.2
  have q : ∀ d, d < (L.1 * L.2.1 * L.2.2 * 3) → lq (t ++ (x ++ y)) ((L.1 * L.2.1 * L.2.2) + d) = lq x d := fun d hd => by
    have a := lq_hi t (x ++ y) d
    rw [ht] at a
    exact a.trans (lq_lo x y d (by rw [hx]; exact hd))
  have up : ∀ d, d < (L.1 * L.2.1 * L.2.2 * 3) → (L.1 * L.2.1 * L.2.2) + d < (t ++ (x ++ y)).length := fun d hd => by
    rw [LinkSign.len_app, LinkSign.len_app, ht, hx]
    exact Nat.add_lt_add_left (Nat.lt_of_lt_of_le hd (Nat.le_add_right _ _)) _
  have v : evC SU2.N (ws L σ z p) (t ++ (x ++ y)) = ss (tm ratR.one (lq (t ++ (x ++ y))))
      [(σ z p, (L.1 * L.2.1 * L.2.2) + li L z p.1, (L.1 * L.2.1 * L.2.2) + li L (up3 L z p.1) p.2, (L.1 * L.2.1 * L.2.2) + li L (up3 L z p.2) p.1, (L.1 * L.2.1 * L.2.2) + li L z p.2)] :=
    yl_val ratR.one _ (uc_app t _ ut (uc_app x y ux uy)) _ (fun e he => by
      cases he with
      | head => exact ⟨up _ l1, up _ l2, up _ l3, up _ l4⟩
      | tail _ h' => exact nomatch h')
  rw [v, GBox.ss_one]
  exact congrArg (ratR.mul (ratR.mul ratR.one (σ z p))) (re4_cg (q _ l1) (q _ l2) (q _ l3) (q _ l4))

/-- a plaquette of any plane in the links t, x, y -/
def wp (z : Tr) (p : Nat × Nat) : MP := cond (Nat.beq p.2 3) (tw (L.1 * L.2.1 * L.2.2) (L.1 * L.2.1 * L.2.2 * 3) (tz L z p.1)) (ws L σ z p)

theorem wp_sp (z : Tr) (p : Nat × Nat) (hp : p ∈ pl3) : wp L σ z p = ws L σ z p := pl3_all (fun p => wp L σ z p = ws L σ z p) rfl rfl rfl p hp

theorem ab1 (s x : Q) (hs : ab ratR ratO s ratR.one) (hx : ab ratR ratO x ratR.one) : ab ratR ratO (ratR.mul (ratR.mul ratR.one s) x) ratR.one := by
  have a := ab_mul2 _ _ _ _ (ab_mul2 _ _ _ _ (ab_self _ one_nn) hs) hx
  rw [show ratR.mul (ratR.mul ratR.one ratR.one) ratR.one = ratR.one by lib_ring] at a
  exact a

theorem wp_ab (hσ : ∀ z p, ab ratR ratO (σ z p) ratR.one) (z : Tr) (hz : In L z) (p : Nat × Nat) (hp : Pl p) (t x y : Cf)
    (ht : t.length = (L.1 * L.2.1 * L.2.2)) (hx : x.length = (L.1 * L.2.1 * L.2.2 * 3)) (hy : y.length = (L.1 * L.2.1 * L.2.2 * 3)) (ut : UC t) (ux : UC x) (uy : UC y) : ab ratR ratO (evC SU2.N (wp L σ z p) (t ++ (x ++ y))) ratR.one := by
  cases hp with
  | inl h =>
    rw [wp_sp L σ z p h, ws_val L σ z hz p h t x y ht hx ut ux uy]
    exact ab1 _ _ (hσ z p) (re4_ab _ _ _ _ (lq_un x _ ux) (lq_un x _ ux) (lq_un x _ ux) (lq_un x _ ux))
  | inr h =>
    obtain ⟨μ, hμ, e⟩ := h
    subst e
    show ab ratR ratO (evC SU2.N (tw (L.1 * L.2.1 * L.2.2) (L.1 * L.2.1 * L.2.2 * 3) (tz L z μ)) (t ++ (x ++ y))) ratR.one
    rw [tw_val (L.1 * L.2.1 * L.2.2) (L.1 * L.2.1 * L.2.2 * 3) (tz L z μ) (tz_lt L z hz μ hμ) t x y ht hx hy ut ux uy]
    exact ab1 _ _ (ab_self _ one_nn) (re4_ab _ _ _ _ (lq_un x _ ux) (lq_un t _ ut) (lq_un y _ uy) (lq_un t _ ut))

/-- **the value in the box** -/
theorem wp_box (c : Cf) (hc : c.length = D (L.1 * L.2.1 * L.2.2) (L.1 * L.2.1 * L.2.2 * 3) n + (L.1 * L.2.1 * L.2.2 * 3)) (k j : Nat) (e : k + j = n) (t x y : Cf)
    (ht : t.length = (L.1 * L.2.1 * L.2.2)) (hx : x.length = (L.1 * L.2.1 * L.2.2 * 3)) (hy : y.length = (L.1 * L.2.1 * L.2.2 * 3)) (ut : UC t) (ux : UC x) (uy : UC y)
    (gt1 : ∀ i, i < (L.1 * L.2.1 * L.2.2) → gt t i = gt c (j * (L.1 * L.2.1 * L.2.2) + i))
    (gt2 : ∀ i, i < (L.1 * L.2.1 * L.2.2 * 3) → gt x i = gt c ((n + 1) * (L.1 * L.2.1 * L.2.2) + k * (L.1 * L.2.1 * L.2.2 * 3) + i))
    (gt3 : ∀ e, inc (n + 1) j + e = n → ∀ i, i < (L.1 * L.2.1 * L.2.2 * 3) → gt y i = gt c ((n + 1) * (L.1 * L.2.1 * L.2.2) + e * (L.1 * L.2.1 * L.2.2 * 3) + i))
    (z : Tr) (hz : In L z) (p : Nat × Nat) (hp : Pl p) :
    evC SU2.N (wp L σ z p) (cat [t, x, y]) = pt (bx L n) (sg4 L σ (fun _ => no)) ratR.one (uc4 L n c) (z4 z j) p := by
  rw [cat3]
  cases hp with
  | inl h =>
    have b := p3 p h
    have hj : j < n + 1 := by
      rw [← e]
      exact Nat.lt_succ_of_le (Nat.le_add_left j k)
    have q : ∀ y μ, In L y → μ < 3 → lq x (li L y μ) = uc4 L n c (z4 y j) μ := fun y μ hy hμ => by
      have l := (cT L n).lt (z4 y j, μ) ⟨⟨hy.1, hy.2.1, hy.2.2, hj⟩, Nat.lt_succ_of_lt hμ⟩
      unfold uc4
      refine lq_eq c x _ _ (by rw [hc]; exact l) (by rw [hx]; exact li_lt L y μ hy hμ) ?_
      rw [en_x L n y k j e μ hμ]
      exact (gt2 _ (li_lt L y μ hy hμ)).symm
    rw [wp_sp L σ z p h, ws_val L σ z hz p h t x y ht hx ut ux uy]
    show _ = ratR.mul (ratR.mul ratR.one (sg4 L σ (fun _ => no) (z4 z j) p)) (re4 (uc4 L n c (z4 z j) p.1) (uc4 L n c (nx (bx L n) (z4 z j) p.1) p.2) (uc4 L n c (nx (bx L n) (z4 z j) p.2) p.1) (uc4 L n c (z4 z j) p.2))
    rw [TrIns.sg_sp L σ (fun _ => no) z j p h, show nx (bx L n) (z4 z j) p.1 = z4 (up3 L z p.1) j from nx3 L (n + 1) z j p.1 b.1, show nx (bx L n) (z4 z j) p.2 = z4 (up3 L z p.2) j from nx3 L (n + 1) z j p.2 b.2,
      q z p.1 hz b.1, q _ p.2 (up3_in L z hz p.1) b.2, q _ p.1 (up3_in L z hz p.2) b.1, q z p.2 hz b.2]
  | inr h =>
    obtain ⟨μ, hμ, e'⟩ := h
    subst e'
    have w := (step_box L n 0 ratR.zero σ c hc k j e t x y ht hx hy ut ux uy gt1 gt2 gt3).2 z μ hz hμ
    show evC SU2.N (tw (L.1 * L.2.1 * L.2.2) (L.1 * L.2.1 * L.2.2 * 3) (tz L z μ)) (t ++ (x ++ y)) = _
    rw [tw_val (L.1 * L.2.1 * L.2.2) (L.1 * L.2.1 * L.2.2 * 3) (tz L z μ) (tz_lt L z hz μ hμ) t x y ht hx hy ut ux uy, w]
    rfl

/-! ## products of plaquettes -/

/-- a list of plaquettes: the site of the slice, the time and the plane -/
abbrev Ob := List (Tr × Nat × (Nat × Nat))

/-- the plaquettes lie in the box, at the times 0, ..., m -/
def Ok (m : Nat) (l : Ob) : Prop := ∀ e, e ∈ l → In L e.1 ∧ e.2.1 ≤ m ∧ Pl e.2.2

theorem ok_tl (m : Nat) (e : Tr × Nat × (Nat × Nat)) (l : Ob) (h : Ok L m (e :: l)) : Ok L m l := fun a ha => h a (List.Mem.tail _ ha)

/-- the factor of the time j -/
def wl : Ob → Nat → MP
  | [], _ => mpC ratR.one
  | e :: l, j => mpMul (cond (Nat.beq j e.2.1) (wp L σ e.1 e.2.2) (mpC ratR.one)) (wl l j)

/-- its value -/
def vl (u : St → Nat → H4 Q) : Ob → Nat → Q
  | [], _ => ratR.one
  | e :: l, j => ratR.mul (cond (Nat.beq j e.2.1) (pt (bx L n) (sg4 L σ (fun _ => no)) ratR.one u (z4 e.1 e.2.1) e.2.2) ratR.one) (vl u l j)

/-- the product of the plaquettes -/
def vO (u : St → Nat → H4 Q) : Ob → Q
  | [] => ratR.one
  | e :: l => ratR.mul (pt (bx L n) (sg4 L σ (fun _ => no)) ratR.one u (z4 e.1 e.2.1) e.2.2) (vO u l)

theorem ev_cond (b : Bool) (A : MP) (P : Q) (c : Cf) (h : b = true → evC SU2.N A c = P) : evC SU2.N (cond b A (mpC ratR.one)) c = cond b P ratR.one := by
  cases b with
  | true => exact h rfl
  | false => exact ec ratR.one c

theorem beq_e : ∀ a b : Nat, Nat.beq a b = true → a = b
  | 0, 0, _ => rfl
  | 0, _ + 1, h => Bool.noConfusion h
  | _ + 1, 0, h => Bool.noConfusion h
  | a + 1, b + 1, h => congrArg Nat.succ (beq_e a b h)

/-- **the factors are at most 1** -/
theorem wl_ab (hσ : ∀ z p, ab ratR ratO (σ z p) ratR.one) (m j : Nat) (t x y : Cf) (ht : t.length = (L.1 * L.2.1 * L.2.2)) (hx : x.length = (L.1 * L.2.1 * L.2.2 * 3)) (hy : y.length = (L.1 * L.2.1 * L.2.2 * 3)) (ut : UC t) (ux : UC x) (uy : UC y) :
    ∀ l : Ob, Ok L m l → ab ratR ratO (evC SU2.N (wl L σ l j) (t ++ (x ++ y))) ratR.one
  | [], _ => by
    show ab ratR ratO (evC SU2.N (mpC ratR.one) _) ratR.one
    rw [ec]
    exact ab_self _ one_nn
  | e :: l, h => by
    have h1 := h e (List.Mem.head _)
    have a := wl_ab hσ m j t x y ht hx hy ut ux uy l (ok_tl L m e l h)
    show ab ratR ratO (evC SU2.N (mpMul (cond (Nat.beq j e.2.1) (wp L σ e.1 e.2.2) (mpC ratR.one)) (wl L σ l j)) _) ratR.one
    rw [em, ev_cond _ _ _ _ (fun _ => rfl)]
    have b : ab ratR ratO (cond (Nat.beq j e.2.1) (evC SU2.N (wp L σ e.1 e.2.2) (t ++ (x ++ y))) ratR.one) ratR.one := by
      cases Nat.beq j e.2.1 with
      | true => exact wp_ab L σ hσ e.1 h1.1 e.2.2 h1.2.2 t x y ht hx hy ut ux uy
      | false => exact ab_self _ one_nn
    have q := ab_mul2 _ _ _ _ b a
    rw [ratR.one_mul] at q
    exact q

/-- after the last time the factor is 1 -/
theorem wl_one (m d : Nat) (c : Cf) : ∀ l : Ob, Ok L m l → evC SU2.N (wl L σ l (m + d + 1)) c = ratR.one
  | [], _ => ec _ _
  | e :: l, h => by
    obtain ⟨i, hi⟩ := LibNatSub.le_ex (h e (List.Mem.head _)).2.1
    show evC SU2.N (mpMul (cond (Nat.beq (m + d + 1) e.2.1) (wp L σ e.1 e.2.2) (mpC ratR.one)) (wl L σ l (m + d + 1))) c = ratR.one
    have b : Nat.beq (m + d + 1) e.2.1 = false := by
      rw [hi, show e.2.1 + i + d + 1 = e.2.1 + (i + d) + 1 by lib_nat]
      exact beq_hi _ _
    rw [em, wl_one m d c l (ok_tl L m e l h), b]
    show ratR.mul (evC SU2.N (mpC ratR.one) c) ratR.one = ratR.one
    rw [ec]
    exact ratR.one_mul _

theorem wl_box (m : Nat) (c : Cf) (hc : c.length = D (L.1 * L.2.1 * L.2.2) (L.1 * L.2.1 * L.2.2 * 3) n + (L.1 * L.2.1 * L.2.2 * 3)) (k j : Nat) (e : k + j = n) (t x y : Cf)
    (ht : t.length = (L.1 * L.2.1 * L.2.2)) (hx : x.length = (L.1 * L.2.1 * L.2.2 * 3)) (hy : y.length = (L.1 * L.2.1 * L.2.2 * 3)) (ut : UC t) (ux : UC x) (uy : UC y)
    (gt1 : ∀ i, i < (L.1 * L.2.1 * L.2.2) → gt t i = gt c (j * (L.1 * L.2.1 * L.2.2) + i))
    (gt2 : ∀ i, i < (L.1 * L.2.1 * L.2.2 * 3) → gt x i = gt c ((n + 1) * (L.1 * L.2.1 * L.2.2) + k * (L.1 * L.2.1 * L.2.2 * 3) + i))
    (gt3 : ∀ e, inc (n + 1) j + e = n → ∀ i, i < (L.1 * L.2.1 * L.2.2 * 3) → gt y i = gt c ((n + 1) * (L.1 * L.2.1 * L.2.2) + e * (L.1 * L.2.1 * L.2.2 * 3) + i)) :
    ∀ l : Ob, Ok L m l → evC SU2.N (wl L σ l j) (cat [t, x, y]) = vl L n σ (uc4 L n c) l j
  | [], _ => ec _ _
  | a :: l, h => by
    have h1 := h a (List.Mem.head _)
    show evC SU2.N (mpMul (cond (Nat.beq j a.2.1) (wp L σ a.1 a.2.2) (mpC ratR.one)) (wl L σ l j)) _ = ratR.mul _ (vl L n σ (uc4 L n c) l j)
    rw [em, wl_box m c hc k j e t x y ht hx hy ut ux uy gt1 gt2 gt3 l (ok_tl L m a l h)]
    refine congrArg (fun q => ratR.mul q (vl L n σ (uc4 L n c) l j)) (ev_cond _ _ _ _ (fun hb => ?_))
    rw [← beq_e _ _ hb]
    exact wp_box L n σ c hc k j e t x y ht hx hy ut ux uy gt1 gt2 gt3 a.1 h1.1 a.2.2 h1.2.2

/-- **the product over the times** -/
theorem pr_vl (u : St → Nat → H4 Q) (m : Nat) (hm : m ≤ n) : ∀ l : Ob, Ok L m l → pr (fun k => vl L n σ u l (n - k)) (n + 1) = vO L n σ u l
  | [], _ => pr_one _
  | e :: l, h => by
    have h1 := h e (List.Mem.head _)
    refine (pr_mul (fun k => cond (Nat.beq (n - k) e.2.1) (pt (bx L n) (sg4 L σ (fun _ => no)) ratR.one u (z4 e.1 e.2.1) e.2.2) ratR.one) (fun k => vl L n σ u l (n - k)) (n + 1)).trans ?_
    rw [pr_tm _ n e.2.1 (Nat.le_trans h1.2.1 hm), pr_vl u m hm l (ok_tl L m e l h)]
    rfl

theorem vo_ab (hσ : ∀ z p, ab ratR ratO (σ z p) ratR.one) (u : St → Nat → H4 Q) (hu : ∀ z μ, qn ratR (u z μ) = ratR.one) : ∀ l : Ob, ab ratR ratO (vO L n σ u l) ratR.one
  | [] => ab_self _ one_nn
  | e :: l => by
    have q := ab_mul2 _ _ _ _ (ab1 _ _ (BoxDbl.sg4_ab L σ hσ (fun _ => no) (z4 e.1 e.2.1) e.2.2)
      (re4_ab (u (z4 e.1 e.2.1) e.2.2.1) (u (nx (bx L n) (z4 e.1 e.2.1) e.2.2.1) e.2.2.2) (u (nx (bx L n) (z4 e.1 e.2.1) e.2.2.2) e.2.2.1) (u (z4 e.1 e.2.1) e.2.2.2) (hu _ _) (hu _ _) (hu _ _) (hu _ _))) (vo_ab hσ u hu l)
    rw [show ratR.mul ratR.one ratR.one = ratR.one from ratR.one_mul _] at q
    exact q

theorem vo_ext (u u' : St → Nat → H4 Q) (h : ∀ z μ, InS (bx L n) z → μ < 4 → u z μ = u' z μ) (m : Nat) (hm : m ≤ n) : ∀ l : Ob, Ok L m l → vO L n σ u l = vO L n σ u' l
  | [], _ => rfl
  | e :: l, hl => by
    have h1 := hl e (List.Mem.head _)
    have hz : InS (bx L n) (z4 e.1 e.2.1) := ⟨h1.1.1, h1.1.2.1, h1.1.2.2, Nat.lt_succ_of_le (Nat.le_trans h1.2.1 hm)⟩
    have b := TwistBox.pls_lt e.2.2 (pl_mem _ h1.2.2)
    have a : pt (bx L n) (sg4 L σ (fun _ => no)) ratR.one u (z4 e.1 e.2.1) e.2.2 = pt (bx L n) (sg4 L σ (fun _ => no)) ratR.one u' (z4 e.1 e.2.1) e.2.2 :=
      congrArg (ratR.mul (ratR.mul ratR.one (sg4 L σ (fun _ => no) (z4 e.1 e.2.1) e.2.2)))
        (re4_cg (h _ _ hz b.1) (h _ _ (GBox.nx_in _ _ hz _) b.2) (h _ _ (GBox.nx_in _ _ hz _) b.1) (h _ _ hz b.2))
    show ratR.mul _ (vO L n σ u l) = ratR.mul _ (vO L n σ u' l)
    rw [a, vo_ext u u' h m hm l (ok_tl L m e l hl)]

/-! ## the trace -/

/-- the steps with the factors -/
def FO (l : Ob) (k : Nat) : MP := mpMul (wl L σ l (n - k)) (FB L n N g σ (fun _ => no) k)

/-- **the integrand of the trace** -/
theorem rt_obs (m : Nat) (hm : m ≤ n) (l : Ob) (hl : Ok L m l) (c : Cf) (hc : c.length = D (L.1 * L.2.1 * L.2.2) (L.1 * L.2.1 * L.2.2 * 3) n + (L.1 * L.2.1 * L.2.2 * 3)) (uc : UC c) :
    evC SU2.N (Rt (L.1 * L.2.1 * L.2.2) (L.1 * L.2.1 * L.2.2 * 3) (FO L n N g σ l) n) c = ratR.mul (vO L n σ (uc4 L n c) l) (pr (fun k => PolyJensen.E ratR (Yj L n g σ (fun _ => no) (uc4 L n c) (n - k)) N) (n + 1)) := by
  rw [← pr_vl L n σ (uc4 L n c) m hm l hl, ← pr_mul]
  refine lay_val (L.1 * L.2.1 * L.2.2) (L.1 * L.2.1 * L.2.2 * 3) _ n c hc uc _ (fun k j e t x y ht hx hy ut ux uy gt1 gt2 gt3 => ?_)
  have v := (step_box L n N g σ c hc k j e t x y ht hx hy ut ux uy gt1 gt2 gt3).1
  show evC SU2.N (mpMul (wl L σ l (n - k)) (FB L n N g σ (fun _ => no) k)) _ = ratR.mul (vl L n σ (uc4 L n c) l (n - k)) _
  rw [em, v, sub_of n k j e, wl_box L n σ m c hc k j e t x y ht hx hy ut ux uy gt1 gt2 gt3 l hl]

end

section
variable (L : Tr) (g : Q) (σ : Tr → Nat × Nat → Q)

/-- the kernel of the time j -/
def Wo (q : Nat) (l : Ob) (j : Nat) : MP := kg (L.1 * L.2.1 * L.2.2) (L.1 * L.2.1 * L.2.2 * 3) (od q) g (Ps L σ) (Ts L) (wl L σ l j)

theorem wo_dom (hσ : ∀ z p, ab ratR ratO (σ z p) ratR.one) (q m : Nat) (l : Ob) (hl : Ok L m l) (j : Nat) : Dom (Sl L) (Wo L g σ q l j) (Vm L g σ q) :=
  kg_dom (L.1 * L.2.1 * L.2.2) (L.1 * L.2.1 * L.2.2 * 3) (od q) g (Ps L σ) (Ts L) (ps_lt L σ) (ts_lt L) q rfl _ (fun t x y ht hx hy ut ux uy => wl_ab L σ hσ m j t x y ht hx hy ut ux uy l hl)

/-- **the trace with the factors at the times 0, ..., m** -/
theorem tr_obs (q r m : Nat) (l : Ob) (hl : Ok L m l) : tr (L.1 * L.2.1 * L.2.2 * 3) (kq (L.1 * L.2.1 * L.2.2) (L.1 * L.2.1 * L.2.2 * 3) (FO L (r + 1 + m) (od q) g σ l) (r + 1 + m)) =
    tr (Sl L) (cmp (Sl L) (Pc (Sl L) (Wo L g σ q l) m) (kp (Sl L) (Vm L g σ q) r)) := by
  refine tr_ext _ _ _ (kq_ins (L.1 * L.2.1 * L.2.2 * 3) (L.1 * L.2.1 * L.2.2) (FO L (r + 1 + m) (od q) g σ l) (Vm L g σ q) r (fun k hk => ?_) m (Wo L g σ q l) (fun j i e => ?_))
  · obtain ⟨d, hd⟩ := LibNatSub.le_ex hk
    intro x y hx hy ux uy
    refine iL_ext _ _ _ _ _ (fun t ht ut => ?_)
    have f := fe_no L g σ (od q) t x y ht hx hy ut ux uy
    have cc : t ++ cat [x, y] = cat [t, x, y] := rfl
    rw [cc]
    show evC SU2.N (mpMul (wl L σ l (r + 1 + m - k)) (Fe (L.1 * L.2.1 * L.2.2) (L.1 * L.2.1 * L.2.2 * 3) (od q) g (Ps L σ) (Ts L) no)) (cat [t, x, y]) = _
    rw [em, f, sub_of (r + 1 + m) k (m + d + 1) (by rw [hd]; lib_nat), wl_one L σ m d _ l hl, cat3]
    exact ratR.one_mul _
  · intro x y hx hy ux uy
    refine iL_ext _ _ _ _ _ (fun t ht ut => ?_)
    have f := fe_no L g σ (od q) t x y ht hx hy ut ux uy
    have cc : t ++ cat [x, y] = cat [t, x, y] := rfl
    rw [cc]
    show evC SU2.N (mpMul (wl L σ l (r + 1 + m - (r + 1 + i))) (Fe (L.1 * L.2.1 * L.2.2) (L.1 * L.2.1 * L.2.2 * 3) (od q) g (Ps L σ) (Ts L) no)) (cat [t, x, y]) = evC SU2.N (mpMul (wl L σ l j) (Fk (L.1 * L.2.1 * L.2.2) (L.1 * L.2.1 * L.2.2 * 3) (od q) g (Ps L σ) (Ts L))) (cat [t, x, y])
    rw [em, em, f, sub_of (r + 1 + m) (r + 1 + i) j (by rw [← e]; lib_nat), cat3]

/-! ## the box -/

/-- the product of the plaquettes in the links of the box -/
def Op (n : Nat) : Ob → MP
  | [] => mpC ratR.one
  | e :: l => mpMul (YL 2 ratR.one [lk (bx L n) (sg4 L σ (fun _ => no)) (z4 e.1 e.2.1) e.2.2]) (Op n l)

theorem op_val (n m : Nat) (hm : m ≤ n) (c : Cf) (hc : c.length = nG (bx L n)) (uc : UC c) : ∀ l : Ob, Ok L m l →
    evC SU2.N (Op L σ n l) c = vO L n σ (fun z μ => lq c (ix (bx L n) z μ)) l
  | [], _ => ec _ _
  | e :: l, hl => by
    have h1 := hl e (List.Mem.head _)
    have hz : InS (bx L n) (z4 e.1 e.2.1) := ⟨h1.1.1, h1.1.2.1, h1.1.2.2, Nat.lt_succ_of_le (Nat.le_trans h1.2.1 hm)⟩
    have b := TwistBox.pls_lt e.2.2 (pl_mem _ h1.2.2)
    have v : evC SU2.N (YL 2 ratR.one [lk (bx L n) (sg4 L σ (fun _ => no)) (z4 e.1 e.2.1) e.2.2]) c = ss (tm ratR.one (lq c)) [lk (bx L n) (sg4 L σ (fun _ => no)) (z4 e.1 e.2.1) e.2.2] :=
      yl_val ratR.one c uc _ (fun a ha => by
        rw [hc]
        cases ha with
        | head => exact ⟨GBox.ix_lt _ _ _ hz b.1, GBox.ix_lt _ _ _ (GBox.nx_in _ _ hz _) b.2, GBox.ix_lt _ _ _ (GBox.nx_in _ _ hz _) b.1, GBox.ix_lt _ _ _ hz b.2⟩
        | tail _ h' => exact nomatch h')
    show evC SU2.N (mpMul _ (Op L σ n l)) c = ratR.mul _ _
    rw [em, v, GBox.ss_one, op_val n m hm c hc uc l (ok_tl L m e l hl)]
    rfl

/-- the integrand -/
def oI (n q : Nat) (l : Ob) : MP :=
  mpMul (mpC (ratR.mul (cfQ (od q)) (cN ratR (od q)))) (mpMul (Op L σ n l) (Eh (YL 2 (b2 g) (Lg (bx L n) (sg4 L σ (fun _ => no)))) (2 * q + 1)))

/-- **the insertion of the product of the plaquettes in the box** -/
def oq (n : Nat) (l : Ob) : Sq := fun q => integN SU2 haarSU2 (nG (bx L n)) (oI L g σ n q l)

variable (hg : ratO.le ratR.zero g) (hσ : ∀ z p, ab ratR ratO (σ z p) ratR.one)

/-- the normalised trace -/
def ot (r m : Nat) (l : Ob) : Sq := fun q => ratR.mul (pr (fun _ => cfQ (od q)) (r + 1 + m + 1)) (tr (Sl L) (cmp (Sl L) (Pc (Sl L) (Wo L g σ q l) m) (kp (Sl L) (Vm L g σ q) r)))

set_option maxHeartbeats 2000000 in
include hg hσ in
/-- **the trace and the box have the same limit** -/
theorem obs_cl (r m : Nat) (l : Ob) (hl : Ok L m l) : Eq2 (ot L g σ r m l) (oq L g σ (r + 1 + m) l) := fun δ hδ => by
  have s0 : ∀ q, integN SU2 haarSU2 (D (L.1 * L.2.1 * L.2.2) (L.1 * L.2.1 * L.2.2 * 3) (r + 1 + m) + (L.1 * L.2.1 * L.2.2 * 3))
      (mpMul (mpC (pr (fun _ => cfQ (od q)) (r + 1 + m + 1))) (Rt (L.1 * L.2.1 * L.2.2) (L.1 * L.2.1 * L.2.2 * 3) (FO L (r + 1 + m) (od q) g σ l) (r + 1 + m))) = ot L g σ r m l q := fun q => by
    refine (HaarGenE.integN_smul SU2 haarSU2 _ _ _).trans (congrArg (ratR.mul (pr (fun _ => cfQ (od q)) (r + 1 + m + 1))) ?_)
    rw [← tr_rt]
    exact tr_obs L g σ q r m l hl
  generalize ot L g σ r m l = X at s0 ⊢
  revert s0
  have hm : m ≤ r + 1 + m := Nat.le_add_left _ _
  revert hm
  generalize r + 1 + m = n
  intro hm s0
  obtain ⟨e, he, e2⟩ := half δ hδ
  have b0 := by_nn L g hg σ hσ
  have X0 : ratO.le ratR.zero (sumR ratR (fun _ => bY L g) (n + 1)) := ExpProdTail.sumR_nn ratR ratO _ (fun _ => b0) (n + 1)
  obtain ⟨N0, h0⟩ := TruncErr.T_small (bY L g) e (to_nn _ b0) (to_nn e he.1) he.2 n
  obtain ⟨N1, h1⟩ := ExpSmall.tail_small (sumR ratR (fun _ => bY L g) (n + 1)) e (to_nn _ X0) (to_nn e he.1) he.2
  refine ⟨N0 + N1, fun i => ?_⟩
  have t0 : ratO.le (Er (od (N0 + N1 + i)) (n + 1) (fun _ => bY L g)) e := by
    have a := h0 (N0 + (N1 + N1) + (i + i) + 2)
    rw [show N0 + (N0 + (N1 + N1) + (i + i) + 2) = od (N0 + N1 + i) by
      show _ = 2 * (N0 + N1 + i) + 2
      lib_nat] at a
    exact a
  have t1 : ratO.le (ratR.mul (cfQ (od (N0 + N1 + i))) (pwR ratR (sumR ratR (fun _ => bY L g) (n + 1)) (od (N0 + N1 + i)))) e := by
    have a := (h1 (N1 + (N0 + N0) + (i + i) + 2)).2
    rw [show N1 + (N1 + (N0 + N0) + (i + i) + 2) = od (N0 + N1 + i) by
      show _ = 2 * (N0 + N1 + i) + 2
      lib_nat, ExpRat.et_eq] at a
    exact a
  generalize N0 + N1 + i = q at t0 t1 ⊢
  obtain ⟨H, hH, hv⟩ := recode_ex (ccast (nB L n) (C4 (bx L n))) (cT L n) (oI L g σ n q l)
  have rr := int_w (D (L.1 * L.2.1 * L.2.2) (L.1 * L.2.1 * L.2.2 * 3) n + (L.1 * L.2.1 * L.2.2 * 3))
    (mpMul (mpC (pr (fun _ => cfQ (od q)) (n + 1))) (Rt (L.1 * L.2.1 * L.2.2) (L.1 * L.2.1 * L.2.2 * 3) (FO L n (od q) g σ l) n)) H
    (fun c => vO L n σ (uc4 L n c) l)
    (fun c => prodR ratR cfQ (od q) (fun k => Yj L n g σ (fun _ => no) (uc4 L n c) (n - k)) (n + 1))
    (fun c => expR ratR cfQ (2 * q + 1) (Act (bx L n) (sg4 L σ (fun _ => no)) (b2 g) (uc4 L n c))) (ratR.add e e)
    (fun c _ uc => vo_ab L n σ hσ (uc4 L n c) (fun z μ => lq_un c _ uc) l)
    (fun c _ uc => by
      have xb : ∀ k, ab ratR ratO (Yj L n g σ (fun _ => no) (uc4 L n c) (n - k)) (bY L g) := fun k => yj_ab L n g hg σ hσ _ _ (fun z μ => lq_un c _ uc) (n - k)
      have s := step_act L n g σ (fun _ => no) (uc4 L n c) (fun k => Yj L n g σ (fun _ => no) (uc4 L n c) (n - k)) (fun k j e => by
        show Yj L n g σ (fun _ => no) (uc4 L n c) (n - k) = _
        rw [sub_of n k j e])
      have p1 := RadMom.ab_le ratR ratO _ _ _ (prod_close (od q) (n + 1) _ (fun _ => bY L g) xb) t0
      have p2 := RadMom.ab_le ratR ratO _ _ _ (ab_mul2 _ _ _ _ (ab_self _ (ExpRat.cfQ_nn (od q))) (pw_ab _ _ (sum_ab _ _ xb (n + 1)) (od q))) t1
      have w := ab_add ratR ratO _ _ _ _ p1 p2
      unfold Er at w
      rw [s] at w
      have l' : expR ratR cfQ (od q) (Act (bx L n) (sg4 L σ (fun _ => no)) (b2 g) (uc4 L n c)) =
        ratR.add (expR ratR cfQ (2 * q + 1) (Act (bx L n) (sg4 L σ (fun _ => no)) (b2 g) (uc4 L n c))) (ratR.mul (cfQ (od q)) (pwR ratR (Act (bx L n) (sg4 L σ (fun _ => no)) (b2 g) (uc4 L n c)) (od q))) := rfl
      rw [l'] at w
      revert w
      generalize prodR ratR cfQ (od q) (fun k => Yj L n g σ (fun _ => no) (uc4 L n c) (n - k)) (n + 1) = x1
      generalize expR ratR cfQ (2 * q + 1) (Act (bx L n) (sg4 L σ (fun _ => no)) (b2 g) (uc4 L n c)) = x2
      generalize ratR.mul (cfQ (od q)) (pwR ratR (Act (bx L n) (sg4 L σ (fun _ => no)) (b2 g) (uc4 L n c)) (od q)) = x3
      intro w
      rw [show ratR.add x1 (ratR.neg x2) = ratR.add (ratR.add x1 (ratR.neg (ratR.add x2 x3))) x3 by lib_ring]
      exact w)
    (fun c hc uc => by
      rw [TrBox.ev_sc, rt_obs L n (od q) g σ m hm l hl c hc uc, ← pr_norm]
      generalize pr (fun _ => cfQ (od q)) (n + 1) = x1
      generalize vO L n σ (uc4 L n c) l = x2
      generalize pr (fun k => PolyJensen.E ratR (Yj L n g σ (fun _ => no) (uc4 L n c) (n - k)) (od q)) (n + 1) = x3
      show ratR.mul x1 (ratR.mul x2 x3) = ratR.mul x2 (ratR.mul x1 x3)
      lib_ring)
    (fun c hc uc => by
      obtain ⟨c', hc', uc', hk, ev⟩ := hv c hc uc
      have hc2 := hc'.trans (nB L n).symm
      have u : ∀ y μ, InS (bx L n) y → μ < 4 → lq c' (ix (bx L n) y μ) = uc4 L n c y μ := fun y μ hy hμ => by
        refine lq_eq c c' _ _ ?_ ?_ (hk (y, μ) ⟨hy, hμ⟩).symm
        · rw [hc]
          exact (cT L n).lt (y, μ) ⟨hy, hμ⟩
        · rw [hc', ← nB L n]
          exact GBox.ix_lt _ y μ hy hμ
      have a1 : Act (bx L n) (sg4 L σ (fun _ => no)) (b2 g) (fun z μ => lq c' (ix (bx L n) z μ)) = Act (bx L n) (sg4 L σ (fun _ => no)) (b2 g) (uc4 L n c) := act_ext _ _ _ _ _ u
      have a2 := vo_ext L n σ (fun z μ => lq c' (ix (bx L n) z μ)) (uc4 L n c) u m hm l hl
      rw [ev]
      unfold oI
      rw [em, em, ec, zg_val (bx L n) _ (b2 g) _ c' hc2 uc', op_val L σ n m hm c' hc2 uc' l hl, a1, a2, ← e_norm,
        show ratR.mul (cfQ (od q)) (cN ratR (od q)) = cfQ (2 * q + 1) from cf_st (2 * q + 1)]
      generalize cfQ (2 * q + 1) = x1
      generalize vO L n σ (uc4 L n c) l = x2
      generalize PolyJensen.E ratR (Act (bx L n) (sg4 L σ (fun _ => no)) (b2 g) (uc4 L n c)) (2 * q + 1) = x3
      lib_ring)
  have s2 : integN SU2 haarSU2 (D (L.1 * L.2.1 * L.2.2) (L.1 * L.2.1 * L.2.2 * 3) n + (L.1 * L.2.1 * L.2.2 * 3)) H = oq L g σ n l q := by
    unfold oq
    rw [nB L n]
    exact hH
  rw [s0, s2, e2] at rr
  exact rr

end

end ObsBox

#print axioms ObsBox.pr_tm
#print axioms ObsBox.wp_box
#print axioms ObsBox.wl_ab
#print axioms ObsBox.pr_vl
#print axioms ObsBox.rt_obs
#print axioms ObsBox.wo_dom
#print axioms ObsBox.tr_obs
#print axioms ObsBox.obs_cl
