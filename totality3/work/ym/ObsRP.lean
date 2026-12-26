/-
  ym/ObsRP — T45, CL3, local observables, step 11 for plaquettes: the reflection in time of a product of plaquettes and its trace.
  A plaquette in a slice at the time j goes to the slice at the time m + 1 − j, a time plaquette of the step j to the step m − j.
    kg_av, kg_ve, kg_sy   values of the step kernel with a weight: a function of the first slice comes out, equal weights give equal
               kernels, and the kernel is symmetric when the weight is invariant under the exchange of the slices
    wl_val     the weight of the time j is (the plaquettes in the slice j) times (the time plaquettes of the step j)
    rl, rl_val the reflected product and its weights
    rev_obs    **the transpose of the kernels of the times 0, ..., m, composed with one free step, is the product of the kernels of the
               reflected observable at the times 0, ..., m + 1**
    mg_ch      two products of plaquettes with free steps between them are one product of plaquettes
    rf_tr      the trace of ym/ObsRefl for two observables is the trace with the insertion of (reflected one) × (shifted other one)
    rp_obs     **the trace with (reflection of l) × l inserted is nonnegative**, at every truncation, every coupling and every box
  Lean 4 core only, no axioms.
-/
import ym.ObsRefl
import ym.ObsBox

namespace ObsRP

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing HaarGenP HaarGenI SphPos IntPos LinkOut SlabInt PermLink SliceKer LatKer BoxKer BoxIter TrBox
open TwistGap UnitAct IntStar
open RadMom (ab)
open OpPow (evm)
open StepIns (tw tw_val)
open TimeIns (tz tz_lt)
open TrIns (p3)
open PlaqMean (ec)
open BoxDbl (b2 Vm vsy)
open GSeq (od)
open MultiIns (kg Pc)
open LocIns (Tp)
open ObsBox (Ob Ok ok_tl Pl wl wp ws ws_val wp_sp Wo ev_cond beq_mir beq_hi beq_lo wl_one)
open ObsRefl

/-! ## the step kernel with a weight -/

section
variable (M S N : Nat) (g : Q) (Ps : List Pq) (Ts : List (Nat × Nat × Nat))

theorem kg_av (w w' : MP) (a : Cf → Q)
    (h : ∀ t x y : Cf, t.length = M → x.length = S → y.length = S → UC t → UC x → UC y → evC SU2.N w (t ++ (x ++ y)) = ratR.mul (a x) (evC SU2.N w' (t ++ (x ++ y)))) :
    AV S a (kg M S N g Ps Ts w') (kg M S N g Ps Ts w) := fun x y hx hy ux uy => by
  show evC SU2.N (iL M (mpMul w (Fk M S N g Ps Ts))) (x ++ (y ++ [])) = ratR.mul (a x) (evC SU2.N (iL M (mpMul w' (Fk M S N g Ps Ts))) (x ++ (y ++ [])))
  rw [apnil, iL_fz, iL_fz]
  refine Eq.trans ?_ (HaarGenS.integN_scale SU2 haarSU2 M (a x) _)
  refine int_eq M _ _ (fun t ht ut => ?_)
  rw [HaarGenE.evC_scale0 SU2, fz_val M _ t _ ht, fz_val M _ t _ ht, evm, evm, h t x y ht hx hy ut ux uy]
  exact ratR.mul_assoc _ _ _

theorem kg_ve (w w' : MP)
    (h : ∀ t x y : Cf, t.length = M → x.length = S → y.length = S → UC t → UC x → UC y → evC SU2.N w (t ++ (x ++ y)) = evC SU2.N w' (t ++ (x ++ y))) :
    VE S (kg M S N g Ps Ts w) (kg M S N g Ps Ts w') := fun x y hx hy ux uy => by
  show evC SU2.N (iL M (mpMul w (Fk M S N g Ps Ts))) (x ++ (y ++ [])) = evC SU2.N (iL M (mpMul w' (Fk M S N g Ps Ts))) (x ++ (y ++ []))
  rw [apnil]
  exact iL_ext M _ _ _ _ (fun t ht ut => by rw [evm, evm, h t x y ht hx hy ut ux uy])

theorem kg_one (w : MP) (h : ∀ t x y : Cf, t.length = M → x.length = S → y.length = S → UC t → UC x → UC y → evC SU2.N w (t ++ (x ++ y)) = ratR.one) :
    VE S (kg M S N g Ps Ts w) (ker M S N g Ps Ts) := fun x y hx hy ux uy => by
  show evC SU2.N (iL M (mpMul w (Fk M S N g Ps Ts))) (x ++ (y ++ [])) = evC SU2.N (iL M (Fk M S N g Ps Ts)) (x ++ (y ++ []))
  rw [apnil]
  exact iL_ext M _ _ _ _ (fun t ht ut => by
    rw [evm, h t x y ht hx hy ut ux uy]
    exact ratR.one_mul _)

variable (hP : ∀ e, e ∈ Ps → Lt S e) (hT : ∀ τ, τ ∈ Ts → τ.1 < S ∧ τ.2.1 < M ∧ τ.2.2 < M)
include hP hT

theorem kg_sy (w : MP) (h : ∀ t t' x y : Cf, t.length = M → t'.length = M → x.length = S → y.length = S → UC t → UC t' → UC x → UC y → (∀ b, b < M → lq t' b = qc ratR (lq t b)) →
      evC SU2.N w (t' ++ (x ++ y)) = evC SU2.N w (t ++ (y ++ x))) : Sy S (kg M S N g Ps Ts w) := fun x y hx hy ux uy => by
  show evC SU2.N (iL M (mpMul w (Fk M S N g Ps Ts))) (x ++ (y ++ [])) = evC SU2.N (iL M (mpMul w (Fk M S N g Ps Ts))) (y ++ (x ++ []))
  rw [apnil, apnil, iL_fz, iL_fz]
  refine int_star M _ _ (fun t t' ht ht' ut ut' hc => ?_)
  rw [fz_val M _ t' _ ht', fz_val M _ t _ ht, evm, evm, h t t' x y ht ht' hx hy ut ut' ux uy hc,
    act_val M S N g Ps Ts hP hT t' x y ht' hx hy ut' ux uy, act_val M S N g Ps Ts hP hT t y x ht hy hx ut uy ux]
  refine congrArg (fun z => ratR.mul (evC SU2.N w (t ++ (y ++ x))) (PolyJensen.E ratR z N)) ?_
  rw [ss_ext (ta g t' x y) (ta g t y x) Ts (fun τ hτ => by
    obtain ⟨_, h2, h3⟩ := hT τ hτ
    unfold ta
    rw [hc _ h3, hc _ h2, re4_sw])]
  generalize ss (ta g t y x) Ts = a
  generalize ss (tm g (lq x)) Ps = b
  generalize ss (tm g (lq y)) Ps = c
  lib_ring

end

/-! ## the weights of one step -/

theorem alg (s b bS bT : Bool) (T S A B : Q) (h : b = cond s bT bS) :
    ratR.mul (cond b (cond s T S) ratR.one) (ratR.mul A B) = ratR.mul (ratR.mul (cond s ratR.one (cond bS S ratR.one)) A) (ratR.mul (cond s (cond bT T ratR.one) ratR.one) B) := by
  rw [h]
  cases s with
  | true =>
    show ratR.mul (cond bT T ratR.one) (ratR.mul A B) = ratR.mul (ratR.mul ratR.one A) (ratR.mul (cond bT T ratR.one) B)
    generalize cond bT T ratR.one = z
    lib_ring
  | false =>
    show ratR.mul (cond bS S ratR.one) (ratR.mul A B) = ratR.mul (ratR.mul (cond bS S ratR.one) A) (ratR.mul ratR.one B)
    generalize cond bS S ratR.one = z
    lib_ring

theorem cond_q (s : Bool) (v : Q) : cond s v v = v := by
  cases s with
  | true => rfl
  | false => rfl

theorem cond_f (s : Bool) (A A' B : Q) (h : s = false) : cond s A B = cond s A' B := by
  subst h
  rfl

theorem cond_sm (s b : Bool) : b = cond s b b := by
  cases s with
  | true => rfl
  | false => rfl

section
variable (L : Tr) (σ : Tr → Nat × Nat → Q)

/-- a plaquette of the slice x -/
def sv (z : Tr) (p : Nat × Nat) (x : Cf) : Q :=
  ratR.mul (ratR.mul ratR.one (σ z p)) (re4 (lq x (li L z p.1)) (lq x (li L (up3 L z p.1) p.2)) (lq x (li L (up3 L z p.2) p.1)) (lq x (li L z p.2)))

/-- a time plaquette between the slices x and y -/
def tv (τ : Nat × Nat × Nat) (t x y : Cf) : Q := ratR.mul (ratR.mul ratR.one ratR.one) (re4 (lq x τ.1) (lq t τ.2.2) (lq y τ.1) (lq t τ.2.1))

/-- the exchange of the slices for one plaquette -/
theorem tv_fl (τ : Nat × Nat × Nat) (t t' x y : Cf) (h2 : lq t' τ.2.1 = qc ratR (lq t τ.2.1)) (h3 : lq t' τ.2.2 = qc ratR (lq t τ.2.2)) : tv τ t' x y = tv τ t y x := by
  unfold tv
  rw [h3, h2, re4_sw]

/-- the plaquettes in the slice at the time k -/
def va : Ob → Nat → Cf → Q
  | [], _, _ => ratR.one
  | e :: l, k, x => ratR.mul (cond (Nat.beq e.2.2.2 3) ratR.one (cond (Nat.beq k e.2.1) (sv L σ e.1 e.2.2 x) ratR.one)) (va l k x)

/-- the time plaquettes of the step that ends at the time k -/
def vt : Ob → Nat → Cf → Cf → Cf → Q
  | [], _, _, _, _ => ratR.one
  | e :: l, k, t, x, y => ratR.mul (cond (Nat.beq e.2.2.2 3) (cond (Nat.beq k (e.2.1 + 1)) (tv (tz L e.1 e.2.2.1) t x y) ratR.one) ratR.one) (vt l k t x y)

/-- the polynomial with the values vt -/
def wt : Ob → Nat → MP
  | [], _ => mpC ratR.one
  | e :: l, k => mpMul (cond (Nat.beq e.2.2.2 3) (cond (Nat.beq k (e.2.1 + 1)) (tw (L.1 * L.2.1 * L.2.2) (L.1 * L.2.1 * L.2.2 * 3) (tz L e.1 e.2.2.1)) (mpC ratR.one)) (mpC ratR.one)) (wt l k)

theorem sp_f (p : Nat × Nat) (h : p ∈ pl3) : Nat.beq p.2 3 = false := pl3_all (fun p => Nat.beq p.2 3 = false) rfl rfl rfl p h

section
variable (t x y : Cf) (ht : t.length = (L.1 * L.2.1 * L.2.2)) (hx : x.length = (L.1 * L.2.1 * L.2.2 * 3)) (hy : y.length = (L.1 * L.2.1 * L.2.2 * 3)) (ut : UC t) (ux : UC x) (uy : UC y)
include ht hx hy ut ux uy

theorem wp_val (z : Tr) (hz : In L z) (p : Nat × Nat) (hp : Pl p) : evC SU2.N (wp L σ z p) (t ++ (x ++ y)) = cond (Nat.beq p.2 3) (tv (tz L z p.1) t x y) (sv L σ z p x) := by
  cases hp with
  | inl h =>
    rw [wp_sp L σ z p h, sp_f p h]
    exact ws_val L σ z hz p h t x y ht hx ut ux uy
  | inr h =>
    obtain ⟨μ, hμ, e⟩ := h
    subst e
    exact tw_val (L.1 * L.2.1 * L.2.2) (L.1 * L.2.1 * L.2.2 * 3) (tz L z μ) (tz_lt L z hz μ hμ) t x y ht hx hy ut ux uy

theorem wt_val (m k : Nat) : ∀ l : Ob, Ok L m l → evC SU2.N (wt L l k) (t ++ (x ++ y)) = vt L l k t x y
  | [], _ => ec _ _
  | e :: l, hl => by
    have h1 := hl e (List.Mem.head _)
    have f : evC SU2.N (cond (Nat.beq e.2.2.2 3) (cond (Nat.beq k (e.2.1 + 1)) (tw (L.1 * L.2.1 * L.2.2) (L.1 * L.2.1 * L.2.2 * 3) (tz L e.1 e.2.2.1)) (mpC ratR.one)) (mpC ratR.one)) (t ++ (x ++ y)) =
        cond (Nat.beq e.2.2.2 3) (cond (Nat.beq k (e.2.1 + 1)) (tv (tz L e.1 e.2.2.1) t x y) ratR.one) ratR.one := by
      cases h1.2.2 with
      | inl h =>
        rw [sp_f _ h]
        exact ec _ _
      | inr h =>
        obtain ⟨μ, hμ, e'⟩ := h
        have h3 : Nat.beq e.2.2.2 3 = true := by
          rw [e']
          rfl
        have h4 : e.2.2.1 < 3 := by
          rw [e']
          exact hμ
        rw [h3]
        exact ev_cond (Nat.beq k (e.2.1 + 1)) (tw (L.1 * L.2.1 * L.2.2) (L.1 * L.2.1 * L.2.2 * 3) (tz L e.1 e.2.2.1)) (tv (tz L e.1 e.2.2.1) t x y) (t ++ (x ++ y))
          (fun _ => tw_val (L.1 * L.2.1 * L.2.2) (L.1 * L.2.1 * L.2.2 * 3) (tz L e.1 e.2.2.1) (tz_lt L e.1 h1.1 e.2.2.1 h4) t x y ht hx hy ut ux uy)
    show evC SU2.N (mpMul _ (wt L l k)) _ = ratR.mul _ (vt L l k t x y)
    rw [evm, f, wt_val m k l (ok_tl L m e l hl)]

/-- **the weight of the time j** -/
theorem wl_val (m j : Nat) : ∀ l : Ob, Ok L m l → evC SU2.N (wl L σ l j) (t ++ (x ++ y)) = ratR.mul (va L σ l j x) (vt L l (j + 1) t x y)
  | [], _ => (ec _ _).trans (ratR.one_mul _).symm
  | e :: l, hl => by
    have h1 := hl e (List.Mem.head _)
    show evC SU2.N (mpMul (cond (Nat.beq j e.2.1) (wp L σ e.1 e.2.2) (mpC ratR.one)) (wl L σ l j)) (t ++ (x ++ y)) = _
    rw [evm, ev_cond _ _ _ _ (fun _ => wp_val L σ t x y ht hx hy ut ux uy e.1 h1.1 e.2.2 h1.2.2), wl_val m j l (ok_tl L m e l hl)]
    exact alg (Nat.beq e.2.2.2 3) (Nat.beq j e.2.1) (Nat.beq j e.2.1) (Nat.beq j e.2.1) _ _ _ _ (cond_sm _ _)

end

/-- the reflected product -/
def rl (m : Nat) : Ob → Ob
  | [] => []
  | e :: l => (e.1, cond (Nat.beq e.2.2.2 3) (m - e.2.1) (m + 1 - e.2.1), e.2.2) :: rl m l

theorem rl_tm (m a : Nat) (h : a ≤ m) (s : Bool) : ∃ d, m = a + d ∧ m - a = d ∧ m + 1 - a = d + 1 ∧ cond s (m - a) (m + 1 - a) ≤ m + 1 := by
  obtain ⟨d, hd⟩ := LibNatSub.le_ex h
  have e1 : m - a = d := sub_of m a d hd.symm
  have e2 : m + 1 - a = d + 1 := sub_of (m + 1) a (d + 1) (by rw [hd]; rfl)
  refine ⟨d, hd, e1, e2, ?_⟩
  rw [e1, e2]
  have l : d ≤ m := by
    rw [hd]
    exact Nat.le_add_left d a
  cases s with
  | true => exact Nat.le_succ_of_le l
  | false => exact Nat.succ_le_succ l

theorem rl_ok (m : Nat) : ∀ l : Ob, Ok L m l → Ok L (m + 1) (rl m l)
  | [], _ => fun _ h => nomatch h
  | e :: l, hl => fun a ha => by
    have h1 := hl e (List.Mem.head _)
    cases ha with
    | head =>
      obtain ⟨_, _, _, _, h⟩ := rl_tm m e.2.1 h1.2.1 (Nat.beq e.2.2.2 3)
      exact ⟨h1.1, h, h1.2.2⟩
    | tail _ h => exact rl_ok m l (ok_tl L m e l hl) a h

/-- **the weights of the reflected product** -/
theorem rl_val (t x y : Cf) (ht : t.length = (L.1 * L.2.1 * L.2.2)) (hx : x.length = (L.1 * L.2.1 * L.2.2 * 3)) (hy : y.length = (L.1 * L.2.1 * L.2.2 * 3)) (ut : UC t) (ux : UC x) (uy : UC y)
    (m i k : Nat) (hik : i + k = m + 1) : ∀ l : Ob, Ok L m l → evC SU2.N (wl L σ (rl m l) i) (t ++ (x ++ y)) = ratR.mul (va L σ l k x) (vt L l k t x y)
  | [], _ => (ec _ _).trans (ratR.one_mul _).symm
  | e :: l, hl => by
    have h1 := hl e (List.Mem.head _)
    show evC SU2.N (mpMul (cond (Nat.beq i (cond (Nat.beq e.2.2.2 3) (m - e.2.1) (m + 1 - e.2.1))) (wp L σ e.1 e.2.2) (mpC ratR.one)) (wl L σ (rl m l) i)) (t ++ (x ++ y)) = _
    rw [evm, ev_cond _ _ _ _ (fun _ => wp_val L σ t x y ht hx hy ut ux uy e.1 h1.1 e.2.2 h1.2.2), rl_val t x y ht hx hy ut ux uy m i k hik l (ok_tl L m e l hl)]
    refine alg (Nat.beq e.2.2.2 3) _ (Nat.beq k e.2.1) (Nat.beq k (e.2.1 + 1)) _ _ _ _ ?_
    obtain ⟨d, hd, e1, e2, _⟩ := rl_tm m e.2.1 h1.2.1 true
    rw [e1, e2]
    have q1 : Nat.beq i d = Nat.beq k (e.2.1 + 1) := beq_mir i d k (e.2.1 + 1) (by
      rw [Nat.add_comm k i, hik, hd]
      lib_nat)
    have q2 : Nat.beq i (d + 1) = Nat.beq k e.2.1 := beq_mir i (d + 1) k e.2.1 (by
      rw [Nat.add_comm k i, hik, hd]
      lib_nat)
    cases Nat.beq e.2.2.2 3 with
    | true => exact q1
    | false => exact q2

/-- no plaquette lies in the slice m + 1 -/
theorem va_hi (m : Nat) (x : Cf) : ∀ l : Ob, Ok L m l → va L σ l (m + 1) x = ratR.one
  | [], _ => rfl
  | e :: l, hl => by
    obtain ⟨d, hd⟩ := LibNatSub.le_ex (hl e (List.Mem.head _)).2.1
    have b : Nat.beq (m + 1) e.2.1 = false := by
      rw [hd]
      exact beq_hi e.2.1 d
    show ratR.mul (cond (Nat.beq e.2.2.2 3) ratR.one (cond (Nat.beq (m + 1) e.2.1) (sv L σ e.1 e.2.2 x) ratR.one)) (va L σ l (m + 1) x) = ratR.one
    rw [va_hi m x l (ok_tl L m e l hl), b]
    show ratR.mul (cond (Nat.beq e.2.2.2 3) ratR.one ratR.one) ratR.one = ratR.one
    rw [cond_q]
    exact ratR.one_mul _

/-- no step ends at the time 0 -/
theorem vt_0 (t x y : Cf) : ∀ l : Ob, vt L l 0 t x y = ratR.one
  | [] => rfl
  | e :: l => by
    show ratR.mul (cond (Nat.beq e.2.2.2 3) ratR.one ratR.one) (vt L l 0 t x y) = ratR.one
    rw [vt_0 t x y l, cond_q]
    exact ratR.one_mul _

/-- the exchange of the slices -/
theorem vt_fl (m k : Nat) (t t' x y : Cf) (hc : ∀ b, b < (L.1 * L.2.1 * L.2.2) → lq t' b = qc ratR (lq t b)) : ∀ l : Ob, Ok L m l → vt L l k t' x y = vt L l k t y x
  | [], _ => rfl
  | e :: l, hl => by
    have h1 := hl e (List.Mem.head _)
    have ih := vt_fl m k t t' x y hc l (ok_tl L m e l hl)
    have f : cond (Nat.beq e.2.2.2 3) (cond (Nat.beq k (e.2.1 + 1)) (tv (tz L e.1 e.2.2.1) t' x y) ratR.one) ratR.one =
        cond (Nat.beq e.2.2.2 3) (cond (Nat.beq k (e.2.1 + 1)) (tv (tz L e.1 e.2.2.1) t y x) ratR.one) ratR.one := by
      cases h1.2.2 with
      | inl h => exact cond_f _ _ _ _ (sp_f _ h)
      | inr h =>
        obtain ⟨μ, hμ, e'⟩ := h
        have h4 : e.2.2.1 < 3 := by
          rw [e']
          exact hμ
        have τ := tz_lt L e.1 h1.1 e.2.2.1 h4
        rw [tv_fl (tz L e.1 e.2.2.1) t t' x y (hc _ τ.2.1) (hc _ τ.2.2)]
    show ratR.mul (cond (Nat.beq e.2.2.2 3) (cond (Nat.beq k (e.2.1 + 1)) (tv (tz L e.1 e.2.2.1) t' x y) ratR.one) ratR.one) (vt L l k t' x y) =
      ratR.mul (cond (Nat.beq e.2.2.2 3) (cond (Nat.beq k (e.2.1 + 1)) (tv (tz L e.1 e.2.2.1) t y x) ratR.one) ratR.one) (vt L l k t y x)
    rw [f, ih]

end

/-! ## the reflection of the kernels -/

section
variable (L : Tr) (g : Q) (σ : Tr → Nat × Nat → Q)

/-- the kernel of the time plaquettes of the step j -/
def Bk' (q : Nat) (l : Ob) (j : Nat) : MP := kg (L.1 * L.2.1 * L.2.2) (L.1 * L.2.1 * L.2.2 * 3) (od q) g (Ps L σ) (Ts L) (wt L l (j + 1))

theorem rev_obs (q m : Nat) (l : Ob) (hl : Ok L m l) :
    VE (Sl L) (cmp (Sl L) (Tp (Sl L) (Pc (Sl L) (Wo L g σ q l) m)) (Vm L g σ q)) (Pc (Sl L) (Wo L g σ q (rl m l)) (m + 1)) := by
  refine rev_ch (Sl L) m (fun j => va L σ l j) (Bk' L g σ q l) (Wo L g σ q l) (Wo L g σ q (rl m l)) (Vm L g σ q) (fun j _ => ?_) (fun j _ => ?_) ?_ (fun i j e _ => ?_) ?_
  · refine kg_sy (L.1 * L.2.1 * L.2.2) (L.1 * L.2.1 * L.2.2 * 3) (od q) g (Ps L σ) (Ts L) (ps_lt L σ) (ts_lt L) _ (fun t t' x y ht ht' hx hy ut ut' ux uy hc => ?_)
    rw [wt_val L t' x y ht' hx hy ut' ux uy m (j + 1) l hl, wt_val L t y x ht hy hx ut uy ux m (j + 1) l hl]
    exact vt_fl L m (j + 1) t t' x y hc l hl
  · refine kg_av (L.1 * L.2.1 * L.2.2) (L.1 * L.2.1 * L.2.2 * 3) (od q) g (Ps L σ) (Ts L) _ _ _ (fun t x y ht hx hy ut ux uy => ?_)
    rw [wl_val L σ t x y ht hx hy ut ux uy m j l hl, wt_val L t x y ht hx hy ut ux uy m (j + 1) l hl]
  · refine kg_ve (L.1 * L.2.1 * L.2.2) (L.1 * L.2.1 * L.2.2 * 3) (od q) g (Ps L σ) (Ts L) _ _ (fun t x y ht hx hy ut ux uy => ?_)
    rw [wt_val L t x y ht hx hy ut ux uy m (m + 1) l hl, rl_val L σ t x y ht hx hy ut ux uy m 0 (m + 1) (Nat.zero_add _) l hl, va_hi L σ m x l hl]
    exact (ratR.one_mul _).symm
  · refine kg_av (L.1 * L.2.1 * L.2.2) (L.1 * L.2.1 * L.2.2 * 3) (od q) g (Ps L σ) (Ts L) _ _ _ (fun t x y ht hx hy ut ux uy => ?_)
    rw [rl_val L σ t x y ht hx hy ut ux uy m i (j + 1) (by rw [← e]; rfl) l hl, wt_val L t x y ht hx hy ut ux uy m (j + 1) l hl]
  · have a : AV (Sl L) (va L σ l 0) _ (Wo L g σ q (rl m l) (m + 1)) :=
      kg_av (L.1 * L.2.1 * L.2.2) (L.1 * L.2.1 * L.2.2 * 3) (od q) g (Ps L σ) (Ts L) (wl L σ (rl m l) (m + 1)) (mpC ratR.one) (va L σ l 0) (fun t x y ht hx hy ut ux uy => by
        rw [rl_val L σ t x y ht hx hy ut ux uy m (m + 1) 0 rfl l hl, vt_0, ec])
    have b := kg_one (L.1 * L.2.1 * L.2.2) (L.1 * L.2.1 * L.2.2 * 3) (od q) g (Ps L σ) (Ts L) (mpC ratR.one) (fun t x y _ _ _ _ _ _ => ec _ _)
    intro x y hx hy ux uy
    exact (a x y hx hy ux uy).trans (congrArg (ratR.mul (va L σ l 0 x)) (b x y hx hy ux uy))

/-! ## two observables with free steps between them -/

/-- the product T steps later -/
def sh (T : Nat) : Ob → Ob
  | [] => []
  | e :: l => (e.1, T + e.2.1, e.2.2) :: sh T l

theorem beq_sh : ∀ T a b : Nat, Nat.beq (T + a) (T + b) = Nat.beq a b
  | 0, a, b => by rw [Nat.zero_add, Nat.zero_add]
  | T + 1, a, b => by
    rw [show T + 1 + a = T + a + 1 by lib_nat, show T + 1 + b = T + b + 1 by lib_nat]
    exact beq_sh T a b

theorem wl_sh (T j : Nat) : ∀ l : Ob, wl L σ (sh T l) (T + j) = wl L σ l j
  | [] => rfl
  | e :: l => by
    show mpMul (cond (Nat.beq (T + j) (T + e.2.1)) (wp L σ e.1 e.2.2) (mpC ratR.one)) (wl L σ (sh T l) (T + j)) = _
    rw [beq_sh, wl_sh T j l]
    rfl

/-- before the time T there is no plaquette -/
theorem wl_lo (j d : Nat) (c : Cf) : ∀ l : Ob, evC SU2.N (wl L σ (sh (j + d + 1) l) j) c = ratR.one
  | [] => ec _ _
  | e :: l => by
    show evC SU2.N (mpMul (cond (Nat.beq j (j + d + 1 + e.2.1)) (wp L σ e.1 e.2.2) (mpC ratR.one)) (wl L σ (sh (j + d + 1) l) j)) c = _
    rw [show j + d + 1 + e.2.1 = j + (d + e.2.1) + 1 by lib_nat, beq_lo j (d + e.2.1), evm, wl_lo j d c l]
    exact (congrArg (fun z => ratR.mul z ratR.one) (ec ratR.one c)).trans (ratR.one_mul _)

theorem wl_app (j : Nat) (c : Cf) (l2 : Ob) : ∀ l : Ob, evC SU2.N (wl L σ (l ++ l2) j) c = ratR.mul (evC SU2.N (wl L σ l j) c) (evC SU2.N (wl L σ l2 j) c)
  | [] => by
    show evC SU2.N (wl L σ l2 j) c = ratR.mul (evC SU2.N (mpC ratR.one) c) _
    rw [ec]
    exact (ratR.one_mul _).symm
  | e :: l => by
    show evC SU2.N (mpMul _ (wl L σ (l ++ l2) j)) c = ratR.mul (evC SU2.N (mpMul _ (wl L σ l j)) c) _
    rw [evm, evm, wl_app j c l2 l]
    exact (ratR.mul_assoc _ _ _).symm

/-- the first observable at the times 0, ..., m1, then r + 1 free steps, then the second one -/
def mg (m1 r : Nat) (l l2 : Ob) : Ob := l ++ sh (m1 + 1 + (r + 1)) l2

theorem mg_ch (q m1 r m : Nat) (l l2 : Ob) (hl : Ok L m1 l) :
    VE (Sl L) (cmp (Sl L) (Pc (Sl L) (Wo L g σ q l) m1) (cmp (Sl L) (kp (Sl L) (Vm L g σ q) r) (Pc (Sl L) (Wo L g σ q l2) m)))
      (Pc (Sl L) (Wo L g σ q (mg m1 r l l2)) (m1 + 1 + (r + 1 + m))) := by
  refine ve_sm _ _ _ (ve_tr _ _ _ _ (pc_add (Sl L) m1 (r + 1 + m) _) ?_)
  refine cmp_ext _ _ _ _ _ (pc_ext (Sl L) m1 _ _ (fun j hj => ?_)) (ve_tr _ _ _ _ (pc_add (Sl L) r m _) (cmp_ext _ _ _ _ _ (pc_kp (Sl L) _ r _ (fun j hj => ?_)) (pc_ext (Sl L) m _ _ (fun j _ => ?_))))
  · obtain ⟨d, hd⟩ := LibNatSub.le_ex hj
    refine kg_ve (L.1 * L.2.1 * L.2.2) (L.1 * L.2.1 * L.2.2 * 3) (od q) g (Ps L σ) (Ts L) _ _ (fun t x y _ _ _ _ _ _ => ?_)
    unfold mg
    rw [wl_app, show m1 + 1 + (r + 1) = j + (d + 1 + r) + 1 by rw [hd]; lib_nat, wl_lo]
    generalize evC SU2.N (wl L σ l j) (t ++ (x ++ y)) = z
    lib_ring
  · obtain ⟨d, hd⟩ := LibNatSub.le_ex hj
    refine kg_one (L.1 * L.2.1 * L.2.2) (L.1 * L.2.1 * L.2.2 * 3) (od q) g (Ps L σ) (Ts L) _ (fun t x y _ _ _ _ _ _ => ?_)
    unfold mg
    rw [wl_app, show m1 + 1 + (r + 1) = m1 + 1 + j + d + 1 by rw [hd]; lib_nat, wl_lo, show m1 + 1 + j = m1 + j + 1 by lib_nat, wl_one L σ m1 j _ l hl]
    exact ratR.one_mul _
  · refine kg_ve (L.1 * L.2.1 * L.2.2) (L.1 * L.2.1 * L.2.2 * 3) (od q) g (Ps L σ) (Ts L) _ _ (fun t x y _ _ _ _ _ _ => ?_)
    unfold mg
    rw [wl_app, show m1 + 1 + (r + 1 + j) = m1 + 1 + (r + 1) + j by lib_nat, wl_sh, show m1 + 1 + (r + 1) + j = m1 + (r + 1 + j) + 1 by lib_nat, wl_one L σ m1 (r + 1 + j) _ l hl]
    exact ratR.one_mul _

/-- (reflection of l) × l2, with n + n + 1 free steps between them -/
def rm (n m : Nat) (l l2 : Ob) : Ob := mg (m + 1) (n + n) (rl m l) l2

/-- the bilinear form of the reflection, with 2 n + 2 free steps on one side and 2 n' + 2 on the other -/
def TF (q n n' : Nat) (A B : MP) : Q :=
  tr (Sl L) (cmp (Sl L) (Tp (Sl L) A) (cmp (Sl L) (kp (Sl L) (Vm L g σ q) (n + n + 1)) (cmp (Sl L) B (kp (Sl L) (Vm L g σ q) (n' + n' + 1)))))

theorem rf_tr (q n n' m : Nat) (l l2 : Ob) (hl : Ok L m l) : TF L g σ q n n' (Pc (Sl L) (Wo L g σ q l) m) (Pc (Sl L) (Wo L g σ q l2) m) =
    tr (Sl L) (cmp (Sl L) (Pc (Sl L) (Wo L g σ q (rm n m l l2)) (m + 1 + 1 + (n + n + 1 + m))) (kp (Sl L) (Vm L g σ q) (n' + n' + 1))) := by
  have r := ve_refl (Sl L)
  have h1 := rev_obs L g σ q m l hl
  have h2 := mg_ch L g σ q (m + 1) (n + n) m (rl m l) l2 (rl_ok L m l hl)
  refine tr_ext _ _ _ ?_
  refine ve_tr _ _ _ _ (cmp_ext _ _ _ _ _ (r _) (assoc (Sl L) (Vm L g σ q) (kp (Sl L) (Vm L g σ q) (n + n)) _)) ?_
  refine ve_tr _ _ _ _ (ve_sm _ _ _ (assoc (Sl L) _ (Vm L g σ q) _)) ?_
  refine ve_tr _ _ _ _ (cmp_ext _ _ _ _ _ h1 (ve_sm _ _ _ (assoc (Sl L) (kp (Sl L) (Vm L g σ q) (n + n)) _ _))) ?_
  refine ve_tr _ _ _ _ (ve_sm _ _ _ (assoc (Sl L) _ _ _)) ?_
  exact cmp_ext _ _ _ _ _ h2 (r _)

/-- the form is nonnegative on the diagonal, for every kernel -/
theorem tf_nn (q n n' : Nat) (A : MP) : ratO.le ratR.zero (TF L g σ q n n' A A) := rp_kp (Sl L) (Vm L g σ q) A (vsy L g σ q) n n'

/-- **reflection positivity for a product of plaquettes** -/
theorem rp_obs (q n n' m : Nat) (l : Ob) (hl : Ok L m l) :
    ratO.le ratR.zero (tr (Sl L) (cmp (Sl L) (Pc (Sl L) (Wo L g σ q (rm n m l l)) (m + 1 + 1 + (n + n + 1 + m))) (kp (Sl L) (Vm L g σ q) (n' + n' + 1)))) := by
  rw [← rf_tr L g σ q n n' m l l hl]
  exact tf_nn L g σ q n n' _

end

end ObsRP

#print axioms ObsRP.wl_val
#print axioms ObsRP.rl_val
#print axioms ObsRP.rev_obs
#print axioms ObsRP.mg_ch
#print axioms ObsRP.rf_tr
#print axioms ObsRP.rp_obs
