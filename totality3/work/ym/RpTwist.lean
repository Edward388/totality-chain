/-
  ym/RpTwist — T45, CL1-a4: a twist of the plane (0,1) does not increase the partition function, by reflection positivity in direction 0.
  Every plaquette sum with signs is A + θB, with A, B on the half 0 ≤ x_0 ≤ 2^j (plaquettes inside the two fixed planes count one half in
  each part).  The sheet of the plane (0,1) lies in A only; in A + θA it occurs at x_0 = 0 and at x_0 = −1, and the two sheets cancel by
  the change of link signs of ym/LinkGauge.
    zt          the truncated partition function Σ_{n ≤ N} ∫ Y^n/n! with the plaquette signs s; tl_zt: N! zt is TL of ym/LinkSign
    tw_gen      **2 Z(sheet · s) ≤ Z(two sheets · s) + Z(s) + 4 T_N**, every gauge group, s any signs invariant under the reflection
    tw_su2      SU(2): Z(sheet · s) ≤ Z(s) + 2 T_N
    zt_one      **SU(2): Z{(0,1)} ≤ Z{} + δ** for every δ > 0 and all large orders
    zt_two      **SU(2): Z{(0,1),(2,3)} ≤ Z{(2,3)} + δ** for every δ > 0 and all large orders
  These are bounds by reflection in direction 0; the ratio of ym/TwistBox divides by Z{(0,1)} and needs the direction 2.
  Lean 4 core only, no axioms.
-/
import ym.RpPlaq
import ym.RpLim
import ym.ActLim
import stmt.clay.SU2Grp
import ym.StrongSU2

namespace RpTwist

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing HaarGenP HaarGenI LinkSign
  TwistBox LinkGauge RpBox RpPair RpPlaq RpLim ThetaDep

/-! ## the half weights -/

def hf : Q := LibIVTRoot.hv ratR ratPos ratOF

theorem hf2 : ratR.add hf hf = ratR.one := LibIVTRoot.hv_hv ratR ratPos ratOF ExpRat.one_ne

theorem hf_nn : ratO.le ratR.zero hf := BoxConv.le0 (LibIVTRoot.hv_nn ratR ratPos ratOF ExpRat.one_ne)

/-- the mark of the left half; t: the plaquette contains the direction 0 -/
def hx (m : Nat) (t : Bool) (x : Nat) : Bool := cond t (Nat.blt x m) (Nat.blt x (m + 1))

def ax (m : Nat) (t : Bool) (x : Nat) : Q :=
  cond t (cond (Nat.blt x m) ratR.one ratR.zero) (cond (Nat.beq x 0 || Nat.beq x m) hf (cond (Nat.blt x m) ratR.one ratR.zero))

def rx (s : Nat) (t : Bool) (x : Nat) : Nat := cond t (re s x) (ne s x)

theorem re_high (m x : Nat) (h : m ≤ x) (hx : x < m + m) : re (m + m) x < m := by
  obtain ⟨y, e⟩ := ex_y (m + m) x hx
  rw [re_eq (m + m) x y e]
  cases Nat.lt_or_ge y m with
  | inl g => exact g
  | inr g =>
    have a := Nat.add_le_add h g
    have b : x + y < x + 1 + y := by
      rw [show x + 1 + y = x + y + 1 by lib_nat]
      exact Nat.lt_succ_self _
    rw [← e] at b
    exact absurd (Nat.lt_of_le_of_lt a b) (Nat.lt_irrefl _)

theorem ne_high (m x : Nat) (h : m < x) (hx : x < m + m) : ne (m + m) x ≠ 0 ∧ ne (m + m) x < m := by
  cases x with
  | zero => exact absurd h (Nat.not_lt_zero m)
  | succ a =>
    obtain ⟨b, e⟩ := ex_y (m + m) (a + 1) hx
    have e' : m + m = a + 1 + (b + 1) := by rw [e]; lib_nat
    rw [ne_eq (m + m) a b e']
    refine ⟨fun q => Nat.noConfusion q, ?_⟩
    cases Nat.lt_or_ge (b + 1) m with
    | inl g => exact g
    | inr g =>
      have t := Nat.add_lt_add_of_lt_of_le h g
      rw [← e'] at t
      exact absurd t (Nat.lt_irrefl _)

theorem ax_out (m : Nat) (t : Bool) (x : Nat) (h : hx m t x = false) : ax m t x = ratR.zero := by
  cases t with
  | true =>
    have h' : Nat.blt x m = false := h
    unfold ax
    rw [h']
    rfl
  | false =>
    have h' : Nat.blt x (m + 1) = false := h
    have g : m < x := by
      cases Nat.lt_or_ge m x with
      | inl g => exact g
      | inr g =>
        rw [HaarSwap.blt_t (Nat.lt_succ_of_le g)] at h'
        exact Bool.noConfusion h'
    unfold ax
    rw [SMatLook.beq_f (fun q => by rw [q] at g; exact Nat.not_lt_zero m g), SMatLook.beq_f (fun q => by rw [q] at g; exact Nat.lt_irrefl m g),
      HaarSwap.blt_f (Nat.le_of_lt g)]
    rfl

/-- **the two half weights add up** -/
theorem combx (m x : Nat) (hx0 : x < m + m) (t : Bool) (u w v : Q) (h1 : hx m t x = true → v = u) (h2 : hx m t (rx (m + m) t x) = true → v = w) :
    ratR.add (ratR.mul (ax m t x) u) (ratR.mul (ax m t (rx (m + m) t x)) w) = v := by
  have m0 : 0 < m := by
    cases m with
    | zero => exact absurd hx0 (Nat.not_lt_zero x)
    | succ a => exact Nat.succ_pos a
  have one0 : ∀ u w : Q, ratR.add (ratR.mul ratR.one u) (ratR.mul ratR.zero w) = u := fun u w => by lib_ring
  have zero1 : ∀ u w : Q, ratR.add (ratR.mul ratR.zero u) (ratR.mul ratR.one w) = w := fun u w => by lib_ring
  have hh : ∀ v : Q, ratR.add (ratR.mul hf v) (ratR.mul hf v) = v := fun v => by
    refine Eq.trans (b := ratR.mul (ratR.add hf hf) v) (by lib_ring) ?_
    rw [hf2]
    lib_ring
  cases t with
  | true =>
    have r : rx (m + m) true x = re (m + m) x := rfl
    rw [r] at h2 ⊢
    cases Nat.lt_or_ge x m with
    | inl g =>
      have a1 : ax m true x = ratR.one := by unfold ax; rw [HaarSwap.blt_t g]; rfl
      have a2 : ax m true (re (m + m) x) = ratR.zero := by unfold ax; rw [HaarSwap.blt_f (re_low m x g)]; rfl
      rw [a1, a2, one0]
      exact (h1 (HaarSwap.blt_t g)).symm
    | inr g =>
      have k := re_high m x g hx0
      have a1 : ax m true x = ratR.zero := by unfold ax; rw [HaarSwap.blt_f g]; rfl
      have a2 : ax m true (re (m + m) x) = ratR.one := by unfold ax; rw [HaarSwap.blt_t k]; rfl
      rw [a1, a2, zero1]
      exact (h2 (HaarSwap.blt_t k)).symm
  | false =>
    have r : rx (m + m) false x = ne (m + m) x := rfl
    rw [r] at h2 ⊢
    have fixd : ne (m + m) x = x → x ≤ m → ax m false x = hf → ratR.add (ratR.mul (ax m false x) u) (ratR.mul (ax m false (ne (m + m) x)) w) = v := fun e l a => by
      rw [e] at h2 ⊢
      rw [a, ← h1 (HaarSwap.blt_t (Nat.lt_succ_of_le l)), ← h2 (HaarSwap.blt_t (Nat.lt_succ_of_le l))]
      exact hh v
    cases Nat.decEq x 0 with
    | isTrue e =>
      refine fixd (by rw [e]; exact ne_zero _ (by rw [e] at hx0; exact hx0)) (by rw [e]; exact Nat.zero_le m) ?_
      unfold ax
      rw [e]
      rfl
    | isFalse n0 =>
      cases Nat.decEq x m with
      | isTrue e =>
        refine fixd (by rw [e]; exact ne_half m m0) (Nat.le_of_eq e) ?_
        unfold ax
        rw [e, RevBlock.beq_rfl]
        cases Nat.beq m 0 <;> rfl
      | isFalse nm =>
        cases Nat.lt_or_ge x m with
        | inl g =>
          have k := ne_low m x n0 g
          have a1 : ax m false x = ratR.one := by
            unfold ax
            rw [SMatLook.beq_f n0, SMatLook.beq_f nm, HaarSwap.blt_t g]
            rfl
          have a2 : ax m false (ne (m + m) x) = ratR.zero := ax_out m false _ (HaarSwap.blt_f k)
          rw [a1, a2, one0]
          exact (h1 (HaarSwap.blt_t (Nat.lt_succ_of_lt g))).symm
        | inr g =>
          have g' : m < x := Nat.lt_of_le_of_ne g (fun e => nm e.symm)
          obtain ⟨k0, k⟩ := ne_high m x g' hx0
          have a1 : ax m false x = ratR.zero := ax_out m false _ (HaarSwap.blt_f g')
          have a2 : ax m false (ne (m + m) x) = ratR.one := by
            unfold ax
            rw [SMatLook.beq_f k0, SMatLook.beq_f (fun q => Nat.lt_irrefl m (by rw [q] at k; exact k)), HaarSwap.blt_t k]
            rfl
          rw [a1, a2, zero1]
          exact (h2 (HaarSwap.blt_t (Nat.lt_succ_of_lt k))).symm

/-! ## the half plaquette sums -/

def hb (m : Nat) (z : St) (p : Nat × Nat) : Bool := hx m (Nat.beq p.1 0) z.1
def al (m : Nat) (z : St) (p : Nat × Nat) : Q := ax m (Nat.beq p.1 0) z.1

/-- the plaquettes with the mark g -/
def plqC (g : St → Nat × Nat → Bool) (c : St → Nat × Nat → Q) (k : Nat) : List (Q × Nat × Nat × Nat × Nat) :=
  fm (fun z => fm (fun p => cond (g z p) [(c z p, idx k z p.1, idx k (up k z p.1) p.2, idx k (up k z p.2) p.1, idx k z p.2)] []) pls) (sts k)

theorem ev_YC (N k : Nat) (β : Q) (ρ : Nat → Q) (g : St → Nat × Nat → Bool) (c : St → Nat × Nat → Q) (h : ∀ z p, g z p = false → c z p = ratR.zero) :
    evP ρ (YL N β (plqC g c k)) = evP ρ (YL N β (plqS c k)) := by
  rw [ev_YS, ev_YLs]
  unfold plqC SS
  rw [sl_fm]
  refine congrArg (ratR.mul β) (sl_ext _ _ _ (fun z _ => ?_))
  rw [sl_fm]
  refine sl_ext _ _ _ (fun p _ => ?_)
  cases e : g z p with
  | true => exact sl_one _ _
  | false =>
    show ratR.zero = ratR.mul (c z p) (Wv N k ρ z p)
    rw [h z p e]
    generalize Wv N k ρ z p = x
    lib_ring

theorem on_YL (N : Nat) (β : Q) (q : Nat → Bool) : ∀ L : List (Q × Nat × Nat × Nat × Nat),
    (∀ e, e ∈ L → q e.2.1 = true ∧ q e.2.2.1 = true ∧ q e.2.2.2.1 = true ∧ q e.2.2.2.2 = true) → On (2 * N * N) q (YL N β L)
  | [], _ => vars_C _ _
  | e :: r, h => by
    have a := h e (List.Mem.head _)
    exact vars_app _ _ _ (vars_mul _ _ _ (vars_C _ _) (vars_w _ N rfl q _ _ _ _ a.1 a.2.1 a.2.2.1 a.2.2.2))
      (on_YL N β q r (fun e' h' => h e' (List.Mem.tail _ h')))

/-- the plane and the left half -/
def qh (j d : Nat) : Bool := mk (j + 1) (SideRules.sP (2 ^ j)) d || mk (j + 1) (SideRules.sL (2 ^ j)) d

theorem q_t (j : Nat) (z : St) (hz : InB (j + 1) z) (h : z.1 < 2 ^ j) : qh j (idx (j + 1) z 0) = true := by
  unfold qh
  rw [mk_idx _ _ z 0 hz (by decide), mk_idx _ _ z 0 hz (by decide)]
  unfold SideRules.sL
  rw [HaarSwap.blt_t h]
  rfl

theorem q_s (j : Nat) (z : St) (ν : Nat) (hz : InB (j + 1) z) (hν : ν < 4) (b : Nat.beq ν 0 = false) (h : z.1 ≤ 2 ^ j) : qh j (idx (j + 1) z ν) = true := by
  unfold qh
  rw [mk_idx _ _ z ν hz hν, mk_idx _ _ z ν hz hν]
  unfold SideRules.sP SideRules.sL
  rw [b]
  cases e0 : Nat.beq z.1 0 with
  | true => rfl
  | false =>
    cases em : Nat.beq z.1 (2 ^ j) with
    | true => rfl
    | false =>
      rw [HaarSwap.blt_t (Nat.lt_of_le_of_ne h (fun q => by
        rw [q, RevBlock.beq_rfl] at em
        exact Bool.noConfusion em))]
      rfl

theorem hs (j : Nat) : 2 ^ (j + 1) = 2 ^ j + 2 ^ j := by
  show 2 ^ j * 2 = _
  lib_nat

theorem inc_le (j x : Nat) (h : x < 2 ^ j) : inc (2 ^ (j + 1)) x ≤ 2 ^ j := by
  have e : inc (2 ^ (j + 1)) x = x + 1 := ite_eq_right (fun q => by
    have t : x + 1 < 2 ^ j + 2 ^ j := Nat.lt_of_le_of_lt h (Nat.lt_add_of_pos_right (p2 j))
    rw [← hs, q] at t
    exact Nat.lt_irrefl _ t)
  rw [e]
  exact h

/-- **the links of a plaquette of the left half lie on the plane or in the left half** -/
theorem q_plq (j : Nat) (z : St) (hz : InB (j + 1) z) (p : Nat × Nat) (hp : p ∈ pls) (h : hb (2 ^ j) z p = true) :
    qh j (idx (j + 1) z p.1) = true ∧ qh j (idx (j + 1) (up (j + 1) z p.1) p.2) = true ∧ qh j (idx (j + 1) (up (j + 1) z p.2) p.1) = true ∧
      qh j (idx (j + 1) z p.2) = true := by
  have T : ∀ ν, ν < 4 → Nat.beq ν 0 = false → (up (j + 1) z ν).1 = z.1 → Nat.blt z.1 (2 ^ j) = true →
      qh j (idx (j + 1) z 0) = true ∧ qh j (idx (j + 1) (up (j + 1) z 0) ν) = true ∧ qh j (idx (j + 1) (up (j + 1) z ν) 0) = true ∧
      qh j (idx (j + 1) z ν) = true := fun ν hν b e h => by
    have l := WSplit.lt_of_blt h
    exact ⟨q_t j z hz l, q_s j _ ν (up_in _ z hz 0) hν b (inc_le j z.1 l), q_t j _ (up_in _ z hz ν) (by rw [e]; exact l), q_s j z ν hz hν b (Nat.le_of_lt l)⟩
  have S : ∀ μ ν, μ < 4 → ν < 4 → Nat.beq μ 0 = false → Nat.beq ν 0 = false → (up (j + 1) z μ).1 = z.1 → (up (j + 1) z ν).1 = z.1 →
      Nat.blt z.1 (2 ^ j + 1) = true → qh j (idx (j + 1) z μ) = true ∧ qh j (idx (j + 1) (up (j + 1) z μ) ν) = true ∧
      qh j (idx (j + 1) (up (j + 1) z ν) μ) = true ∧ qh j (idx (j + 1) z ν) = true := fun μ ν hμ hν bμ bν eμ eν h => by
    have l := Nat.le_of_lt_succ (WSplit.lt_of_blt h)
    exact ⟨q_s j z μ hz hμ bμ l, q_s j _ ν (up_in _ z hz μ) hν bν (by rw [eμ]; exact l), q_s j _ μ (up_in _ z hz ν) hμ bμ (by rw [eν]; exact l), q_s j z ν hz hν bν l⟩
  exact pls_all (fun p => hb (2 ^ j) z p = true → qh j (idx (j + 1) z p.1) = true ∧ qh j (idx (j + 1) (up (j + 1) z p.1) p.2) = true ∧
      qh j (idx (j + 1) (up (j + 1) z p.2) p.1) = true ∧ qh j (idx (j + 1) z p.2) = true)
    (T 1 (by decide) rfl rfl) (T 2 (by decide) rfl rfl) (T 3 (by decide) rfl rfl)
    (S 1 2 (by decide) (by decide) rfl rfl rfl rfl) (S 1 3 (by decide) (by decide) rfl rfl rfl rfl) (S 2 3 (by decide) (by decide) rfl rfl rfl rfl) p hp h

theorem on_half (N j : Nat) (β : Q) (c : St → Nat × Nat → Q) : On (2 * N * N) (qh j) (YL N β (plqC (hb (2 ^ j)) c (j + 1))) :=
  on_YL N β (qh j) _ (fun e he => by
    obtain ⟨z, hz, he⟩ := mem_fm _ _ _ he
    obtain ⟨p, hp, he⟩ := mem_fm _ _ _ he
    cases g : hb (2 ^ j) z p with
    | true =>
      rw [g] at he
      have q := q_plq j z (sts_in _ z hz) p hp g
      cases he with
      | head => exact q
      | tail _ h' => exact nomatch h'
    | false =>
      rw [g] at he
      exact nomatch he)

/-! ## bounds -/

section
variable (G : GG) (h : MP → Q) (hh : HaarOK G h)

/-- |c| ≤ 1 for a constant -/
def BC (n : Nat) (c : Q) : Prop := BoundE.Bd ratR ratO (HaarGenE.haarGen G h hh n) ratR.one (mpC c)

theorem bc_one (n : Nat) : BC G h hh n ratR.one :=
  ⟨PowCertE.cert_zero ratR ratO (HaarGenE.haarGen G h hh n), PowCertE.cert_one ratR ratO (HaarGenE.haarGen G h hh n) one_nn⟩

theorem bc_of (n : Nat) (c : Q) (h1 : ratO.le ratR.zero (ratR.add ratR.one (ratR.neg c))) (h2 : ratO.le ratR.zero (ratR.add ratR.one c)) : BC G h hh n c := by
  constructor
  · refine (HaarGenE.haarGen G h hh n).cert_ext _ _ (fun y => ?_) ((HaarGenE.haarGen G h hh n).cert_const _ h1)
    have a1 := (HaarGenE.haarGen G h hh n).ev_const (ratR.add ratR.one (ratR.neg c)) y
    have a2 := (HaarGenE.haarGen G h hh n).ev_add ((HaarGenE.haarGen G h hh n).const ratR.one) ((HaarGenE.haarGen G h hh n).neg ((HaarGenE.haarGen G h hh n).const c)) y
    have a3 := (HaarGenE.haarGen G h hh n).ev_neg ((HaarGenE.haarGen G h hh n).const c) y
    have a4 := (HaarGenE.haarGen G h hh n).ev_const ratR.one y
    have a5 := (HaarGenE.haarGen G h hh n).ev_const c y
    exact a1.trans ((a2.trans (by rw [a3, a4, a5])).symm)
  · refine (HaarGenE.haarGen G h hh n).cert_ext _ _ (fun y => ?_) ((HaarGenE.haarGen G h hh n).cert_const _ h2)
    have a1 := (HaarGenE.haarGen G h hh n).ev_const (ratR.add ratR.one c) y
    have a2 := (HaarGenE.haarGen G h hh n).ev_add ((HaarGenE.haarGen G h hh n).const ratR.one) ((HaarGenE.haarGen G h hh n).const c) y
    have a4 := (HaarGenE.haarGen G h hh n).ev_const ratR.one y
    have a5 := (HaarGenE.haarGen G h hh n).ev_const c y
    exact a1.trans ((a2.trans (by rw [a4, a5])).symm)

theorem ev_g (n : Nat) (F F' : MP) (e : PEq F F') (y : List (Nat → Q)) : (HaarGenE.haarGen G h hh n).ev F y = (HaarGenE.haarGen G h hh n).ev F' y :=
  e (valOf (2 * G.N * G.N) y)

theorem bc_mul (n : Nat) (a b : Q) (ha : BC G h hh n a) (hb : BC G h hh n b) : BC G h hh n (ratR.mul a b) := by
  have t : BoundE.Bd ratR ratO (HaarGenE.haarGen G h hh n) (ratR.mul ratR.one ratR.one) (mpMul (mpC a) (mpC b)) :=
    BoundE.bd_mul ratR ratO (HaarGenE.haarGen G h hh n) _ _ _ _ ha hb
  rw [show ratR.mul ratR.one ratR.one = ratR.one by lib_ring] at t
  exact BoundE.bd_ext ratR ratO (HaarGenE.haarGen G h hh n) _ _ _ (ev_g G h hh n _ _ (fun ρ => by rw [LinkW.eM, evP_C, evP_C, evP_C])) t

theorem bc_sg (n : Nat) : ∀ b, BC G h hh n (sgB b)
  | true => bc_of G h hh n _ (ratO.le_trans _ _ _ (nnadd _ _ one_nn one_nn) (R2aAbs.leq ratR ratO _ _ (by
      show ratR.add ratR.one ratR.one = ratR.add ratR.one (ratR.neg (ratR.neg ratR.one))
      lib_ring))) (R2aAbs.leq ratR ratO _ _ (by
      show ratR.zero = ratR.add ratR.one (ratR.neg ratR.one)
      lib_ring))
  | false => bc_one G h hh n

theorem bc_ax (n m : Nat) (t : Bool) (x : Nat) : BC G h hh n (ax m t x) := by
  have z : BC G h hh n ratR.zero := bc_of G h hh n _ (ratO.le_trans _ _ _ one_nn (R2aAbs.leq ratR ratO _ _ (by lib_ring)))
    (ratO.le_trans _ _ _ one_nn (R2aAbs.leq ratR ratO _ _ (by lib_ring)))
  have f : BC G h hh n hf := bc_of G h hh n _ (ratO.le_trans _ _ _ hf_nn (R2aAbs.leq ratR ratO _ _ (by
    rw [← hf2]
    generalize hf = x
    lib_ring))) (nnadd _ _ one_nn hf_nn)
  have g : ∀ b : Bool, BC G h hh n (cond b ratR.one ratR.zero) := fun b => by
    cases b
    · exact z
    · exact bc_one G h hh n
  unfold ax
  cases t with
  | true => exact g _
  | false =>
    cases (Nat.beq x 0 || Nat.beq x m) with
    | true => exact f
    | false => exact g _

theorem bd_YL (n : Nat) (hN : 0 < G.N) (β : Q) (hβ : ratO.le ratR.zero β) : ∀ L : List (Q × Nat × Nat × Nat × Nat),
    (∀ e, e ∈ L → BC G h hh n e.1 ∧ e.2.1 < n ∧ e.2.2.1 < n ∧ e.2.2.2.1 < n ∧ e.2.2.2.2 < n) →
    BoundE.Bd ratR ratO (HaarGenE.haarGen G h hh n) (sl (fun _ => β) L) (YL G.N β L)
  | [], _ => BoundE.bd_zero ratR ratO (HaarGenE.haarGen G h hh n) _ (ratO.le_refl _)
  | e :: r, k => by
    obtain ⟨a0, a1, a2, a3, a4⟩ := k e (List.Mem.head _)
    have w : BoundE.Bd ratR ratO (HaarGenE.haarGen G h hh n) ratR.one (PlaqW.wM G.N e.2.1 e.2.2.1 e.2.2.2.1 e.2.2.2.2) :=
      PlaqW.cert_w G h hh n _ _ _ _ hN a1 a2 a3 a4
    have t : BoundE.Bd ratR ratO (HaarGenE.haarGen G h hh n) (ratR.mul β (ratR.mul ratR.one ratR.one))
        (mpMul (mpC β) (mpMul (mpC e.1) (PlaqW.wM G.N e.2.1 e.2.2.1 e.2.2.2.1 e.2.2.2.2))) :=
      BoundE.bd_scale ratR ratO (HaarGenE.haarGen G h hh n) β _ _ hβ (BoundE.bd_mul ratR ratO (HaarGenE.haarGen G h hh n) _ _ _ _ a0 w)
    rw [show ratR.mul β (ratR.mul ratR.one ratR.one) = β by lib_ring] at t
    have t' := BoundE.bd_ext ratR ratO (HaarGenE.haarGen G h hh n) _ _ (mpMul (mpC (ratR.mul β e.1)) (PlaqW.wM G.N e.2.1 e.2.2.1 e.2.2.2.1 e.2.2.2.2))
      (ev_g G h hh n _ _ (fun ρ => by
        rw [LinkW.eM, LinkW.eM, LinkW.eM, evP_C, evP_C, evP_C]
        generalize evP ρ (PlaqW.wM G.N e.2.1 e.2.2.1 e.2.2.2.1 e.2.2.2.2) = x
        lib_ring)) t
    exact BoundE.bd_add ratR ratO (HaarGenE.haarGen G h hh n) _ _ _ _ t' (bd_YL n hN β hβ r (fun e' h' => k e' (List.Mem.tail _ h')))

/-- β times the number of plaquettes -/
def bB (k : Nat) (β : Q) : Q := sl (fun _ => β) (plqS (fun _ _ => ratR.one) k)

theorem bB_eq (k : Nat) (β : Q) (c : St → Nat × Nat → Q) : sl (fun _ => β) (plqS c k) = bB k β := by
  unfold bB plqS
  rw [sl_fm, sl_fm]
  refine sl_ext _ _ _ (fun z _ => ?_)
  rw [sl_fm, sl_fm]
  exact sl_ext _ _ _ (fun p _ => (sl_one _ _).trans
    (sl_one (fun _ => β) (ratR.one, idx k z p.1, idx k (up k z p.1) p.2, idx k (up k z p.2) p.1, idx k z p.2)).symm)

theorem bd_YS (hN : 0 < G.N) (k : Nat) (β : Q) (hβ : ratO.le ratR.zero β) (c : St → Nat × Nat → Q) (hc : ∀ z p, BC G h hh (nL k) (c z p)) :
    BoundE.Bd ratR ratO (HaarGenE.haarGen G h hh (nL k)) (bB k β) (YL G.N β (plqS c k)) := by
  rw [← bB_eq k β c]
  refine bd_YL G h hh (nL k) hN β hβ _ (fun e he => ⟨?_, plqS_lt c k e he⟩)
  obtain ⟨z, _, he⟩ := mem_fm _ _ _ he
  obtain ⟨p, _, he⟩ := mem_fm _ _ _ he
  cases he with
  | head => exact hc z p
  | tail _ h' => exact nomatch h'

/-! ## the inequality -/

/-- the truncated partition function Σ_{n ≤ N} ∫ Y^n / n! with the plaquette signs s -/
def zt (s : St → Nat × Nat → Q) (k : Nat) (β : Q) (N : Nat) : Q := integN G h (nL k) (Ep (YL G.N β (plqS s k)) N)

include hh in
theorem ep_congr (n : Nat) (X Y : MP) (e : PEq X Y) (N : Nat) : integN G h n (Ep X N) = integN G h n (Ep Y N) :=
  peqI G h hh n _ _ (fun ρ => by rw [ev_Ep, ev_Ep, e ρ])

theorem join (N j : Nat) (β : Q) (u w v : St → Nat × Nat → Q)
    (h1 : ∀ z p, InB (j + 1) z → p ∈ pls → hb (2 ^ j) z p = true → v z p = u z p)
    (h2 : ∀ z p, InB (j + 1) z → p ∈ pls → hb (2 ^ j) (rz (j + 1) p.1 z) p = true → v z p = w (rz (j + 1) p.1 z) p) :
    PEq (mpAdd (YL N β (plqC (hb (2 ^ j)) (fun z p => ratR.mul (al (2 ^ j) z p) (u z p)) (j + 1)))
        (YL N β (plqS (fun z p => ratR.mul (al (2 ^ j) (rz (j + 1) p.1 z) p) (w (rz (j + 1) p.1 z) p)) (j + 1)))) (YL N β (plqS v (j + 1))) := fun ρ => by
  rw [LinkW.eA, ev_YC N (j + 1) β ρ _ _ (fun z p e => by
    rw [show al (2 ^ j) z p = ratR.zero from ax_out _ _ _ e]
    generalize u z p = x
    lib_ring), ev_YS, ev_YS, ev_YS]
  refine Eq.trans (b := ratR.mul β (ratR.add (SS (j + 1) (fun z p => ratR.mul (ratR.mul (al (2 ^ j) z p) (u z p)) (Wv N (j + 1) ρ z p)))
    (SS (j + 1) (fun z p => ratR.mul (ratR.mul (al (2 ^ j) (rz (j + 1) p.1 z) p) (w (rz (j + 1) p.1 z) p)) (Wv N (j + 1) ρ z p))))) (by lib_ring) ?_
  rw [← SS_add]
  refine congrArg (ratR.mul β) (SS_ext _ _ _ (fun z p hz hp => ?_))
  have hz1 : z.1 < 2 ^ j + 2 ^ j := by rw [← hs]; exact hz.1
  have a1 := h1 z p hz hp
  have a2 := h2 z p hz hp
  have er : (rz (j + 1) p.1 z).1 = rx (2 ^ j + 2 ^ j) (Nat.beq p.1 0) z.1 := by rw [← hs]; rfl
  unfold hb at a2
  rw [er] at a2
  have c := combx (2 ^ j) z.1 hz1 (Nat.beq p.1 0) (u z p) (w (rz (j + 1) p.1 z) p) (v z p) a1 a2
  rw [← er] at c
  have c' : ratR.add (ratR.mul (al (2 ^ j) z p) (u z p)) (ratR.mul (al (2 ^ j) (rz (j + 1) p.1 z) p) (w (rz (j + 1) p.1 z) p)) = v z p := c
  rw [← c']
  lib_ring

/-- the coordinate −1 -/
def lst (j : Nat) : Nat := re (2 ^ (j + 1)) 0

theorem sh_low (j : Nat) (z : St) (p : Nat × Nat) (a : Nat) (ha : 2 ^ j ≤ a) (h : hb (2 ^ j) z p = true) : sh01 a 0 z p = false := by
  unfold sh01
  cases e : Nat.beq p.1 0 with
  | false => rfl
  | true =>
    unfold hb at h
    rw [e] at h
    have l : z.1 < 2 ^ j := WSplit.lt_of_blt h
    have b0 : Nat.beq z.1 a = false := SMatLook.beq_f (fun q => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le l (by rw [q]; exact ha)))
    rw [b0]
    cases Nat.beq p.2 1 <;> rfl

theorem sh_high (j : Nat) (z : St) (p : Nat × Nat) (hz : InB (j + 1) z) (h : hb (2 ^ j) (rz (j + 1) p.1 z) p = true) : sh01 0 0 z p = false := by
  unfold sh01
  cases e : Nat.beq p.1 0 with
  | false => rfl
  | true =>
    unfold hb rz rc at h
    rw [e] at h
    have l : re (2 ^ (j + 1)) z.1 < 2 ^ j := WSplit.lt_of_blt h
    have b0 : Nat.beq z.1 0 = false := SMatLook.beq_f (fun q => by
      rw [q, hs] at l
      exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le l (re_low _ 0 (p2 j))))
    rw [b0]
    cases Nat.beq p.2 1 <;> rfl

theorem sh_refl (j : Nat) (z : St) (p : Nat × Nat) (hz : InB (j + 1) z) : sh01 0 0 (rz (j + 1) p.1 z) p = sh01 (lst j) 0 z p := by
  unfold sh01
  cases e : Nat.beq p.1 0 with
  | false => rfl
  | true =>
    have r : (rz (j + 1) p.1 z).1 = re (2 ^ (j + 1)) z.1 := by
      unfold rz rc
      rw [e]
      rfl
    have b : Nat.beq (re (2 ^ (j + 1)) z.1) 0 = Nat.beq z.1 (lst j) := by
      cases Nat.decEq z.1 (lst j) with
      | isTrue q =>
        rw [q, RevBlock.beq_rfl]
        unfold lst
        rw [re_re _ 0 (p2 _)]
        rfl
      | isFalse q =>
        rw [SMatLook.beq_f q]
        exact SMatLook.beq_f (fun t => q (by
          have u := re_re (2 ^ (j + 1)) z.1 hz.1
          rw [t] at u
          exact u.symm))
    rw [r, b]
    rfl

include hh in
/-- **one sheet against no sheet and two sheets** -/
theorem tw_gen (hgrp : IsGroup G) (hOX : ∀ f, f ∈ G.all → OnlyX G.N f) (hN : 0 < G.N) (j : Nat) (β : Q) (hβ : ratO.le ratR.zero β)
    (b : St → Nat × Nat → Bool) (hb0 : ∀ z p, InB (j + 1) z → p ∈ pls → b (rz (j + 1) p.1 z) p = b z p) (N : Nat) :
    ratO.le (ratR.add (zt G h (fun z p => sgB (bx (sh01 0 0 z p) (b z p))) (j + 1) β N) (zt G h (fun z p => sgB (bx (sh01 0 0 z p) (b z p))) (j + 1) β N))
      (ratR.add (ratR.add (zt G h (fun z p => sgB (bx (sh01 0 0 z p) (bx (sh01 (lst j) 0 z p) (b z p)))) (j + 1) β N) (zt G h (fun z p => sgB (b z p)) (j + 1) β N))
        (ratR.add (ratR.add (TT (bB (j + 1) β) N) (TT (bB (j + 1) β) N)) (ratR.add (TT (bB (j + 1) β) N) (TT (bB (j + 1) β) N)))) := by
  have hB0 : 0 < 2 * G.N * G.N := Nat.mul_lt_mul_of_pos_right (Nat.lt_of_lt_of_le hN (by
    rw [show 2 * G.N = G.N + G.N by lib_nat]
    exact Nat.le_add_right _ _)) hN |> fun t => Nat.lt_of_le_of_lt (Nat.zero_le _) t
  let s1 : St → Nat × Nat → Q := fun z p => sgB (bx (sh01 0 0 z p) (b z p))
  let s0 : St → Nat × Nat → Q := fun z p => sgB (b z p)
  let cc : (St → Nat × Nat → Q) → St → Nat × Nat → Q := fun u z p => ratR.mul (al (2 ^ j) z p) (u z p)
  let cr : (St → Nat × Nat → Q) → St → Nat × Nat → Q := fun u z p => cc u (rz (j + 1) p.1 z) p
  let HA : (St → Nat × Nat → Q) → MP := fun u => YL G.N β (plqC (hb (2 ^ j)) (cc u) (j + 1))
  let HR : (St → Nat × Nat → Q) → MP := fun u => YL G.N β (plqS (cr u) (j + 1))
  have eS : ∀ u, PEq (HA u) (YL G.N β (plqS (cc u) (j + 1))) := fun u ρ => ev_YC G.N (j + 1) β ρ _ _ (fun z p e => by
    show ratR.mul (al (2 ^ j) z p) (u z p) = ratR.zero
    rw [show al (2 ^ j) z p = ratR.zero from ax_out _ _ _ e]
    generalize u z p = x
    lib_ring)
  have eR : ∀ u, PEq (HR u) (subst (sR G.N (nL (j + 1)) (σb (j + 1)) (stb (j + 1))) (HA u)) := fun u =>
    SwapVal.peq_trans (refl_Y G.N hN (j + 1) β (cc u) (cr u) (fun _ _ _ _ => rfl)) (fun ρ => (ThetaVal.subst_peq _ _ _ (eS u) ρ).symm)
  have eI : ∀ u, PEq (HA u) (subst (sR G.N (nL (j + 1)) (σb (j + 1)) (stb (j + 1))) (HR u)) := fun u =>
    SwapVal.peq_trans (eS u) (refl_Y G.N hN (j + 1) β (cr u) (cc u) (fun z p hz _ => by
      show cc u z p = cc u (rz (j + 1) p.1 (rz (j + 1) p.1 z)) p
      rw [rz_rz (j + 1) p.1 z hz]))
  have bS : ∀ u : St → Nat × Nat → Q, (∀ z p, BC G h hh (nL (j + 1)) (u z p)) → ∀ z p, BC G h hh (nL (j + 1)) (cc u z p) := fun u hu z p =>
    bc_mul G h hh _ _ _ (bc_ax G h hh _ _ _ _) (hu z p)
  have bA : ∀ u : St → Nat × Nat → Q, (∀ z p, BC G h hh (nL (j + 1)) (u z p)) → BoundE.Bd ratR ratO (HaarGenE.haarGen G h hh (nL (j + 1))) (bB (j + 1) β) (HA u) := fun u hu =>
    BoundE.bd_ext ratR ratO (HaarGenE.haarGen G h hh (nL (j + 1))) _ _ _ (ev_g G h hh _ _ _ (fun ρ => (eS u ρ).symm)) (bd_YS G h hh hN (j + 1) β hβ (cc u) (bS u hu))
  have bR : ∀ u : St → Nat × Nat → Q, (∀ z p, BC G h hh (nL (j + 1)) (u z p)) → BoundE.Bd ratR ratO (HaarGenE.haarGen G h hh (nL (j + 1))) (bB (j + 1) β) (HR u) := fun u hu =>
    bd_YS G h hh hN (j + 1) β hβ (cr u) (fun z p => bS u hu _ p)
  have u1 : ∀ z p, BC G h hh (nL (j + 1)) (s1 z p) := fun _ _ => bc_sg G h hh _ _
  have u0 : ∀ z p, BC G h hh (nL (j + 1)) (s0 z p) := fun _ _ => bc_sg G h hh _ _
  have m := exp_mean G h hh hgrp hOX hB0 (nL (j + 1)) (σb (j + 1)) (stb (j + 1)) _ _ _ (mir_box j) (HA s1) (HA s0) (HR s1) (HR s0)
    (on_half G.N j β _) (on_half G.N j β _) (eR s1) (eR s0) (eI s0) (bB (j + 1) β) (bA s1 u1) (bA s0 u0) (bR s1 u1) (bR s0 u0) N
  have el : 2 ^ j ≤ lst j := by
    unfold lst
    rw [hs]
    exact re_low _ 0 (p2 j)
  have e10 : PEq (mpAdd (HA s1) (HR s0)) (YL G.N β (plqS s1 (j + 1))) := join G.N j β s1 s0 s1 (fun _ _ _ _ _ => rfl) (fun z p hz hp k => by
    show sgB (bx (sh01 0 0 z p) (b z p)) = sgB (b (rz (j + 1) p.1 z) p)
    rw [sh_high j z p hz k, hb0 z p hz hp]
    rfl)
  have e11 : PEq (mpAdd (HA s1) (HR s1)) (YL G.N β (plqS (fun z p => sgB (bx (sh01 0 0 z p) (bx (sh01 (lst j) 0 z p) (b z p)))) (j + 1))) :=
    join G.N j β s1 s1 _ (fun z p _ _ k => by
      show sgB (bx (sh01 0 0 z p) (bx (sh01 (lst j) 0 z p) (b z p))) = sgB (bx (sh01 0 0 z p) (b z p))
      rw [sh_low j z p (lst j) el k]
      rfl) (fun z p hz hp k => by
      show sgB (bx (sh01 0 0 z p) (bx (sh01 (lst j) 0 z p) (b z p))) = sgB (bx (sh01 0 0 (rz (j + 1) p.1 z) p) (b (rz (j + 1) p.1 z) p))
      rw [sh_high j z p hz k, hb0 z p hz hp, sh_refl j z p hz]
      rfl)
  have e00 : PEq (mpAdd (HA s0) (HR s0)) (YL G.N β (plqS s0 (j + 1))) := join G.N j β s0 s0 s0 (fun _ _ _ _ _ => rfl) (fun z p hz hp _ => by
    show sgB (b z p) = sgB (b (rz (j + 1) p.1 z) p)
    rw [hb0 z p hz hp])
  rw [ep_congr G h hh _ _ _ e10 N, ep_congr G h hh _ _ _ e11 N, ep_congr G h hh _ _ _ e00 N] at m
  exact m

end

/-! ## SU(2) -/

/-- N! times zt is the partition function of ym/LinkSign -/
theorem tl_zt (s : St → Nat × Nat → Q) (k : Nat) (β : Q) (N : Nat) :
    TL (plqS s k) k β N = ratR.mul (qN (factN N)) (zt SU2 haarSU2 s k β N) := by
  have e : integN SU2 haarSU2 (nL k) (mpMul (mpC (qN (factN N))) (Ep (YL SU2.N β (plqS s k)) N)) = ratR.mul (qN (factN N)) (zt SU2 haarSU2 s k β N) :=
    HaarGenE.integN_smul SU2 haarSU2 (nL k) _ _
  rw [← e]
  exact integN_peq SU2 haarSU2 HaarOKSU2.haar_ok (nL k) _ _ (fun ρ => by
    refine (ev_EHg SU2 haarSU2 HaarOKSU2.haar_ok (nL k) ρ (YL SU2.N β (plqS s k)) N).trans ?_
    rw [ExpGain.E_ex, LinkW.eM, evP_C, ev_Ep]
    rfl)

theorem cancel (a x y : Q) (ha : a ≠ ratR.zero) (e : ratR.mul a x = ratR.mul a y) : x = y := by
  have i : ratR.mul a (invQ a) = ratR.one := mul_invQ a ha
  have q : ∀ x, x = ratR.mul (invQ a) (ratR.mul a x) := fun x => by
    refine Eq.trans (b := ratR.mul (ratR.mul a (invQ a)) x) ?_ (by lib_ring)
    rw [i]
    lib_ring
  rw [q x, q y, e]

/-- **the two sheets at x_0 = 0 and x_0 = −1 cancel** -/
theorem two_sheets (j : Nat) (β : Q) (b : St → Nat × Nat → Bool) (N : Nat) :
    zt SU2 haarSU2 (fun z p => sgB (bx (sh01 0 0 z p) (bx (sh01 (lst j) 0 z p) (b z p)))) (j + 1) β N = zt SU2 haarSU2 (fun z p => sgB (b z p)) (j + 1) β N := by
  apply cancel (qN (factN N)) _ _ (ActLim.fact_cN_pos N).2
  rw [← tl_zt, ← tl_zt]
  have m := move01 (j + 1) (lst j) 0 (fun z p => sgB (bx (sh01 (lst j) 0 z p) (b z p))) β N
  have i : inc (2 ^ (j + 1)) (lst j) = 0 := ne_zero _ (p2 _)
  rw [i] at m
  rw [plqS_ext (fun z p => sgB (bx (sh01 0 0 z p) (bx (sh01 (lst j) 0 z p) (b z p)))) (fun z p => ratR.mul (sgB (sh01 0 0 z p)) (sgB (bx (sh01 (lst j) 0 z p) (b z p))))
    (j + 1) (fun z p _ _ => sg_bx _ _), m]
  refine congrArg (fun l => TL l (j + 1) β N) (plqS_ext _ _ _ (fun z p _ _ => ?_))
  rw [← sg_bx]
  cases sh01 (lst j) 0 z p <;> cases b z p <;> rfl

theorem halve (x y t : Q) (h : ratO.le (ratR.add x x) (ratR.add (ratR.add y y) (ratR.add (ratR.add t t) (ratR.add t t)))) : ratO.le x (ratR.add y (ratR.add t t)) := by
  apply VThetaLo.le_of_sub_nn ratR ratO
  have p : YMChain.Pos ratR ratO (ratR.add ratR.one ratR.one) := ⟨nnadd _ _ one_nn one_nn, LibIVTRoot.two_ne0 ratR ratPos ratOF ExpRat.one_ne⟩
  apply B2Box.nn_cancel ratR ratO _ _ p
  exact ratO.le_trans _ _ _ (UVRec.to_sub ratR ratO _ _ h) (R2aAbs.leq ratR ratO _ _ (by lib_ring))

/-- **SU(2): a sheet of the plane (0,1) does not increase the partition function**, up to 2 T_N -/
theorem tw_su2 (j : Nat) (β : Q) (hβ : ratO.le ratR.zero β) (b : St → Nat × Nat → Bool)
    (hb0 : ∀ z p, InB (j + 1) z → p ∈ pls → b (rz (j + 1) p.1 z) p = b z p) (N : Nat) :
    ratO.le (zt SU2 haarSU2 (fun z p => sgB (bx (sh01 0 0 z p) (b z p))) (j + 1) β N)
      (ratR.add (zt SU2 haarSU2 (fun z p => sgB (b z p)) (j + 1) β N) (ratR.add (TT (bB (j + 1) β) N) (TT (bB (j + 1) β) N))) := by
  have t := tw_gen SU2 haarSU2 HaarOKSU2.haar_ok SU2Grp.su2_isGroup StrongSU2.su2_only (Nat.succ_pos 1) j β hβ b hb0 N
  rw [two_sheets] at t
  exact halve _ _ _ t

/-- the marks of the twists F -/
def bF (F : List (Nat × Nat)) (z : St) (p : Nat × Nat) : Bool := inF p F && (Nat.beq (co z p.1) 0 && Nat.beq (co z p.2) 0)

theorem sg_bF (F : List (Nat × Nat)) (z : St) (p : Nat × Nat) : sg F z p = sgB (bF F z p) := rfl

/-- N! zt is TZ of ym/TwistBox -/
theorem tz_zt (F : List (Nat × Nat)) (k : Nat) (β : Q) (N : Nat) :
    TZ SU2 haarSU2 HaarOKSU2.haar_ok F k β N = ratR.mul (qN (factN N)) (zt SU2 haarSU2 (sg F) k β N) := tl_zt (sg F) k β N

theorem zt_ext (s s' : St → Nat × Nat → Q) (k : Nat) (β : Q) (N : Nat) (e : ∀ z p, InB k z → p ∈ pls → s z p = s' z p) :
    zt SU2 haarSU2 s k β N = zt SU2 haarSU2 s' k β N := by
  unfold zt
  rw [plqS_ext s s' k e]

theorem lim (j : Nat) (β : Q) (hβ : ratO.le ratR.zero β) (b : St → Nat × Nat → Bool)
    (hb0 : ∀ z p, InB (j + 1) z → p ∈ pls → b (rz (j + 1) p.1 z) p = b z p) (δ : Q) (hδ : ratPos.nn δ) (hδ0 : δ ≠ ratR.zero) :
    ∃ N0, ∀ i, ratO.le (zt SU2 haarSU2 (fun z p => sgB (bx (sh01 0 0 z p) (b z p))) (j + 1) β (N0 + i))
      (ratR.add (zt SU2 haarSU2 (fun z p => sgB (b z p)) (j + 1) β (N0 + i)) δ) := by
  have bn : ratO.le ratR.zero (bB (j + 1) β) := by
    unfold bB
    induction plqS (fun _ _ => ratR.one) (j + 1) with
    | nil => exact ratO.le_refl _
    | cons a l ih => exact nnadd _ _ hβ ih
  have d2 : ratR.add (ratR.mul δ hf) (ratR.mul δ hf) = δ := by
    refine Eq.trans (b := ratR.mul δ (ratR.add hf hf)) (by lib_ring) ?_
    rw [hf2]
    lib_ring
  obtain ⟨N0, h⟩ := err_small (bB (j + 1) β) (ratR.mul δ hf) (BoxConv.nn0 bn) (ratPos.nn_mul _ _ hδ (BoxConv.nn0 hf_nn)) (fun e => hδ0 (by
    rw [← d2, e]
    lib_ring))
  refine ⟨N0, fun i => ratO.le_trans _ _ _ (tw_su2 j β hβ b hb0 (N0 + i)) (ratO.add_le_add _ _ _ _ (ratO.le_refl _) ?_)⟩
  have t : ratO.le (TT (bB (j + 1) β) (N0 + i)) (ratR.mul δ hf) := by
    apply VThetaLo.le_of_sub_nn ratR ratO
    exact BoxConv.le0 (h i)
  have t2 := ratO.add_le_add _ _ _ _ t t
  rw [d2] at t2
  exact t2

/-- **SU(2): Z with the twist of the plane (0,1) is at most Z without twist** -/
theorem zt_one (j : Nat) (β : Q) (hβ : ratO.le ratR.zero β) (δ : Q) (hδ : ratPos.nn δ) (hδ0 : δ ≠ ratR.zero) :
    ∃ N0, ∀ i, ratO.le (zt SU2 haarSU2 (sg [(0, 1)]) (j + 1) β (N0 + i)) (ratR.add (zt SU2 haarSU2 (sg []) (j + 1) β (N0 + i)) δ) := by
  obtain ⟨N0, h⟩ := lim j β hβ (bF []) (fun _ _ _ _ => rfl) δ hδ hδ0
  refine ⟨N0, fun i => ?_⟩
  rw [zt_ext (sg [(0, 1)]) (fun z p => sgB (bx (sh01 0 0 z p) (bF [] z p))) (j + 1) β (N0 + i) (fun z p _ hp =>
    pls_all (fun p => sg [(0, 1)] z p = sgB (bx (sh01 0 0 z p) (bF [] z p))) (by
      show sgB (Nat.beq z.1 0 && Nat.beq z.2.1 0) = sgB (bx (Nat.beq z.1 0 && Nat.beq z.2.1 0) false)
      cases (Nat.beq z.1 0 && Nat.beq z.2.1 0) <;> rfl) rfl rfl rfl rfl rfl p hp)]
  exact h i

/-- **SU(2): the twist of the plane (0,1) does not increase Z in the presence of the twist of the plane (2,3)** -/
theorem zt_two (j : Nat) (β : Q) (hβ : ratO.le ratR.zero β) (δ : Q) (hδ : ratPos.nn δ) (hδ0 : δ ≠ ratR.zero) :
    ∃ N0, ∀ i, ratO.le (zt SU2 haarSU2 (sg [(0, 1), (2, 3)]) (j + 1) β (N0 + i)) (ratR.add (zt SU2 haarSU2 (sg [(2, 3)]) (j + 1) β (N0 + i)) δ) := by
  obtain ⟨N0, h⟩ := lim j β hβ (bF [(2, 3)]) (fun z p _ hp =>
    pls_all (fun p => bF [(2, 3)] (rz (j + 1) p.1 z) p = bF [(2, 3)] z p) rfl rfl rfl rfl rfl rfl p hp) δ hδ hδ0
  refine ⟨N0, fun i => ?_⟩
  rw [zt_ext (sg [(0, 1), (2, 3)]) (fun z p => sgB (bx (sh01 0 0 z p) (bF [(2, 3)] z p))) (j + 1) β (N0 + i) (fun z p _ hp =>
    pls_all (fun p => sg [(0, 1), (2, 3)] z p = sgB (bx (sh01 0 0 z p) (bF [(2, 3)] z p))) (by
      show sgB (Nat.beq z.1 0 && Nat.beq z.2.1 0) = sgB (bx (Nat.beq z.1 0 && Nat.beq z.2.1 0) false)
      cases (Nat.beq z.1 0 && Nat.beq z.2.1 0) <;> rfl) rfl rfl rfl rfl rfl p hp)]
  exact h i

end RpTwist

#print axioms RpTwist.combx
#print axioms RpTwist.q_plq
#print axioms RpTwist.tw_gen
#print axioms RpTwist.tl_zt
#print axioms RpTwist.two_sheets
#print axioms RpTwist.tw_su2
#print axioms RpTwist.tz_zt
#print axioms RpTwist.zt_one
#print axioms RpTwist.zt_two
