/-
  ym/ChiExp — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 34c): the average of a polynomial on the unit
  quaternions over the conjugations is a combination of characters, with the integrals against the characters as coefficients.
    Ch, X      the character of the representation of dimension n + 1, as a function of the trace and on the group
    Sp d       the combinations of the characters Ch 0, ..., Ch (d - 1)
    P_sp       the average of a polynomial of degree at most E over the conjugations is in Sp (E + 1)
    oneX       a finite sum which is exact for the moments of degree at most D and invariant
    exp        **Σ_h f(h̄ g h) = Σ_{n ≤ E} (∫ f X_n) X_n(g) for f of degree at most E**
  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.HaarChi
import ym.PosCube

namespace ChiExp

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing SphPos LeftInv
open HomPos (pt4)
open GaussSum CellLoss GroupMv PairCube CubeMono PolyInv SliceGp LinkInv PolyMap PolyLoss PosCube
open TwistGap (H4 V3 qm qc)
open CubLink (DegLe Ex sm_cm)
open ConjAvg (tv tv0 tv1 tv2 tv3 T M eo n4k)
open HaarChi (two)

/-- the character -/
def Ch (n : Nat) (y : Q) : Q := SU2Char.ev ratR (SU2Char.chiC ratR n) y

theorem ch0 (y : Q) : Ch 0 y = ratR.one := by
  show ratR.add ratR.one (ratR.mul y ratR.zero) = ratR.one
  lib_ring
theorem ch1 (y : Q) : Ch 1 y = y := by
  show ratR.add ratR.zero (ratR.mul y (ratR.add ratR.one (ratR.mul y ratR.zero))) = y
  lib_ring
theorem ch2 (y : Q) (n : Nat) : ratR.add (Ch (n + 2) y) (Ch n y) = ratR.mul y (Ch (n + 1) y) := SU2Char.chi_rec ratR y n

theorem hfm (u : Q) : ratR.mul RpTwist.hf (ratR.mul two u) = u := by
  have e : ratR.mul RpTwist.hf (ratR.mul two u) = ratR.mul (ratR.add RpTwist.hf RpTwist.hf) u := by
    unfold two
    lib_ring
  rw [e, RpTwist.hf2, ratR.one_mul]

/-! ## combinations of characters -/

def cv (L : List (Q × Nat)) (v : Nat → Q) : Q := sm ratR (fun z => ratR.mul z.1 (v z.2)) L
def Lt (d : Nat) (L : List (Q × Nat)) : Prop := ∀ z, z ∈ L → z.2 < d
def Sp (d : Nat) (f : Q → Q) : Prop := ∃ L, Lt d L ∧ ∀ t, f t = cv L (fun n => Ch n (ratR.mul two t))

theorem lt_c (d : Nat) (c : Q) (n : Nat) (L : List (Q × Nat)) (h : n < d) (hL : Lt d L) : Lt d ((c, n) :: L) := fun z hz => by
  cases hz with
  | head => exact h
  | tail _ k => exact hL z k
theorem lt_n (d : Nat) : Lt d [] := fun _ k => nomatch k

theorem sp_cg (d : Nat) (f g : Q → Q) (h : ∀ t, g t = f t) : Sp d f → Sp d g := fun ⟨L, a, e⟩ => ⟨L, a, fun t => (h t).trans (e t)⟩
theorem sp_le (d e : Nat) (h : d ≤ e) (f : Q → Q) : Sp d f → Sp e f := fun ⟨L, a, k⟩ => ⟨L, fun z hz => Nat.lt_of_lt_of_le (a z hz) h, k⟩
theorem sp_z (d : Nat) : Sp d (fun _ => ratR.zero) := ⟨[], lt_n d, fun _ => rfl⟩
theorem sp_1 : Sp 1 (fun _ => ratR.one) := ⟨[(ratR.one, 0)], lt_c _ _ _ _ (Nat.lt_succ_self 0) (lt_n _), fun t => by
  show ratR.one = ratR.add (ratR.mul ratR.one (Ch 0 (ratR.mul two t))) ratR.zero
  rw [ch0]
  lib_ring⟩
theorem sp_ad (d : Nat) (f g : Q → Q) : Sp d f → Sp d g → Sp d (fun t => ratR.add (f t) (g t)) := fun ⟨L, a, e⟩ ⟨S, b, k⟩ =>
  ⟨L ++ S, fun z hz => by
    cases CubLink.app_mem z S L hz with
    | inl q => exact a z q
    | inr q => exact b z q, fun t => by
    show ratR.add (f t) (g t) = sm ratR _ (L ++ S)
    rw [sm_app, e t, k t]
    rfl⟩

theorem sc_L (d : Nat) (c : Q) : ∀ L, Lt d L → ∃ S, Lt d S ∧ ∀ v, cv S v = ratR.mul c (cv L v)
  | [], _ => ⟨[], lt_n d, fun v => by
    show ratR.zero = ratR.mul c ratR.zero
    lib_ring⟩
  | (b, n) :: L, h => by
    obtain ⟨S, a, e⟩ := sc_L d c L (fun z hz => h z (List.Mem.tail _ hz))
    refine ⟨(ratR.mul c b, n) :: S, lt_c _ _ _ _ (h (b, n) (List.Mem.head _)) a, fun v => ?_⟩
    show ratR.add (ratR.mul (ratR.mul c b) (v n)) (cv S v) = ratR.mul c (ratR.add (ratR.mul b (v n)) (cv L v))
    rw [e]
    generalize cv L v = x
    lib_ring
theorem sp_sc (d : Nat) (c : Q) (f : Q → Q) : Sp d f → Sp d (fun t => ratR.mul c (f t)) := fun ⟨L, a, e⟩ => by
  obtain ⟨S, b, k⟩ := sc_L d c L a
  exact ⟨S, b, fun t => (congrArg (ratR.mul c) (e t)).trans (k _).symm⟩

theorem mu_L (d : Nat) : ∀ L, Lt d L → ∃ S, Lt (d + 1) S ∧ ∀ t, cv S (fun n => Ch n (ratR.mul two t)) = ratR.mul t (cv L (fun n => Ch n (ratR.mul two t)))
  | [], _ => ⟨[], lt_n _, fun t => by
    show ratR.zero = ratR.mul t ratR.zero
    lib_ring⟩
  | (b, 0) :: L, h => by
    obtain ⟨S, a, e⟩ := mu_L d L (fun z hz => h z (List.Mem.tail _ hz))
    have h0 : 0 < d := h (b, 0) (List.Mem.head _)
    refine ⟨(ratR.mul RpTwist.hf b, 1) :: S, lt_c _ _ _ _ (Nat.succ_lt_succ h0) a, fun t => ?_⟩
    show ratR.add (ratR.mul (ratR.mul RpTwist.hf b) (Ch 1 (ratR.mul two t))) (cv S (fun n => Ch n (ratR.mul two t))) = ratR.mul t (ratR.add (ratR.mul b (Ch 0 (ratR.mul two t))) (cv L (fun n => Ch n (ratR.mul two t))))
    rw [e, ch0, ch1]
    generalize cv L (fun n => Ch n (ratR.mul two t)) = x
    have q : ratR.mul (ratR.mul RpTwist.hf b) (ratR.mul two t) = ratR.mul RpTwist.hf (ratR.mul two (ratR.mul b t)) := by
      generalize RpTwist.hf = p
      generalize two = r
      lib_ring
    rw [q, hfm]
    lib_ring
  | (b, k + 1) :: L, h => by
    obtain ⟨S, a, e⟩ := mu_L d L (fun z hz => h z (List.Mem.tail _ hz))
    have h0 : k + 1 < d := h (b, k + 1) (List.Mem.head _)
    refine ⟨(ratR.mul RpTwist.hf b, k + 2) :: (ratR.mul RpTwist.hf b, k) :: S, lt_c _ _ _ _ (Nat.succ_lt_succ h0) (lt_c _ _ _ _ (Nat.lt_succ_of_lt (Nat.lt_of_succ_lt h0)) a), fun t => ?_⟩
    show ratR.add (ratR.mul (ratR.mul RpTwist.hf b) (Ch (k + 2) (ratR.mul two t))) (ratR.add (ratR.mul (ratR.mul RpTwist.hf b) (Ch k (ratR.mul two t))) (cv S (fun n => Ch n (ratR.mul two t)))) =
      ratR.mul t (ratR.add (ratR.mul b (Ch (k + 1) (ratR.mul two t))) (cv L (fun n => Ch n (ratR.mul two t))))
    rw [e]
    have r := ch2 (ratR.mul two t) k
    generalize cv L (fun n => Ch n (ratR.mul two t)) = x
    generalize Ch (k + 2) (ratR.mul two t) = p at *
    generalize Ch k (ratR.mul two t) = q at *
    generalize Ch (k + 1) (ratR.mul two t) = s at *
    have e1 : ratR.add (ratR.mul (ratR.mul RpTwist.hf b) p) (ratR.add (ratR.mul (ratR.mul RpTwist.hf b) q) (ratR.mul t x)) = ratR.add (ratR.mul (ratR.mul RpTwist.hf b) (ratR.add p q)) (ratR.mul t x) := by
      generalize RpTwist.hf = o
      lib_ring
    have e2 : ratR.mul (ratR.mul RpTwist.hf b) (ratR.mul (ratR.mul two t) s) = ratR.mul RpTwist.hf (ratR.mul two (ratR.mul b (ratR.mul t s))) := by
      generalize RpTwist.hf = o
      generalize two = r
      lib_ring
    rw [e1, r, e2, hfm]
    lib_ring
theorem sp_mu (d : Nat) (f : Q → Q) : Sp d f → Sp (d + 1) (fun t => ratR.mul t (f t)) := fun ⟨L, a, e⟩ => by
  obtain ⟨S, b, k⟩ := mu_L d L a
  exact ⟨S, b, fun t => (congrArg (ratR.mul t) (e t)).trans (k t).symm⟩
theorem sp_sm {A : Type} (d : Nat) (c : A → Q) (F : A → Q → Q) (h : ∀ a, Sp d (F a)) : ∀ l : List A, Sp d (fun t => sm ratR (fun a => ratR.mul (c a) (F a t)) l)
  | [] => sp_z d
  | a :: l => sp_ad d _ _ (sp_sc d (c a) _ (h a)) (sp_sm d c F h l)

/-! ## the average of a polynomial -/

/-- 1 - t² -/
def yy (t : Q) : Q := ratR.add ratR.one (ratR.neg (ratR.mul t t))

theorem sp_eo (h : Nat → Q) : ∀ m : List Nat, Sp (m.length + 1) (fun t => (eo h t (yy t) m).1) ∧ Sp m.length (fun t => (eo h t (yy t) m).2)
  | [] => ⟨sp_1, sp_z 0⟩
  | 0 :: m => by
    obtain ⟨a, b⟩ := sp_eo h m
    constructor
    · refine sp_cg _ _ _ (fun t => ?_) (sp_sc _ (n4 h) _ (sp_mu _ _ a))
      show ratR.mul (ratR.mul (n4 h) t) (eo h t (yy t) m).1 = ratR.mul (n4 h) (ratR.mul t (eo h t (yy t) m).1)
      exact ratR.mul_assoc _ _ _
    · refine sp_cg _ _ _ (fun t => ?_) (sp_sc _ (n4 h) _ (sp_mu _ _ b))
      show ratR.mul (ratR.mul (n4 h) t) (eo h t (yy t) m).2 = ratR.mul (n4 h) (ratR.mul t (eo h t (yy t) m).2)
      exact ratR.mul_assoc _ _ _
  | (k + 1) :: m => by
    obtain ⟨a, b⟩ := sp_eo h m
    constructor
    · refine sp_cg _ _ _ (fun t => ?_) (sp_sc _ (ConjAvg.ax1 h (k + 1)) _ (sp_ad (m.length + 2) _ _ (sp_le m.length (m.length + 2) (Nat.le_add_right _ 2) _ b) (sp_sc _ (ratR.neg ratR.one) _ (sp_mu _ _ (sp_mu _ _ b)))))
      show ratR.mul (yy t) (ratR.mul (ConjAvg.ax1 h (k + 1)) (eo h t (yy t) m).2) = ratR.mul (ConjAvg.ax1 h (k + 1)) (ratR.add (eo h t (yy t) m).2 (ratR.mul (ratR.neg ratR.one) (ratR.mul t (ratR.mul t (eo h t (yy t) m).2))))
      generalize (eo h t (yy t) m).2 = o
      generalize ConjAvg.ax1 h (k + 1) = u
      unfold yy
      lib_ring
    · exact sp_sc _ (ConjAvg.ax1 h (k + 1)) _ a

/-- the average of a monomial -/
theorem M_sp (m : List Nat) : ∃ f, Sp (m.length + 1) f ∧ ∀ x : Nat → Q, n4 x = ratR.one → M x m = f (x 0) := by
  obtain ⟨w, l, hu, h0, hx⟩ := CubSph.cub (m.length * 2)
  refine ⟨fun t => ConjAvg.Gm w l t (yy t) m, sp_sm _ w (fun h t => (eo h t (yy t) m).1) (fun h => (sp_eo h m).1) l, fun x hx1 => ?_⟩
  rw [ConjAvg.M_ext x (pt4 (x 0) (x 1) (x 2) (x 3)) rfl rfl rfl rfl m, ← ConjAvg.av_M w l _ hx _ m (Nat.le_refl _), ConjAvg.avg w l _ hx m (Nat.le_refl _)]
  refine congrArg (fun y => ConjAvg.Gm w l (x 0) y m) ?_
  unfold yy
  rw [← hx1]
  unfold n4
  lib_ring

/-- **the average of a polynomial** -/
theorem P_sp (E : Nat) : ∀ P : MP, DegLe E P → ∃ f, Sp (E + 1) f ∧ ∀ x : Nat → Q, n4 x = ratR.one → momP (subst (T x) P) = f (x 0)
  | [], _ => ⟨_, sp_z _, fun _ _ => rfl⟩
  | (c, m) :: r, h => by
    obtain ⟨f, a, e⟩ := M_sp m
    obtain ⟨g, b, k⟩ := P_sp E r (fun t ht => h t (List.Mem.tail _ ht))
    refine ⟨_, sp_ad _ _ _ (sp_sc _ c _ (sp_le _ (E + 1) (Nat.succ_le_succ (h (c, m) (List.Mem.head _))) _ a)) b, fun x hx => ?_⟩
    show momP (mpScale c [] (substMono (T x) m) ++ subst (T x) r) = ratR.add (ratR.mul c (f (x 0))) (g (x 0))
    rw [HaarLin.momP_app, HaarLin.momP_scale, k x hx, ← e x hx]
    rfl

/-! ## on the group -/

/-- the conjugation g ↦ h̄ g h -/
def cj (h g : Un ratR) : Un ratR := (unG ratR).mu ((unG ratR).iv h) ((unG ratR).mu g h)

theorem cj_co : ∀ (a b : H4 Q) (k : Nat), k < 4 → co (qm ratR (qc ratR a) (qm ratR b a)) k = tv (co a) (co b) k
  | ⟨a0, ⟨a1, a2, a3⟩⟩, ⟨b0, ⟨b1, b2, b3⟩⟩, 0, _ => by
    show (qm ratR (qc ratR ⟨a0, ⟨a1, a2, a3⟩⟩) (qm ratR ⟨b0, ⟨b1, b2, b3⟩⟩ ⟨a0, ⟨a1, a2, a3⟩⟩)).w = tv0 (pt4 a0 a1 a2 a3) (pt4 b0 b1 b2 b3)
    unfold tv0
    simp only [ConjAvg.P0, ConjAvg.P1, ConjAvg.P2, ConjAvg.P3, qm, qc, TwistGap.dot, TwistGap.ad, TwistGap.sc, TwistGap.cr, TwistGap.ng]
    lib_ring
  | ⟨a0, ⟨a1, a2, a3⟩⟩, ⟨b0, ⟨b1, b2, b3⟩⟩, 1, _ => by
    show (qm ratR (qc ratR ⟨a0, ⟨a1, a2, a3⟩⟩) (qm ratR ⟨b0, ⟨b1, b2, b3⟩⟩ ⟨a0, ⟨a1, a2, a3⟩⟩)).v.x = tv1 (pt4 a0 a1 a2 a3) (pt4 b0 b1 b2 b3)
    unfold tv1 ConjAvg.dbl
    simp only [ConjAvg.P0, ConjAvg.P1, ConjAvg.P2, ConjAvg.P3, qm, qc, TwistGap.dot, TwistGap.ad, TwistGap.sc, TwistGap.cr, TwistGap.ng]
    lib_ring
  | ⟨a0, ⟨a1, a2, a3⟩⟩, ⟨b0, ⟨b1, b2, b3⟩⟩, 2, _ => by
    show (qm ratR (qc ratR ⟨a0, ⟨a1, a2, a3⟩⟩) (qm ratR ⟨b0, ⟨b1, b2, b3⟩⟩ ⟨a0, ⟨a1, a2, a3⟩⟩)).v.y = tv2 (pt4 a0 a1 a2 a3) (pt4 b0 b1 b2 b3)
    unfold tv2 ConjAvg.dbl
    simp only [ConjAvg.P0, ConjAvg.P1, ConjAvg.P2, ConjAvg.P3, qm, qc, TwistGap.dot, TwistGap.ad, TwistGap.sc, TwistGap.cr, TwistGap.ng]
    lib_ring
  | ⟨a0, ⟨a1, a2, a3⟩⟩, ⟨b0, ⟨b1, b2, b3⟩⟩, 3, _ => by
    show (qm ratR (qc ratR ⟨a0, ⟨a1, a2, a3⟩⟩) (qm ratR ⟨b0, ⟨b1, b2, b3⟩⟩ ⟨a0, ⟨a1, a2, a3⟩⟩)).v.z = tv3 (pt4 a0 a1 a2 a3) (pt4 b0 b1 b2 b3)
    unfold tv3 ConjAvg.dbl
    simp only [ConjAvg.P0, ConjAvg.P1, ConjAvg.P2, ConjAvg.P3, qm, qc, TwistGap.dot, TwistGap.ad, TwistGap.sc, TwistGap.cr, TwistGap.ng]
    lib_ring
  | _, _, n + 4, h => absurd (Nat.lt_of_le_of_lt (Nat.le_add_left 4 n) h) (Nat.lt_irrefl 4)

/-- the character on the group -/
def X (n : Nat) (u : Un ratR) : Q := Ch n (ratR.mul two u.1.w)

theorem re_cj (h g : Un ratR) : (cj h g).1.w = g.1.w := by
  refine (cj_co h.1 g.1 0 (by decide)).trans ?_
  have e := co_un h
  have q : tv (co h.1) (co g.1) 0 = ratR.mul (g.1.w) (n4 (co h.1)) := by
    show tv0 (co h.1) (co g.1) = _
    show ratR.add (ratR.mul g.1.w (ratR.mul (co h.1 0) (co h.1 0))) (ratR.add (ratR.mul g.1.w (ratR.mul (co h.1 1) (co h.1 1))) (ratR.add (ratR.mul g.1.w (ratR.mul (co h.1 2) (co h.1 2))) (ratR.mul g.1.w (ratR.mul (co h.1 3) (co h.1 3))))) = _
    unfold n4
    generalize co h.1 0 = a
    generalize co h.1 1 = b
    generalize co h.1 2 = c
    generalize co h.1 3 = d
    lib_ring
  rw [q, e]
  generalize g.1.w = t
  lib_ring
/-- the characters are class functions -/
theorem X_cj (n : Nat) (h g : Un ratR) : X n (cj h g) = X n g := by
  unfold X
  rw [re_cj]

theorem len_ad : ∀ (p q : List Q) (a : Nat), p.length ≤ a → q.length ≤ a → (SU2Haar.addL ratR p q).length ≤ a
  | [], _, _, _, h => h
  | _ :: _, [], _, h, _ => h
  | _ :: _, _ :: _, 0, h, _ => absurd h (Nat.not_succ_le_zero _)
  | _ :: p, _ :: q, a + 1, h, k => Nat.succ_le_succ (len_ad p q a (Nat.le_of_succ_le_succ h) (Nat.le_of_succ_le_succ k))
theorem len_sc (c : Q) : ∀ p : List Q, (SU2Haar.smulL ratR c p).length = p.length
  | [] => rfl
  | _ :: p => congrArg (· + 1) (len_sc c p)
theorem len_ch : ∀ n, (SU2Char.chiC ratR n).length ≤ n + 1 ∧ (SU2Char.chiC ratR (n + 1)).length ≤ n + 2
  | 0 => ⟨Nat.le_refl 1, Nat.le_refl 2⟩
  | n + 1 => ⟨(len_ch n).2, len_ad _ _ (n + 3) (Nat.succ_le_succ (len_ch n).2) (by
      rw [len_sc]
      exact Nat.le_trans (len_ch n).1 (Nat.le_add_right _ 2))⟩

theorem pd_X (n : Nat) : Pd n (X n) := ⟨HaarChi.Cp (SU2Char.chiC ratR n), HaarChi.vl_Cp _, HaarChi.dg_Cp n _ (len_ch n).1, fun u => (HaarChi.ev_Cp (co u.1) _).symm⟩

theorem pm_cj (g : Un ratR) : Pm 2 (fun h => cj h g) := pm_mu 1 1 _ _ (pm_iv 1 _ pm_id) (pm_mu 0 1 _ _ (pm_c 0 g) pm_id)

/-- the sum is the moment, up to the degree D -/
def Exa (w : Un ratR → Q) (l : List (Un ratR)) (D : Nat) : Prop :=
  ∀ (f : Un ratR → Q) (P : MP), MPIdent.VarsLt 4 P → DegLe D P → (∀ u, f u = evP (co u.1) P) → I ratR w l f = momP P

/-- **a finite sum** -/
theorem oneX (D : Nat) : ∃ (w : Un ratR → Q) (l : List (Un ratR)), (∀ u, ratO.le ratR.zero (w u)) ∧ sm ratR w l = ratR.one ∧
    (∀ f, Pd D f → Ri ratR (unG ratR) w l f ∧ Li ratR (unG ratR) w l f) ∧ Exa w l D := by
  obtain ⟨w, l, hu, h0, hx⟩ := CubSph.cub D
  have key : Exa (wl ratR dqU (att w l hu)) (ks dqU (att w l hu)) D := fun f P v d h => by
    refine (ded ratR dqU f (att w l hu)).symm.trans ((att_sm w f P v h l hu).trans ?_)
    exact hx P v d
  refine ⟨wl ratR dqU (att w l hu), ks dqU (att w l hu), fun u => wl_nn ratR ratO dqU u _ (att_nn w l hu h0), ?_, fun f hf => ?_, key⟩
  · have a := key (fun _ => ratR.one) (mpC ratR.one) (MPIdent.vl_C 4 _) (dg_c D _) (fun u => (evP_C (co u.1) ratR.one).symm)
    rw [SphStrict.mom_c] at a
    refine Eq.trans (sm_cg ratR _ _ (fun u => ?_) _) a
    show wl ratR dqU (att w l hu) u = ratR.mul (wl ratR dqU (att w l hu) u) ratR.one
    generalize wl ratR dqU (att w l hu) u = x
    lib_ring
  · obtain ⟨P, v, d, h⟩ := hf
    refine ⟨fun g => ?_, fun g => ?_⟩
    · rw [key f P v d h, ← mom_rr (co g.1) (co_un g) P v]
      refine key _ _ (MPIdent.vl_subst (fun k => HaarInv.vl_L _ k) P) (dg_sub _ (dg_L _) D P d) (fun u => ?_)
      rw [evP_subst, h]
      exact (MPIdent.evP_agree (co_r u.1 g.1) P v).symm
    · rw [key f P v d h, ← mom_rot (co g.1) (co_un g) P v]
      refine key _ _ (MPIdent.vl_subst (fun k => HaarInv.vl_L _ k) P) (dg_sub _ (dg_L _) D P d) (fun u => ?_)
      rw [evP_subst, h]
      exact (MPIdent.evP_agree (co_l g.1 u.1) P v).symm

/-! ## the coefficients -/

/-- d - 1, ..., 0 -/
def rg : Nat → List Nat
  | 0 => []
  | n + 1 => n :: rg n
theorem rg_lt : ∀ d n, n ∈ rg d → n < d
  | 0, _, h => nomatch h
  | d + 1, n, h => by
    cases h with
    | head => exact Nat.lt_succ_self _
    | tail _ k => exact Nat.lt_succ_of_lt (rg_lt d n k)

def δ (n k : Nat) : Q := SU2Char.cN ratR (SU2Haar.dl n k)
theorem δ1 (n : Nat) : δ n n = ratR.one := by
  unfold δ
  rw [SU2Char.dl_self]
  show ratR.add ratR.one ratR.zero = ratR.one
  lib_ring
theorem δ0 (n k : Nat) (h : n < k) : δ n k = ratR.zero := by
  unfold δ
  rw [SU2Char.dl_lt n k h]
  rfl
theorem δ0' (n k : Nat) (h : k < n) : δ n k = ratR.zero := by
  unfold δ
  rw [SU2Char.dl_gt n k h]
  rfl

theorem pick0 (v : Nat → Q) (k : Nat) : ∀ d, d ≤ k → sm ratR (fun n => ratR.mul (δ n k) (v n)) (rg d) = ratR.zero
  | 0, _ => rfl
  | d + 1, h => by
    show ratR.add (ratR.mul (δ d k) (v d)) (sm ratR (fun n => ratR.mul (δ n k) (v n)) (rg d)) = ratR.zero
    rw [pick0 v k d (Nat.le_of_succ_le h), δ0 d k h]
    generalize v d = x
    lib_ring
theorem pick (v : Nat → Q) (k : Nat) : ∀ d, k < d → sm ratR (fun n => ratR.mul (δ n k) (v n)) (rg d) = v k
  | 0, h => absurd h (Nat.not_lt_zero k)
  | d + 1, h => by
    show ratR.add (ratR.mul (δ d k) (v d)) (sm ratR (fun n => ratR.mul (δ n k) (v n)) (rg d)) = v k
    cases Nat.lt_or_ge k d with
    | inl a =>
      rw [pick v k d a, δ0' d k a]
      generalize v d = x
      generalize v k = y
      lib_ring
    | inr a =>
      have e : k = d := Nat.le_antisymm (Nat.le_of_lt_succ h) a
      subst e
      rw [pick0 v k k (Nat.le_refl k), δ1]
      generalize v k = x
      lib_ring

/-- a combination is recovered from its coefficients -/
theorem fin (v : Nat → Q) (d : Nat) : ∀ L, Lt d L → sm ratR (fun n => ratR.mul (cv L (δ n)) (v n)) (rg d) = cv L v
  | [], _ => by
    refine Eq.trans (sm_cg ratR _ (fun n => ratR.mul ratR.zero (v n)) (fun n => rfl) _) ?_
    rw [sm_sc]
    show _ = ratR.zero
    generalize sm ratR v (rg d) = x
    lib_ring
  | (c, k) :: L, h => by
    show sm ratR (fun n => ratR.mul (ratR.add (ratR.mul c (δ n k)) (cv L (δ n))) (v n)) (rg d) = ratR.add (ratR.mul c (v k)) (cv L v)
    rw [← fin v d L (fun z hz => h z (List.Mem.tail _ hz)), ← pick v k d (h (c, k) (List.Mem.head _)), ← sm_sc, ← sm_ad]
    refine sm_cg ratR _ _ (fun n => ?_) _
    generalize δ n k = x
    generalize cv L (δ n) = y
    generalize v n = z
    lib_ring

section
variable (w : Un ratR → Q) (l : List (Un ratR)) (D : Nat) (w1 : sm ratR w l = ratR.one)
  (hq : ∀ f, Pd D f → Ri ratR (unG ratR) w l f ∧ Li ratR (unG ratR) w l f) (hx : Exa w l D)

include hx in
/-- the characters are orthonormal -/
theorem orX (k n : Nat) (h : k + n ≤ D) : I ratR w l (fun u => ratR.mul (X k u) (X n u)) = δ n k := by
  obtain ⟨P, v, d, e⟩ := pd_le (k + n) D h _ (pd_mu k n _ _ (pd_X k) (pd_X n))
  refine (hx _ P v d e).trans (HaarChi.orth P v k n (fun ρ hρ => ?_))
  rw [← MPIdent.evP_agree (co_pt ρ hρ) P v]
  exact (e (un ρ hρ)).symm

include w1 in
theorem I_k (c : Q) : I ratR w l (fun _ => c) = c := by
  show sm ratR (fun u => ratR.mul (w u) c) l = c
  rw [sm_cg ratR _ (fun u => ratR.mul c (w u)) (fun u => ratR.mul_comm _ _) l, sm_sc, w1, ratR.mul_comm, ratR.one_mul]

include hq in
/-- the integral does not change under the conjugations -/
theorem I_cj (f : Un ratR → Q) (hf : Pd D f) (h : Un ratR) : I ratR w l (fun g => f (cj h g)) = I ratR w l f := by
  have p : Pd D (fun z => f ((unG ratR).mu ((unG ratR).iv h) z)) := pd_le (D * 1) D (Nat.le_of_eq (Nat.mul_one D)) _ (pd_cmp D 1 f _ (pm_mu 0 1 _ _ (pm_c 0 _) pm_id) hf)
  exact ((hq _ p).1 h).trans ((hq f hf).2 _)

/-- the average over the conjugations -/
def Av (f : Un ratR → Q) (g : Un ratR) : Q := I ratR w l (fun h => f (cj h g))

include hx in
theorem av_cv (E : Nat) (hE : E * 2 ≤ D) (f : Un ratR → Q) (hf : Pd E f) : ∃ L, Lt (E + 1) L ∧ ∀ g, Av w l f g = cv L (fun n => X n g) := by
  obtain ⟨P, v, d, e⟩ := hf
  obtain ⟨F, ⟨L, a, b⟩, k⟩ := P_sp E P d
  refine ⟨L, a, fun g => ?_⟩
  obtain ⟨S, v', d', e'⟩ := pd_le (E * 2) D hE _ (pd_cmp E 2 f (fun h => cj h g) (pm_cj g) ⟨P, v, d, e⟩)
  refine (hx _ S v' d' e').trans (Eq.trans ?_ ((k (co g.1) (co_un g)).trans (b _)))
  refine mom_unit _ _ v' (MPIdent.vl_subst (fun k => ConjAvg.vl_T (co g.1) k) P) (fun ρ hρ => ?_)
  rw [← MPIdent.evP_agree (co_pt ρ hρ) S v', ← MPIdent.evP_agree (co_pt ρ hρ) _ (MPIdent.vl_subst (fun k => ConjAvg.vl_T (co g.1) k) P), ← e' (un ρ hρ), evP_subst]
  refine (e _).trans ((MPIdent.evP_agree (cj_co (un ρ hρ).1 g.1) P v).trans ?_)
  exact Open.YangMillsC.HaarInv.evP_ext (fun k => (ConjAvg.ev_T _ _ k).symm) P

include w1 hq hx in
/-- the coefficients of the average -/
theorem coef (E n : Nat) (h : E + n ≤ D) (f : Un ratR → Q) (hf : Pd E f) (L : List (Q × Nat)) (a : Lt (E + 1) L) (b : ∀ g, Av w l f g = cv L (fun n => X n g)) :
    I ratR w l (fun u => ratR.mul (f u) (X n u)) = cv L (δ n) := by
  have p : Pd D (fun u => ratR.mul (f u) (X n u)) := pd_le (E + n) D h _ (pd_mu E n _ _ hf (pd_X n))
  have s1 : I ratR w l (fun g => ratR.mul (Av w l f g) (X n g)) = I ratR w l (fun u => ratR.mul (f u) (X n u)) := by
    have q : ∀ g, ratR.mul (Av w l f g) (X n g) = I ratR w l (fun h => ratR.mul (f (cj h g)) (X n (cj h g))) := fun g => by
      rw [ratR.mul_comm]
      refine (I_c ratR w l (X n g) (fun h => f (cj h g))).symm.trans (I_cg ratR w l _ _ (fun h => ?_))
      rw [X_cj, ratR.mul_comm]
    refine (I_cg ratR w l _ _ q).trans ((I_sw ratR w l (fun g h => ratR.mul (f (cj h g)) (X n (cj h g)))).trans ?_)
    exact (I_cg ratR w l _ _ (fun h => I_cj w l D hq _ p h)).trans (I_k w l w1 _)
  rw [← s1]
  have s2 : ∀ g, ratR.mul (Av w l f g) (X n g) = sm ratR (fun z => ratR.mul z.1 (ratR.mul (X z.2 g) (X n g))) L := fun g => by
    rw [b g, ratR.mul_comm]
    refine (sm_sc ratR (X n g) _ L).symm.trans (sm_cg ratR _ _ (fun z => ?_) L)
    show ratR.mul (X n g) (ratR.mul z.1 (X z.2 g)) = ratR.mul z.1 (ratR.mul (X z.2 g) (X n g))
    generalize X n g = x
    generalize X z.2 g = y
    lib_ring
  refine (I_cg ratR w l _ _ s2).trans ?_
  refine (ev_I w l L (fun k u => ratR.mul (X k u) (X n u))).symm.trans ?_
  exact sm_cm _ _ L (fun z hz => congrArg (ratR.mul z.1) (orX w l D hx z.2 n (Nat.le_trans (Nat.add_le_add_right (Nat.le_of_lt_succ (a z hz)) n) h)))

include w1 hq hx in
/-- **the expansion in characters** -/
theorem exp (E : Nat) (hE : E * 2 ≤ D) (f : Un ratR → Q) (hf : Pd E f) (g : Un ratR) :
    Av w l f g = sm ratR (fun n => ratR.mul (I ratR w l (fun u => ratR.mul (f u) (X n u))) (X n g)) (rg (E + 1)) := by
  obtain ⟨L, a, b⟩ := av_cv w l D hx E hE f hf
  have hD : E + E ≤ D := by
    rw [← Nat.mul_two]
    exact hE
  rw [b g, ← fin (fun n => X n g) (E + 1) L a]
  exact (sm_cm _ _ _ (fun n hn => congrArg (fun t => ratR.mul t (X n g)) (coef w l D w1 hq hx E n (Nat.le_trans (Nat.add_le_add_left (Nat.le_of_lt_succ (rg_lt _ n hn)) E) hD) f hf L a b))).symm

/-- a combination of lower characters has no coefficient n -/
theorem cv0 (n d : Nat) (h : d ≤ n) : ∀ L, Lt d L → cv L (δ n) = ratR.zero
  | [], _ => rfl
  | (c, k) :: L, a => by
    show ratR.add (ratR.mul c (δ n k)) (cv L (δ n)) = ratR.zero
    rw [cv0 n d h L (fun z hz => a z (List.Mem.tail _ hz)), δ0' n k (Nat.lt_of_lt_of_le (a (c, k) (List.Mem.head _)) h)]
    lib_ring

include w1 hq hx in
/-- **a polynomial of lower degree is orthogonal to the character** -/
theorem low (k n : Nat) (h : k < n) (hD : n * 2 ≤ D) (f : Un ratR → Q) (hf : Pd k f) : I ratR w l (fun u => ratR.mul (f u) (X n u)) = ratR.zero := by
  obtain ⟨L, a, b⟩ := av_cv w l D hx k (Nat.le_trans (Nat.mul_le_mul_right 2 (Nat.le_of_lt h)) hD) f hf
  rw [coef w l D w1 hq hx k n (Nat.le_trans (Nat.add_le_add_right (Nat.le_of_lt h) n) (by
    rw [← Nat.mul_two]
    exact hD)) f hf L a b]
  exact cv0 n (k + 1) h L a
end

end ChiExp

#print axioms ChiExp.sp_eo
#print axioms ChiExp.P_sp
#print axioms ChiExp.cj_co
#print axioms ChiExp.X_cj
#print axioms ChiExp.pd_X
#print axioms ChiExp.oneX
#print axioms ChiExp.fin
#print axioms ChiExp.orX
#print axioms ChiExp.av_cv
#print axioms ChiExp.coef
#print axioms ChiExp.exp
#print axioms ChiExp.low
