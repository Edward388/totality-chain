/-
  ym/CurlMove — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 20): the cost of moving a plaquette of SU(2) to both sides,
  measured by the covariant curl of the displacements instead of their size.
  When the links of a plaquette P are displaced by g_i and by g_i*, the two new plaquettes are W⁺ P and W⁻ P, where W⁺ is a product of
  conjugates h_i of the displacements (or their inverses) and W⁻ the product of the h_i* in the same order.
    X = Σ (h_i − 1) is the covariant curl (up to second order); |h_i − 1| ≤ b, |X| ≤ χ, |P − 1| ≤ p.
    first     |W − 1 − X| ≤ k² b² for a product of k factors
    curl      **re W⁺P + re W⁻P ≥ 2 re P − (χ + k² b²)² − k (k+1) b² p**
    plaq      the same for the plaquette of four links, k = 4: the cost is at most (χ + 16 b²)² + 20 b² p
  For displacements which are flat or pure gauge the curl χ is small, and near a flat configuration p is small, so the cost is
  of fourth order when χ and p are of the order of b², while ym/PlaqMove gives 20 b² only.
  Over every ordered commutative ring with Rt.  Lean 4 core only, no axioms.
-/
import ym.FlatStep

namespace CurlMove

open YMChain QBinom UVRec TwistGap SheetSum RectStokes PathShift PlaqMove FlatStep
open SU2Char (cN)

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem half (a b : R) (h : O.le (K.add a a) (K.add b b)) : O.le a b := by
  cases O.le_total a b with
  | inl x => exact x
  | inr x => exact of_cert K O _ _ _ (nn_add K O _ _ (to_sub K O _ _ h) (to_sub K O _ _ x)) (by lib_ring)

/-- q − 1 -/
def m1 (q : H4 R) : H4 R := qa K q (qg K (qo K))

theorem qn_m1 (q : H4 R) (h : qn K q = K.one) : qn K (m1 K q) = K.add (K.add K.one (K.neg q.w)) (K.add K.one (K.neg q.w)) := by
  have e : qn K (m1 K q) = K.add (qn K q) (K.add K.one (K.neg (K.add q.w q.w))) := by
    cases q with | mk a v =>
    cases v
    dsimp only [m1, qn, qa, qg, qo, nr, dot, ad, ng]
    lib_ring
  rw [e, h]
  generalize q.w = w
  lib_ring

/-- a displacement of size b -/
structure Sm (b : R) (h : H4 R) : Prop where
  un : qn K h = K.one
  nb : Nb K O (m1 K h) b

theorem m1_qc (h : H4 R) : m1 K (qc K h) = qc K (m1 K h) := by
  apply h4_ext <;>
  · cases h with | mk a v =>
    cases v
    dsimp only [m1, qa, qg, qo, qc, ad, ng]
    try lib_ring

theorem sm_qc (b : R) (h : H4 R) (s : Sm K O b h) : Sm K O b (qc K h) := ⟨by rw [qn_qc]; exact s.un, by rw [m1_qc]; exact nb_qc K O _ _ s.nb⟩

theorem sm_cj (b : R) (g h : H4 R) (ug : qn K g = K.one) (s : Sm K O b h) : Sm K O b (cj K g h) := by
  refine ⟨cj_un K g h ug s.un, s.nb.1, ?_⟩
  have e : qn K (m1 K (cj K g h)) = qn K (m1 K h) := by
    have w : (cj K g h).w = h.w := by
      unfold cj
      rw [StepCost.re_cyc K, ← qm_assoc, inv_l K g ug, one_qm]
    rw [qn_m1 K _ (cj_un K g h ug s.un), qn_m1 K h s.un, w]
  rw [e]
  exact s.nb.2

theorem sm_dp (h1 : O.le K.zero K.one) (b : R) (h : H4 R) (s : Sm K O b h) : Dp K O b h := by
  have q := qn_m1 K h s.un
  have n := to_sub K O _ _ s.nb.2
  rw [q] at n
  have r := to_sub K O _ _ (StepCost.re_le K O h1 h s.un)
  refine ⟨s.un, ?_, ?_⟩
  · refine of_cert K O _ _ _ (nn_add K O _ _ n r) ?_
    generalize h.w = w
    lib_ring
  · -- |v|² = 1 − w² = 2 (1 − w) − (1 − w)²
    have v : nr K h.v = K.add K.one (K.neg (K.mul h.w h.w)) := by
      have u : K.add (K.mul h.w h.w) (nr K h.v) = K.one := s.un
      rw [← u]
      generalize nr K h.v = z
      generalize h.w = w
      lib_ring
    rw [v]
    refine of_cert K O _ _ _ (nn_add K O _ _ n (sq0 K O (K.add K.one (K.neg h.w)))) ?_
    generalize h.w = w
    lib_ring

/-! ## the two products -/

def wa : List (H4 R) → H4 R
  | [] => qo K
  | h :: l => qm K (wa l) h
def wb : List (H4 R) → H4 R
  | [] => qo K
  | h :: l => qm K (wb l) (qc K h)
/-- the curl -/
def cu : List (H4 R) → H4 R
  | [] => ⟨K.zero, ⟨K.zero, K.zero, K.zero⟩⟩
  | h :: l => qa K (cu l) (m1 K h)
def pr1 : List (H4 R) → List (H4 R × H4 R)
  | [] => []
  | h :: l => (qo K, h) :: pr1 l

theorem len1 : ∀ l : List (H4 R), (pr1 K l).length = l.length
  | [] => rfl
  | _ :: l => congrArg (· + 1) (len1 l)

theorem pr1_eq : ∀ l : List (H4 R), wP K (pr1 K l) = qo K ∧ wA K (pr1 K l) = wa K l ∧ wB K (pr1 K l) = wb K l
  | [] => ⟨rfl, rfl, rfl⟩
  | h :: l => by
    obtain ⟨a, b, c⟩ := pr1_eq l
    refine ⟨?_, ?_, ?_⟩
    · show qm K (wP K (pr1 K l)) (qo K) = _
      rw [a, qm_one]
    · show qm K (qm K (wA K (pr1 K l)) (qo K)) h = qm K (wa K l) h
      rw [b, qm_one]
    · show qm K (qm K (wB K (pr1 K l)) (qo K)) (qc K h) = qm K (wb K l) (qc K h)
      rw [c, qm_one]

theorem wb_wa : ∀ l : List (H4 R), wb K l = wa K (ModeMass.mp (qc K) l)
  | [] => rfl
  | h :: l => congrArg (fun q => qm K q (qc K h)) (wb_wa l)

theorem cu_qc : ∀ l : List (H4 R), cu K (ModeMass.mp (qc K) l) = qc K (cu K l)
  | [] => by
    apply h4_ext <;>
    · dsimp only [ModeMass.mp, cu, qc, ng]
      try lib_ring
  | h :: l => by
    show qa K (cu K (ModeMass.mp (qc K) l)) (m1 K (qc K h)) = qc K (qa K (cu K l) (m1 K h))
    rw [cu_qc l, m1_qc]
    generalize cu K l = x
    generalize m1 K h = y
    apply h4_ext <;>
    · cases x with | mk a v =>
      cases v
      cases y with | mk b u =>
      cases u
      dsimp only [qa, qc, ad, ng]
      try lib_ring

variable (rt : Rt K O)

theorem nb_mono (x : H4 R) (a b : R) (h : Nb K O x a) (ab : O.le a b) : Nb K O x b :=
  ⟨O.le_trans _ _ _ h.1 ab, O.le_trans _ _ _ h.2 (mul_sq K O _ _ _ _ h.1 (O.le_trans _ _ _ h.1 ab) ab ab)⟩

include rt in
/-- **the first order of a product** -/
theorem first (h1 : O.le K.zero K.one) (b : R) (b0 : O.le K.zero b) : ∀ l : List (H4 R), (∀ h, h ∈ l → Sm K O b h) →
    Nb K O (m1 K (wa K l)) (K.mul (cN K l.length) b) ∧ Nb K O (qa K (m1 K (wa K l)) (qg K (cu K l))) (K.mul (cN K (l.length * l.length)) (K.mul b b))
  | [], _ => by
    have z : ∀ c, O.le K.zero (K.mul K.zero c) := fun c => of_cert K O _ _ _ (O.le_refl K.zero) (by lib_ring)
    refine ⟨⟨z _, ?_⟩, ⟨z _, ?_⟩⟩
    · refine of_cert K O _ _ _ (O.le_refl K.zero) ?_
      show K.add (K.mul (K.mul K.zero b) (K.mul K.zero b)) (K.neg (qn K (m1 K (qo K)))) = K.zero
      dsimp only [m1, qn, qa, qg, qo, nr, dot, ad, ng]
      lib_ring
    · refine of_cert K O _ _ _ (O.le_refl K.zero) ?_
      show K.add (K.mul (K.mul K.zero (K.mul b b)) (K.mul K.zero (K.mul b b))) (K.neg (qn K (qa K (m1 K (qo K)) (qg K (cu K []))))) = K.zero
      dsimp only [cu, m1, qn, qa, qg, qo, nr, dot, ad, ng]
      lib_ring
  | h :: l, H => by
    obtain ⟨a, r⟩ := first h1 b b0 l (fun x hx => H x (List.Mem.tail _ hx))
    have s := H h (List.Mem.head _)
    have N := SU2CharExp.cN_nn K O h1
    have e1 : m1 K (qm K (wa K l) h) = qa K (qm K (m1 K (wa K l)) h) (m1 K h) := by
      apply h4_ext <;>
      · generalize wa K l = x
        cases x with | mk x0 v =>
        cases v
        cases h with | mk y0 u =>
        cases u
        dsimp only [m1, qm, qa, qg, qo, dot, cr, ad, sc, ng]
        lib_ring
    have e2 : qa K (m1 K (qm K (wa K l) h)) (qg K (qa K (cu K l) (m1 K h))) = qa K (qa K (m1 K (wa K l)) (qg K (cu K l))) (qm K (m1 K (wa K l)) (m1 K h)) := by
      apply h4_ext <;>
      · generalize wa K l = x
        generalize cu K l = c
        cases x with | mk x0 v =>
        cases v
        cases c with | mk c0 w =>
        cases w
        cases h with | mk y0 u =>
        cases u
        dsimp only [m1, qm, qa, qg, qo, dot, cr, ad, sc, ng]
        lib_ring
    constructor
    · show Nb K O (m1 K (qm K (wa K l) h)) (K.mul (cN K (l.length + 1)) b)
      rw [e1]
      have t := nb_add K O rt _ _ _ _ (nb_mul K O _ _ _ _ a (nb_one K O h1 h s.un)) s.nb
      have q : K.add (K.mul (K.mul (cN K l.length) b) K.one) b = K.mul (cN K (l.length + 1)) b := by
        rw [SU2Char.cN_add K l.length 1, show cN K 1 = K.one from SU2CharExp.cN_one K]
        generalize cN K l.length = n
        lib_ring
      rw [q] at t
      exact t
    · show Nb K O (qa K (m1 K (qm K (wa K l) h)) (qg K (qa K (cu K l) (m1 K h)))) (K.mul (cN K ((l.length + 1) * (l.length + 1))) (K.mul b b))
      rw [e2]
      refine nb_mono K O _ _ _ (nb_add K O rt _ _ _ _ r (nb_mul K O _ _ _ _ a s.nb)) (of_cert K O _ _ _ (O.mul_nonneg _ _ (N (l.length + 1)) (sq0 K O b)) ?_)
      rw [show (l.length + 1) * (l.length + 1) = l.length * l.length + l.length + (l.length + 1) by lib_nat, SU2Char.cN_add K (l.length * l.length + l.length) (l.length + 1),
        SU2Char.cN_add K (l.length * l.length) l.length]
      generalize cN K (l.length * l.length) = x
      generalize cN K l.length = y
      generalize cN K (l.length + 1) = z
      lib_ring

theorem wa_un (b : R) : ∀ l : List (H4 R), (∀ h, h ∈ l → Sm K O b h) → qn K (wa K l) = K.one
  | [], _ => qo1 K
  | h :: l, H => un_mul K _ _ (wa_un b l (fun x hx => H x (List.Mem.tail _ hx))) (H h (List.Mem.head _)).un

include rt in
/-- the defect of the product by the curl -/
theorem dfc (h1 : O.le K.zero K.one) (b χ : R) (b0 : O.le K.zero b) (l : List (H4 R)) (H : ∀ h, h ∈ l → Sm K O b h) (hc : Nb K O (cu K l) χ) :
    O.le (K.add (K.add K.one (K.neg (wa K l).w)) (K.add K.one (K.neg (wa K l).w)))
      (K.mul (K.add χ (K.mul (cN K (l.length * l.length)) (K.mul b b))) (K.add χ (K.mul (cN K (l.length * l.length)) (K.mul b b)))) := by
  have t := nb_add K O rt _ _ _ _ hc (first K O rt h1 b b0 l H).2
  have e : qa K (cu K l) (qa K (m1 K (wa K l)) (qg K (cu K l))) = m1 K (wa K l) := by
    generalize m1 K (wa K l) = x
    generalize cu K l = y
    apply h4_ext <;>
    · cases x with | mk x0 v =>
      cases v
      cases y with | mk y0 u =>
      cases u
      dsimp only [qa, qg, ad, ng]
      lib_ring
  rw [e] at t
  have s := t.2
  rw [qn_m1 K _ (wa_un K O b l H)] at s
  exact s

include rt in
/-- **the cost by the curl** -/
theorem curl (h1 : O.le K.zero K.one) (b χ p : R) (b0 : O.le K.zero b) (l : List (H4 R)) (H : ∀ h, h ∈ l → Sm K O b h) (hc : Nb K O (cu K l) χ) (P : H4 R) (uP : qn K P = K.one) (hp : Nb K O (m1 K P) p) :
    O.le (K.add (K.add P.w P.w) (K.neg (K.add (K.mul (K.add χ (K.mul (cN K (l.length * l.length)) (K.mul b b))) (K.add χ (K.mul (cN K (l.length * l.length)) (K.mul b b))))
        (K.mul (K.mul (cN K (l.length * (l.length + 1))) (K.mul b b)) p))))
      (K.add (qm K (wa K l) P).w (qm K (wb K l) P).w) := by
  have H' : ∀ h, h ∈ ModeMass.mp (qc K) l → Sm K O b h := ModeMass.mem_mp (qc K) (Sm K O b) l (fun a ha => sm_qc K O b a (H a ha))
  have A := dfc K O rt h1 b χ b0 l H hc
  have B := dfc K O rt h1 b χ b0 (ModeMass.mp (qc K) l) H' (by
    rw [cu_qc]
    exact nb_qc K O _ _ hc)
  rw [← wb_wa, ModeMass.len_mp] at B
  -- the vector parts
  have wd := (word K O rt h1 b b0 (pr1 K l) (by
    have g : ∀ l : List (H4 R), (∀ h, h ∈ l → Sm K O b h) → ∀ x, x ∈ pr1 K l → qn K x.1 = K.one ∧ Dp K O b x.2 := fun l => by
      induction l with
      | nil => exact fun _ x hx => nomatch hx
      | cons h l ih =>
        intro H x hx
        cases hx with
        | head => exact ⟨qo1 K, sm_dp K O h1 b h (H h (List.Mem.head _))⟩
        | tail _ hx => exact ih (fun y hy => H y (List.Mem.tail _ hy)) x hx
    exact g l H)).2.1
  rw [(pr1_eq K l).1, (pr1_eq K l).2.1, (pr1_eq K l).2.2, len1] at wd
  have vn : ∀ (x : H4 R) (a : R), Nb K O x a → Nb K O (vc K x) a := fun x a h => ⟨h.1, O.le_trans _ _ _ (by
    rw [qn_vc]
    exact of_cert K O _ _ _ (sq0 K O x.w) (by
      unfold qn
      generalize nr K x.v = z
      generalize x.w = w
      lib_ring)) h.2⟩
  have crr := nb_mul K O _ _ _ _ (vn _ _ wd) (vn _ _ hp)
  have cn : Nb K O (qg K (qm K (vc K (E2 K (qo K) (wa K l) (wb K l))) (vc K (m1 K P)))) (K.mul (K.mul (cN K (l.length * (l.length + 1))) (K.mul b b)) p) := ⟨crr.1, by
    rw [QuadLow.qg_qn]
    exact crr.2⟩
  have ci := to_sub K O _ _ (w_le K O rt _ _ cn)
  have uA := to_sub K O _ _ (StepCost.re_le K O h1 (wa K l) (wa_un K O b l H))
  have uB := to_sub K O _ _ (StepCost.re_le K O h1 (wb K l) (by
    rw [wb_wa]
    exact wa_un K O b _ H'))
  have uP' := to_sub K O _ _ (StepCost.re_le K O h1 P uP)
  have q := O.mul_nonneg _ _ (nn_add K O _ _ uA uB) uP'
  have two := nn_add K O _ _ (nn_add K O _ _ (to_sub K O _ _ A) (to_sub K O _ _ B)) (nn_add K O _ _ (nn_add K O _ _ q q) (nn_add K O _ _ ci ci))
  refine half K O _ _ (of_cert K O _ _ _ two ?_)
  generalize K.mul (cN K (l.length * l.length)) (K.mul b b) = c1
  generalize K.mul (K.mul (cN K (l.length * (l.length + 1))) (K.mul b b)) p = c2
  generalize wa K l = x
  generalize wb K l = y
  cases x with | mk x0 v =>
  cases v
  cases y with | mk y0 u =>
  cases u
  cases P with | mk z0 w =>
  cases w
  dsimp only [E2, rl, vc, m1, qm, qa, qg, qo, dot, cr, ad, sc, ng]
  lib_ring

/-! ## the plaquette of four links -/

section
variable {A : Type}

/-- the conjugates of the displacements along the plaquette -/
def hh (x g : A → H4 R) (p : A × A × A × A) : List (H4 R) :=
  [cj K (qm K (qm K (x p.1) (x p.2.1)) (qc K (x p.2.2.1))) (qc K (g p.2.2.2)), cj K (qm K (x p.1) (x p.2.1)) (qc K (g p.2.2.1)), cj K (qm K (x p.1) (x p.2.1)) (g p.2.1), cj K (x p.1) (g p.1)]
/-- the plaquette -/
def plq (x : A → H4 R) (p : A × A × A × A) : H4 R := qm K (qm K (qm K (x p.1) (x p.2.1)) (qc K (x p.2.2.1))) (qc K (x p.2.2.2))

theorem cj_qc (a g : H4 R) : qc K (cj K a g) = cj K a (qc K g) := by
  unfold cj
  rw [qc_qm, qc_qm, TorusComb.qcc, qm_assoc]

theorem wa_hh (x g : A → H4 R) (ux : ∀ l, qn K (x l) = K.one) (p : A × A × A × A) : qm K (wa K (hh K x g p)) (plq K x p) = plq K (mv K x g) p := by
  show qm K (qm K (qm K (qm K (qm K (qo K) (cj K (x p.1) (g p.1))) (cj K (qm K (x p.1) (x p.2.1)) (g p.2.1))) (cj K (qm K (x p.1) (x p.2.1)) (qc K (g p.2.2.1))))
    (cj K (qm K (qm K (x p.1) (x p.2.1)) (qc K (x p.2.2.1))) (qc K (g p.2.2.2)))) (plq K x p) = _
  have u1 := ux p.1
  have u2 := ux p.2.1
  have u3 := ux p.2.2.1
  unfold plq mv cj
  generalize x p.1 = a at u1 ⊢
  generalize x p.2.1 = b at u2 ⊢
  generalize x p.2.2.1 = c at u3 ⊢
  generalize x p.2.2.2 = d
  have u3' : qn K (qc K c) = K.one := by rw [qn_qc]; exact u3
  rw [one_qm]
  repeat rw [qc_qm]
  repeat rw [qm_assoc]
  repeat first
    | rw [can K a _ u1]
    | rw [can K b _ u2]
    | rw [can K (qc K c) _ u3']

theorem wb_hh (x g : A → H4 R) (ux : ∀ l, qn K (x l) = K.one) (p : A × A × A × A) : qm K (wb K (hh K x g p)) (plq K x p) = plq K (mv K x (inv K g)) p := by
  rw [← wa_hh K x (inv K g) ux p, wb_wa]
  show qm K (wa K [qc K (cj K _ _), qc K (cj K _ _), qc K (cj K _ _), qc K (cj K _ _)]) _ = _
  rw [cj_qc, cj_qc, cj_qc, cj_qc]
  rfl

include rt in
/-- **the plaquette** -/
theorem plaq (h1 : O.le K.zero K.one) (b χ q : R) (b0 : O.le K.zero b) (x g : A → H4 R) (ux : ∀ l, qn K (x l) = K.one) (hg : ∀ l, Sm K O b (g l)) (p : A × A × A × A)
    (hc : Nb K O (cu K (hh K x g p)) χ) (hq : Nb K O (m1 K (plq K x p)) q) :
    O.le (K.add (K.add (pl K x p) (pl K x p)) (K.neg (K.add (K.mul (K.add χ (K.mul (cN K 16) (K.mul b b))) (K.add χ (K.mul (cN K 16) (K.mul b b)))) (K.mul (K.mul (cN K 20) (K.mul b b)) q))))
      (K.add (pl K (mv K x g) p) (pl K (mv K x (inv K g)) p)) := by
  have ab := un_mul K _ _ (ux p.1) (ux p.2.1)
  have u3 : qn K (qc K (x p.2.2.1)) = K.one := by rw [qn_qc]; exact ux _
  have u4 : qn K (qc K (x p.2.2.2)) = K.one := by rw [qn_qc]; exact ux _
  have c := curl K O rt h1 b χ q b0 (hh K x g p) (fun h hh' => by
    cases hh' with
    | head => exact sm_cj K O b _ _ (un_mul K _ _ ab u3) (sm_qc K O b _ (hg _))
    | tail _ hh' =>
      cases hh' with
      | head => exact sm_cj K O b _ _ ab (sm_qc K O b _ (hg _))
      | tail _ hh' =>
        cases hh' with
        | head => exact sm_cj K O b _ _ ab (hg _)
        | tail _ hh' =>
          cases hh' with
          | head => exact sm_cj K O b _ _ (ux _) (hg _)
          | tail _ hh' => exact nomatch hh') hc (plq K x p) (un_mul K _ _ (un_mul K _ _ ab u3) u4) hq
  rw [wa_hh K x g ux p, wb_hh K x g ux p] at c
  exact c

end

end CurlMove

#print axioms CurlMove.first
#print axioms CurlMove.curl
#print axioms CurlMove.wa_hh
#print axioms CurlMove.plaq
