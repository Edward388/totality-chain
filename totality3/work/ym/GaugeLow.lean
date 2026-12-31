/-
  ym/GaugeLow — T45, CL1-b3 (Band0, region of BandP, step 47m-15aq): the lower bound of the gauge-fixed periodic form by the scalar form.
  Four commuting maps U_i which keep the length, N = r + a sites, 4 N = b + a links; the first r sites are the root, the links 0, …, a − 1 are the tree (HYPOTHESES:
  the numbering Nb, and hp: the difference dφ on the tree link i is φ_i plus a combination of φ_0, …, φ_{i−1}).
    sum      a sum over directions and sites is the sum over the numbers of the links
    dl_ex    the form ⟨Δφ, φ⟩ for φ = 0 at the root has pivots
    low_box  W = ∏ p(Δ + μ), H = ∏ p(|curl B|² + μ |B|²) with B = 0 on the tree: **μ^(2 r) W² ≤ (2 (1 + 32 / μ))^r H**
  That a box has such a numbering is not proved here.  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.LinkBox

namespace GaugeLow

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec (to_sub of_cert nn_add)
open YMChain (Pos)
open OrthSys OpHodge SiteForm LinkBox
open PivAdd (PD pd ok pd_nn)
open PivMove (dg dg_s dg_ok)
open PivFun (su Is mf tv)
open ModeSum (su_ext su_add su_mul su_nn su_swap su_zero)
open GaugePiv (Lm)
open RootLow (cj Tt o1)
open RootTop (cz)
open NumSys (Nm' bas bas_e bas_n bas_s kr t_su)
open TreeNum (mt)
open SU2Char (cN)

theorem pd_pos : ∀ (n : Nat) (D : PD n), ok n D → Pos ratR ratO (pd n D)
  | 0, _, _ => HomPos.pos_ge _ (ratO.le_refl _)
  | n + 1, D, h => HomPos.pos_mul _ _ h.1 (pd_pos n D.2 h.2)

theorem cast {n m : Nat} (h : n = m) (D : PD n) (F : (Nat → Q) → Q) (hD : Is n D F) : ∃ D' : PD m, Is m D' F ∧ pd m D' = pd n D := by
  subst h
  exact ⟨D, hD, rfl⟩

theorem ex_ad (j S : Nat) (h : S ≤ j) : ∃ i, j = S + i := by
  induction h with
  | refl => exact ⟨0, rfl⟩
  | step _ ih =>
    obtain ⟨i, hi⟩ := ih
    exact ⟨i + 1, congrArg Nat.succ hi⟩

theorem hf_nn : ratO.le ratR.zero HalfOb.hf := (SphPos.inv_pos _ (HomPos.pos_ge _ (of_cert ratR ratO _ _ _ o1 (by lib_ring)))).1

/-- the numbering of the links -/
structure Nb (n N M : Nat) (σ t1 t2 : Nat → Nat) : Prop where
  lt : ∀ i y, i < n → y < N → σ (N * i + y) < M
  inv : ∀ l, l < M → t1 l < n ∧ t2 l < N ∧ σ (N * t1 l + t2 l) = l
  val : ∀ i y, i < n → y < N → t1 (σ (N * i + y)) = i ∧ t2 (σ (N * i + y)) = y

theorem split_n (N : Nat) : ∀ n k, k < N * n → ∃ i y, i < n ∧ y < N ∧ k = N * i + y
  | 0, k, h => absurd h (Nat.not_lt_zero k)
  | n + 1, k, h => by
    cases Nat.lt_or_ge k (N * n) with
    | inl l =>
      obtain ⟨i, y, a, b, c⟩ := split_n N n k l
      exact ⟨i, y, Nat.lt_succ_of_lt a, b, c⟩
    | inr l =>
      obtain ⟨y, hy⟩ := ex_ad k (N * n) l
      refine ⟨n, y, Nat.lt_succ_self n, ?_, hy⟩
      rw [hy] at h
      cases Nat.lt_or_ge y N with
      | inl q => exact q
      | inr q => exact absurd h (Nat.not_lt_of_ge (Nat.add_le_add_left q (N * n)))

theorem idx {n N i y : Nat} (hi : i < n) (hy : y < N) : N * i + y < N * n := Nat.lt_of_lt_of_le (Nat.add_lt_add_left hy (N * i)) (Nat.mul_le_mul_left N hi)

section
variable {n N M : Nat} {σ t1 t2 : Nat → Nat} (hb : Nb n N M σ t1 t2)

include hb in
theorem two (l i y : Nat) (hi : i < n) (hy : y < N) (hl : l < M) : bas l (σ (N * i + y)) = ratR.mul (bas i (t1 l)) (bas y (t2 l)) := by
  obtain ⟨v1, v2⟩ := hb.val i y hi hy
  obtain ⟨_, _, w3⟩ := hb.inv l hl
  cases Nat.decEq (σ (N * i + y)) l with
  | isTrue e =>
    rw [← e, v1, v2, bas_e, bas_e, bas_e]
    exact (ratR.one_mul _).symm
  | isFalse e =>
    rw [bas_n l _ e]
    cases Nat.decEq (t1 l) i with
    | isFalse f =>
      rw [bas_n i _ f]
      lib_ring
    | isTrue f =>
      rw [bas_n y (t2 l) (fun g => e (by rw [← f, ← g]; exact w3))]
      lib_ring

include hb in
/-- **the sum over the links** -/
theorem sum (g : Nat → Q) : su n (fun i => su N (fun y => g (σ (N * i + y)))) = su M g := by
  have e : ∀ i, i < n → su N (fun y => g (σ (N * i + y))) = su M (fun l => ratR.mul (g l) (bas i (t1 l))) := fun i hi => by
    rw [su_ext N _ (fun y => su M (fun l => ratR.mul (ratR.mul (g l) (bas i (t1 l))) (bas y (t2 l)))) (fun y hy => by
      rw [← kr (σ (N * i + y)) g M (hb.lt i y hi hy)]
      exact su_ext M _ _ (fun l hl => by
        rw [two hb l i y hi hy hl]
        lib_ring)), su_swap]
    refine su_ext M _ _ (fun l hl => ?_)
    rw [su_mul, su_ext N (fun y => bas y (t2 l)) (fun y => ratR.mul ratR.one (bas y (t2 l))) (fun y _ => (ratR.one_mul _).symm), kr (t2 l) (fun _ => ratR.one) N (hb.inv l hl).2.1]
    lib_ring
  rw [su_ext n _ _ e, su_swap]
  refine su_ext M _ _ (fun l hl => ?_)
  rw [su_mul, su_ext n (fun i => bas i (t1 l)) (fun i => ratR.mul ratR.one (bas i (t1 l))) (fun i _ => (ratR.one_mul _).symm), kr (t1 l) (fun _ => ratR.one) n (hb.inv l hl).1]
  lib_ring
end

section
variable {X : Type} {s : (X → Q) → Q} (hs : Sm s) (U R : Nat → (X → Q) → X → Q) (o : ∀ i, Ob s s (U i) (R i) ratR.one) (cm : ∀ i j f x, U i (U j f) x = U j (U i f) x) (n r a b : Nat)
  (κ : Nat → X) (κ' : X → Nat) (hN : Nm' s (r + a) κ κ') (σ t1 t2 : Nat → Nat) (hb : Nb n (r + a) (a + b) σ t1 t2)

/-- the difference on the links -/
def dd' (φ : Nat → Q) (l : Nat) : Q := df U (t1 l) (Pf r κ' φ) (κ (t2 l))

include o in
theorem dl_ln : Ln (dd' U r κ κ' t1 t2) := by
  have e0 : ∀ (c : Q) (f g : Nat → Q) (x : X), Pf r κ' (fun i => ratR.add (ratR.mul c (f i)) (g i)) x = ratR.add (ratR.mul c (Pf r κ' f x)) (Pf r κ' g x) := fun c f g x => by
    unfold Pf cj
    cases Nat.decLt (κ' x) r with
    | isTrue h =>
      show ratR.zero = ratR.add (ratR.mul c ratR.zero) ratR.zero
      lib_ring
    | isFalse h => rfl
  refine ⟨fun f g h l => ?_, fun c f g l => ?_⟩
  · have p : ∀ x, Pf r κ' f x = Pf r κ' g x := fun x => by
      unfold Pf cj
      cases Nat.decLt (κ' x) r with
      | isTrue _ => rfl
      | isFalse _ => exact h _
    unfold dd' df
    rw [(o (t1 l)).lT.ex _ _ p, p]
  · unfold dd' df
    rw [(o (t1 l)).lT.ex _ _ (e0 c f g), e0 c f g, (o (t1 l)).lT.ln]
    generalize U (t1 l) (Pf r κ' f) (κ (t2 l)) = x1
    generalize U (t1 l) (Pf r κ' g) (κ (t2 l)) = x2
    generalize Pf r κ' f (κ (t2 l)) = x3
    generalize Pf r κ' g (κ (t2 l)) = x4
    lib_ring

/-- the matrix on the other links -/
def cc (j k : Nat) : Q := dd' U r κ κ' t1 t2 (bas k) (a + j)

include o hN in
theorem dl_m (φ : Nat → Q) (l : Nat) : dd' U r κ κ' t1 t2 φ l = su a (fun k => ratR.mul (dd' U r κ κ' t1 t2 (bas k) l) (φ k)) := by
  have e : ∀ x, Pf r κ' φ x = Pf r κ' (fun y => su a (fun k => ratR.mul (φ k) (bas k y))) x := fun x => by
    unfold Pf cj
    cases Nat.decLt (κ' x) r with
    | isTrue _ => rfl
    | isFalse h =>
      show φ (κ' x - r) = su a (fun k => ratR.mul (φ k) (bas k (κ' x - r)))
      obtain ⟨y, hy⟩ := ex_ad (κ' x) r (Nat.ge_of_not_lt h)
      have q := hN.1 x
      rw [hy] at q ⊢
      rw [PivCat.sb_ad]
      refine (kr y φ a ?_).symm
      cases Nat.lt_or_ge y a with
      | inl z => exact z
      | inr z => exact absurd q (Nat.not_lt_of_ge (Nat.add_le_add_left z r))
  have a1 : dd' U r κ κ' t1 t2 φ l = dd' U r κ κ' t1 t2 (fun y => su a (fun k => ratR.mul (φ k) (bas k y))) l := by
    unfold dd' df
    rw [(o (t1 l)).lT.ex _ _ e, e]
  rw [a1, t_su (dl_ln U R o r κ κ' t1 t2) l φ bas a]
  exact su_ext a _ _ (fun k _ => ratR.mul_comm _ _)

variable (p : Nat → Nat → Q) (hp : ∀ φ i, i < a → dd' U r κ κ' t1 t2 φ i = ratR.add (φ i) (su i (fun j => ratR.mul (p i j) (φ j))))

include hs o hN hb in
/-- the form of the Laplacian on the links -/
theorem lp_l (φ : Nat → Q) : su a (fun i => ratR.mul (Lm a (fun i j => Lp U R n κ κ' (r + i) (r + j)) φ i) (φ i)) = su (a + b) (fun l => ratR.mul (dd' U r κ κ' t1 t2 φ l) (dd' U r κ κ' t1 t2 φ l)) := by
  have e1 : ∀ i, Lm (r + a) (Lp U R n κ κ') (cj r (fun _ => ratR.zero) φ) i = su a (fun j => ratR.mul (Lp U R n κ κ' i (r + j)) (φ j)) := fun i => cz r a (Lp U R n κ κ' i) φ
  have e2 : su (r + a) (fun i => ratR.mul (Lm (r + a) (Lp U R n κ κ') (cj r (fun _ => ratR.zero) φ) i) (cj r (fun _ => ratR.zero) φ i)) = su a (fun i => ratR.mul (Lm a (fun i j => Lp U R n κ κ' (r + i) (r + j)) φ i) (φ i)) := by
    rw [cz r a (Lm (r + a) (Lp U R n κ κ') (cj r (fun _ => ratR.zero) φ)) φ]
    exact su_ext a _ _ (fun i _ => by
      rw [e1]
      rfl)
  rw [← e2, lp_e hs U R o n (r + a) κ κ' hN, ← sum hb]
  refine su_ext n _ _ (fun i hi => ?_)
  refine s_n (r + a) κ κ' hN _ _ (fun y hy => ?_)
  obtain ⟨v1, v2⟩ := hb.val i y hi hy
  unfold dd'
  rw [v1, v2]
  rfl

include hs o hN hb hp in
/-- **the Laplacian off the root has pivots** -/
theorem dl_ex : ∃ DL : PD a, Is a DL (fun φ => su a (fun i => ratR.mul (Lm a (fun i j => Lp U R n κ κ' (r + i) (r + j)) φ i) (φ i))) := by
  have one : ∀ m, Is m (dg ratR.one m) (fun f => su m (fun q => ratR.mul (f q) (f q))) := fun m => ⟨dg_ok _ (HomPos.pos_ge _ (ratO.le_refl _)) m, fun f => by
    rw [dg_s, PivFun.nr_tv]
    exact ratR.one_mul _⟩
  obtain ⟨E1, h1, _⟩ := GaugePiv.tri a (dg ratR.one a) _ (one a) p
  obtain ⟨E2, h2⟩ := PivSum.plus a b E1 _ h1 (dg ratR.one b) _ (one b) ratR.one o1 (cc U r a κ κ' t1 t2)
  refine ⟨E2, h2.1, fun φ => (h2.2 φ).trans ?_⟩
  show ratR.add (su a (fun q => ratR.mul (mf p φ q) (mf p φ q))) (ratR.mul ratR.one (su b (fun q => ratR.mul (su a (fun j => ratR.mul (cc U r a κ κ' t1 t2 q j) (φ j))) (su a (fun j => ratR.mul (cc U r a κ κ' t1 t2 q j) (φ j)))))) = su a (fun i => ratR.mul (Lm a (fun i j => Lp U R n κ κ' (r + i) (r + j)) φ i) (φ i))
  rw [lp_l hs U R o n r a b κ κ' hN σ t1 t2 hb φ, BoxPiv.su_spl, ratR.one_mul, ratR.add_comm]
  refine congr (congrArg ratR.add (su_ext b _ _ (fun j _ => ?_))) (su_ext a _ _ (fun i hi => ?_))
  · rw [dl_m U R o r a κ κ' hN t1 t2 φ (a + j)]
    rfl
  · rw [hp φ i hi]
    rfl

include o hN hb hp in
/-- the field of the new variables -/
theorem fl_g (f φ B : Nat → Q) (h1 : ∀ i, i < a → f i = φ i) (h2 : ∀ j, j < b → f (a + j) = B j) (i : Nat) (hi : i < n) (x : X) :
    fl κ' (fun i y => σ ((r + a) * i + y)) (mf (mt a p (cc U r a κ κ' t1 t2)) f) i x = gg U (Bf a κ' (fun i y => σ ((r + a) * i + y)) B) (Pf r κ' φ) i x := by
  obtain ⟨q1, q2⟩ := TreeNum.all a p (cc U r a κ κ' t1 t2) b (dd' U r κ κ' t1 t2) hp (fun φ j _ => dl_m U R o r a κ κ' hN t1 t2 φ (a + j)) f φ B h1 h2
  have hl := hb.lt i (κ' x) hi (hN.1 x)
  obtain ⟨v1, v2⟩ := hb.val i (κ' x) hi (hN.1 x)
  have d : dd' U r κ κ' t1 t2 φ (σ ((r + a) * i + κ' x)) = df U i (Pf r κ' φ) x := by
    unfold dd'
    rw [v1, v2, hN.2.1 x]
  show mf (mt a p (cc U r a κ κ' t1 t2)) f (σ ((r + a) * i + κ' x)) = ratR.add (cj a (fun _ => ratR.zero) B (σ ((r + a) * i + κ' x))) (df U i (Pf r κ' φ) x)
  rw [← d]
  generalize σ ((r + a) * i + κ' x) = l at hl
  cases Nat.lt_or_ge l a with
  | inl z =>
    have c : cj a (fun _ => ratR.zero) B l = ratR.zero := BoxPiv.pick_t _ _ z _
    rw [q1 l z, c]
    generalize dd' U r κ κ' t1 t2 φ l = w
    lib_ring
  | inr z =>
    obtain ⟨j, hj⟩ := ex_ad l a z
    subst hj
    have hj' : j < b := by
      cases Nat.lt_or_ge j b with
      | inl w => exact w
      | inr w => exact absurd hl (Nat.not_lt_of_ge (Nat.add_le_add_left w a))
    have c : cj a (fun _ => ratR.zero) B (a + j) = B j := (BoxPiv.pick_f _ _ (Nat.not_lt_of_ge (Nat.le_add_right a j)) _).trans (congrArg B (PivCat.sb_ad a j))
    rw [q2 j hj', c]

include o in
/-- the full form sees the values -/
theorem fc_e (μ : Q) (A B : Nat → X → Q) (hs : Sm s) (h : ∀ i, i < n → ∀ x, A i x = B i x) : Fc (s := s) U n μ A = Fc (s := s) U n μ B := by
  unfold Fc nm
  refine congr (congrArg ratR.add (su_ext n _ _ (fun i _ => su_ext n _ _ (fun j hj => hs.ex _ _ (fun x => ?_))))) (congrArg (ratR.mul μ) (su_ext n _ _ (fun i hi => hs.ex _ _ (fun x => by rw [h i hi x]))))
  have e : df U i (A j) x = df U i (B j) x := by
    unfold df
    rw [(o i).lT.ex _ _ (h j hj) x, h j hj x]
  rw [e]

/-- the number of ym/RootLow -/
def Kg (n : Nat) (μ : Q) : Q := ratR.mul RootLow.t2 (ratR.add ratR.one (ratR.mul RootLow.t2 (ratR.mul (ratR.mul (cN ratR n) (ratR.mul OpHodge.t2 OpHodge.t2)) (invQ μ))))

theorem kg_pos (n : Nat) (μ : Q) (hμ : Pos ratR ratO μ) : Pos ratR ratO (Kg n μ) := by
  have t0 : ratO.le ratR.zero RootLow.t2 := nn_add ratR ratO _ _ o1 o1
  have i := (SphPos.inv_pos _ hμ).1
  have z := ratO.mul_nonneg _ _ t0 (ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ (SU2CharExp.cN_nn ratR ratO o1 n) (ratO.mul_nonneg _ _ t0 t0)) i)
  refine HomPos.pos_mul _ _ (HomPos.pos_ge _ (of_cert ratR ratO _ _ _ o1 (by
    unfold RootLow.t2
    lib_ring))) (HomPos.pos_ge _ (of_cert ratR ratO _ _ _ z ?_))
  show ratR.add (ratR.add ratR.one (ratR.mul RootLow.t2 (ratR.mul (ratR.mul (cN ratR n) (ratR.mul RootLow.t2 RootLow.t2)) (invQ μ)))) (ratR.neg ratR.one) = _
  generalize ratR.mul RootLow.t2 (ratR.mul (ratR.mul (cN ratR n) (ratR.mul RootLow.t2 RootLow.t2)) (invQ μ)) = w
  lib_ring

theorem pc_nn (c : Q) (hc : Pos ratR ratO c) (r : Nat) : ratO.le ratR.zero (PivGau.pc c r) := by
  rw [← RootTop.dg_pd]
  exact pd_nn r _ (dg_ok _ hc r)
end

section
variable {X : Type} {s : (X → Q) → Q} (hs : Sm s) (U R : Nat → (X → Q) → X → Q) (o : ∀ i, Ob s s (U i) (R i) ratR.one) (cm : ∀ i j f x, U i (U j f) x = U j (U i f) x) (r a b : Nat)
  (κ : Nat → X) (κ' : X → Nat) (hN : Nm' s (r + a) κ κ') (σ t1 t2 : Nat → Nat) (hb : Nb 4 (r + a) (a + b) σ t1 t2) (hM : (r + a) * 4 = a + b)
  (p : Nat → Nat → Q) (hp : ∀ φ i, i < a → dd' U r κ κ' t1 t2 φ i = ratR.add (φ i) (su i (fun j => ratR.mul (p i j) (φ j))))

include hs o hN hb hM in
/-- the full form has pivots, four copies -/
theorem four (μ : Q) (DW : PD (r + a)) (hW : Is (r + a) DW (Ws U R 4 (r + a) κ κ' μ)) :
    ∃ D : PD (b + a), Is (b + a) D (fun A => Fc (s := s) U 4 μ (fl κ' (fun i y => σ ((r + a) * i + y)) A)) ∧
      pd (b + a) D = ratR.mul (ratR.mul (pd (r + a) DW) (pd (r + a) DW)) (ratR.mul (pd (r + a) DW) (pd (r + a) DW)) := by
  obtain ⟨E, e1, e2⟩ := PivCat.copies (r + a) DW _ hW 4
  have m1 : ∀ k, k < (r + a) * 4 → σ k < (r + a) * 4 := fun k hk => by
    obtain ⟨i, y, hi, hy, e⟩ := split_n (r + a) 4 k hk
    rw [e, hM]
    exact hb.lt i y hi hy
  have m2 : ∀ k l, k < (r + a) * 4 → l < (r + a) * 4 → σ k = σ l → k = l := fun k l hk hl h => by
    obtain ⟨i, y, hi, hy, e⟩ := split_n (r + a) 4 k hk
    obtain ⟨i', y', hi', hy', e'⟩ := split_n (r + a) 4 l hl
    rw [e, e'] at h ⊢
    obtain ⟨v1, v2⟩ := hb.val i y hi hy
    obtain ⟨w1, w2⟩ := hb.val i' y' hi' hy'
    rw [h] at v1 v2
    rw [← v1, ← v2, w1, w2]
  obtain ⟨E', f1, f2, f3⟩ := PivPer.all ((r + a) * 4) σ m1 m2 E e1.1
  obtain ⟨D, d1, d2⟩ := cast (hM.trans (Nat.add_comm a b)) E' (fun A => Fc (s := s) U 4 μ (fl κ' (fun i y => σ ((r + a) * i + y)) A)) ⟨f1, fun A => by
    refine (f2 A).trans ((e1.2 (fun i => A (σ i))).trans ((cp_su (r + a) DW _ hW (fun i => A (σ i)) 4).trans ?_))
    exact (fc_w hs U R o 4 (r + a) κ κ' hN μ (fun i y => σ ((r + a) * i + y)) A).symm⟩
  refine ⟨D, d1, ?_⟩
  rw [d2, f3, e2]
  show ratR.mul (pd (r + a) DW) (ratR.mul (pd (r + a) DW) (ratR.mul (pd (r + a) DW) (ratR.mul (pd (r + a) DW) ratR.one))) = _
  lib_ring

set_option maxHeartbeats 2000000 in
include hs o cm hN hb hM hp in
/-- **the lower bound for the box** -/
theorem low_box (μ : Q) (hμ : Pos ratR ratO μ) (DW : PD (r + a)) (hW : Is (r + a) DW (Ws U R 4 (r + a) κ κ' μ)) (DH : PD b)
    (hH : Is b DH (fun B => ratR.add (cB (s := s) U 4 (Bf a κ' (fun i y => σ ((r + a) * i + y)) B)) (ratR.mul μ (su 4 (fun i => nm (s := s) (Bf a κ' (fun i y => σ ((r + a) * i + y)) B i)))))) :
    ratO.le (ratR.mul (PivGau.pc (ratR.mul μ μ) r) (ratR.mul (pd (r + a) DW) (pd (r + a) DW))) (ratR.mul (PivGau.pc (Kg 4 μ) r) (pd b DH)) := by
  obtain ⟨D, hD, eD⟩ := four hs U R o r a b κ κ' hN σ t1 t2 hb hM μ DW hW
  obtain ⟨DL, hL⟩ := dl_ex hs U R o 4 r a b κ κ' hN σ t1 t2 hb p hp
  have ls : ∀ i j, i < a → j < a → Lp U R 4 κ κ' (r + i) (r + j) = Lp U R 4 κ κ' (r + j) (r + i) := fun i j hi hj => lp_s hs U R o 4 (r + a) κ κ' hN _ _ (Nat.add_lt_add_left hi r) (Nat.add_lt_add_left hj r)
  obtain ⟨DS, hS⟩ := PivSum.sg_ex a r (fun i j => Lp U R 4 κ κ' (r + i) (r + j)) (fun q i => Lp U R 4 κ κ' q (r + i)) ls DL hL μ hμ.1
  have t0 : ratO.le ratR.zero OpHodge.t2 := nn_add ratR ratO _ _ o1 o1
  have h1 := RootLow.low a b r (fun i j => Lp U R 4 κ κ' (r + i) (r + j)) ls DL hL (fun i j => Dm R 4 κ κ' (fun i y => σ ((r + a) * i + y)) (r + i) (a + j)) (fun q i => Lp U R 4 κ κ' q (r + i))
    (fun q j => Dm R 4 κ κ' (fun i y => σ ((r + a) * i + y)) q (a + j)) (fun B => cB (s := s) U 4 (Bf a κ' (fun i y => σ ((r + a) * i + y)) B)) (fun B => su 4 (fun i => nm (s := s) (Bf a κ' (fun i y => σ ((r + a) * i + y)) B i)))
    μ (invQ μ) (ratR.mul (cN ratR 4) (ratR.mul OpHodge.t2 OpHodge.t2)) hμ.1 (mul_invQ _ hμ.2) (SphPos.inv_pos _ hμ).1 (ratO.mul_nonneg _ _ (SU2CharExp.cN_nn ratR ratO o1 4) (ratO.mul_nonneg _ _ t0 t0))
    (fun B => ratO.mul_nonneg _ _ hf_nn (su_nn 4 _ (fun i _ => su_nn 4 _ (fun j _ => nm_nn (r + a) κ κ' hN _))))
    (fun q hq φ B => root_t hs U R o 4 r a b κ κ' hN (fun i y => σ ((r + a) * i + y)) hb.lt q hq φ B) DS hS DH hH D _ hD (mt a p (cc U r a κ κ' t1 t2))
    (fun f φ B u1 u2 => (fc_e U R o 4 μ _ _ hs (fun i hi x => fl_g U R o 4 r a b κ κ' hN σ t1 t2 hb p hp f φ B u1 u2 i hi x)).trans (form hs U R o cm 4 r a b κ κ' hN (fun i y => σ ((r + a) * i + y)) hb.lt μ φ B))
  have h2 := RootTop.site r a (Lp U R 4 κ κ') (lp_s hs U R o 4 (r + a) κ κ' hN) μ hμ (lp_nn hs U R o 4 (r + a) κ κ' hN) DW hW DS hS
  exact PivSum.peri (pd (b + a) D) (pd (r + a) DW) (pd a DS) (pd b DH) (PivGau.pc (Kg 4 μ) r) (PivGau.pc (ratR.mul μ μ) r) (pd_pos _ _ hW.1) (pc_nn _ (kg_pos 4 μ hμ) r) (pd_nn b DH hH.1)
    (pc_nn _ (HomPos.pos_mul _ _ hμ hμ) r) eD h1 h2
end

end GaugeLow
#print axioms GaugeLow.pd_pos
#print axioms GaugeLow.cast
#print axioms GaugeLow.ex_ad
#print axioms GaugeLow.hf_nn
#print axioms GaugeLow.split_n
#print axioms GaugeLow.idx
#print axioms GaugeLow.two
#print axioms GaugeLow.sum
#print axioms GaugeLow.dl_ln
#print axioms GaugeLow.dl_m
#print axioms GaugeLow.lp_l
#print axioms GaugeLow.dl_ex
#print axioms GaugeLow.fl_g
#print axioms GaugeLow.fc_e
#print axioms GaugeLow.kg_pos
#print axioms GaugeLow.pc_nn
#print axioms GaugeLow.four
#print axioms GaugeLow.low_box
