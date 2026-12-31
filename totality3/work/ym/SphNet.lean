/-
  ym/SphNet — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 30b-2): finite nets of rational points on the unit sphere of
  quaternions, and polynomials on it.
    mono_lip, poly_lip, poly_bd   one Lipschitz constant and one bound for a polynomial at all points with coordinates between −1 and 1
    grid      finitely many rational numbers such that every x with |x| ≤ 1 is within δ of one of them
    sp        the point of the sphere with stereographic coordinates (a, b, c), seen from the pole ∓1
    net       **for every h > 0 finitely many rational unit quaternions such that every rational unit quaternion is within h of one of them**
  Lean 4 core only, no axioms.
-/
import ym.FarkasQ
import ym.TrBox

namespace SphNet

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing SphPos HomPos RadMom TrunProd
open SU2Char (cN)
open YMChain (Pos)
open BoxModes (li)

/-! ## polynomials on the cube -/

theorem mono_le (y : Nat → Q) (hy : ∀ v, ab ratR ratO (y v) ratR.one) : ∀ m : List Nat, ab ratR ratO (evMono y m) ratR.one
  | [] => ab_self _ one_nn
  | v :: m => by
    have t := TrunProd.ab_mul2 _ _ _ _ (hy v) (mono_le y hy m)
    rw [show ratR.mul ratR.one ratR.one = ratR.one by lib_ring] at t
    exact t

theorem mono_lip (y z : Nat → Q) (h : Q) (hy : ∀ v, ab ratR ratO (y v) ratR.one) (hz : ∀ v, ab ratR ratO (z v) ratR.one) (n : Nr y z h) :
    ∀ m : List Nat, ab ratR ratO (ratR.add (evMono z m) (ratR.neg (evMono y m))) (ratR.mul (cN ratR m.length) h)
  | [] => by
    show ab ratR ratO (ratR.add ratR.one (ratR.neg ratR.one)) (ratR.mul ratR.zero h)
    rw [show ratR.add ratR.one (ratR.neg ratR.one) = ratR.zero from by lib_ring, show ratR.mul ratR.zero h = ratR.zero from by lib_ring]
    exact ab_self _ (ratO.le_refl _)
  | v :: m => by
    have t := ab_add ratR ratO _ _ _ _ (TrunProd.ab_mul2 _ _ _ _ (hz v) (mono_lip y z h hy hz n m)) (TrunProd.ab_mul2 _ _ _ _ (n v) (mono_le y hy m))
    show ab ratR ratO (ratR.add (ratR.mul (z v) (evMono z m)) (ratR.neg (ratR.mul (y v) (evMono y m)))) (ratR.mul (ratR.add ratR.one (cN ratR m.length)) h)
    rw [show ratR.add (ratR.mul (z v) (evMono z m)) (ratR.neg (ratR.mul (y v) (evMono y m))) =
        ratR.add (ratR.mul (z v) (ratR.add (evMono z m) (ratR.neg (evMono y m)))) (ratR.mul (ratR.add (z v) (ratR.neg (y v))) (evMono y m)) by lib_ring,
      show ratR.mul (ratR.add ratR.one (cN ratR m.length)) h = ratR.add (ratR.mul ratR.one (ratR.mul (cN ratR m.length) h)) (ratR.mul h ratR.one) by lib_ring]
    exact t

/-- **one Lipschitz constant** -/
theorem poly_lip : ∀ F : MP, ∃ C, ratO.le ratR.zero C ∧ ∀ (y z : Nat → Q) (h : Q), (∀ v, ab ratR ratO (y v) ratR.one) → (∀ v, ab ratR ratO (z v) ratR.one) →
    Nr y z h → ab ratR ratO (ratR.add (evP z F) (ratR.neg (evP y F))) (ratR.mul C h)
  | [] => ⟨ratR.zero, ratO.le_refl _, fun y z h _ _ _ => by
      show ab ratR ratO (ratR.add ratR.zero (ratR.neg ratR.zero)) (ratR.mul ratR.zero h)
      rw [show ratR.add ratR.zero (ratR.neg ratR.zero) = ratR.zero from by lib_ring, show ratR.mul ratR.zero h = ratR.zero from by lib_ring]
      exact ab_self _ (ratO.le_refl _)⟩
  | (c, m) :: r => by
    obtain ⟨C, hC, k⟩ := poly_lip r
    obtain ⟨B, hB, b⟩ := ab_c ratR ratO c
    refine ⟨ratR.add (ratR.mul B (cN ratR m.length)) C, UVRec.nn_add ratR ratO _ _ (ratO.mul_nonneg _ _ hB (B2Box.cN_nn ratR ratO one_nn _)) hC, fun y z h hy hz n => ?_⟩
    have t := ab_add ratR ratO _ _ _ _ (b _ _ (mono_lip y z h hy hz n m)) (k y z h hy hz n)
    show ab ratR ratO (ratR.add (ratR.add (ratR.mul c (evMono z m)) (evP z r)) (ratR.neg (ratR.add (ratR.mul c (evMono y m)) (evP y r)))) _
    rw [show ratR.add (ratR.add (ratR.mul c (evMono z m)) (evP z r)) (ratR.neg (ratR.add (ratR.mul c (evMono y m)) (evP y r))) =
        ratR.add (ratR.mul c (ratR.add (evMono z m) (ratR.neg (evMono y m)))) (ratR.add (evP z r) (ratR.neg (evP y r))) by lib_ring,
      show ratR.mul (ratR.add (ratR.mul B (cN ratR m.length)) C) h = ratR.add (ratR.mul B (ratR.mul (cN ratR m.length) h)) (ratR.mul C h) by lib_ring]
    exact t

/-- **one bound** -/
theorem poly_bd : ∀ F : MP, ∃ C, ratO.le ratR.zero C ∧ ∀ y : Nat → Q, (∀ v, ab ratR ratO (y v) ratR.one) → ab ratR ratO (evP y F) C
  | [] => ⟨ratR.zero, ratO.le_refl _, fun _ _ => ab_self _ (ratO.le_refl _)⟩
  | (c, m) :: r => by
    obtain ⟨C, hC, k⟩ := poly_bd r
    obtain ⟨B, hB, b⟩ := ab_c ratR ratO c
    exact ⟨ratR.add (ratR.mul B ratR.one) C, UVRec.nn_add ratR ratO _ _ (ratO.mul_nonneg _ _ hB one_nn) hC, fun y hy =>
      ab_add ratR ratO _ _ _ _ (b _ _ (mono_le y hy m)) (k y hy)⟩

/-! ## coordinates of unit quaternions -/

theorem le_one (x r : Q) (hr : ratO.le ratR.zero r) (h : ratR.add (ratR.mul x x) r = ratR.one) : ab ratR ratO x ratR.one :=
  sq_ab x ratR.one one_nn (UVRec.of_cert ratR ratO _ _ _ hr (by
    refine Eq.trans (b := ratR.add ratR.one (ratR.neg (ratR.mul x x))) (by lib_ring) ?_
    rw [← h]
    lib_ring))

theorem pt_le (a b c d : Q) (h : n4 (pt4 a b c d) = ratR.one) : ∀ v, ab ratR ratO (pt4 a b c d v) ratR.one := by
  have e : ratR.add (ratR.add (ratR.mul a a) (ratR.mul b b)) (ratR.add (ratR.mul c c) (ratR.mul d d)) = ratR.one := h
  have n := fun x y z : Q => UVRec.nn_add ratR ratO _ _ (UVRec.nn_add ratR ratO _ _ (sq0 x) (sq0 y)) (sq0 z)
  intro v
  match v with
  | 0 => exact le_one a _ (n b c d) (Eq.trans (by lib_ring) e)
  | 1 => exact le_one b _ (n a c d) (Eq.trans (by lib_ring) e)
  | 2 => exact le_one c _ (n a b d) (Eq.trans (by lib_ring) e)
  | _ + 3 => exact le_one d _ (n a b c) (Eq.trans (by lib_ring) e)

/-- the first four coordinates -/
def up (ρ : Nat → Q) : Nat → Q := pt4 (ρ 0) (ρ 1) (ρ 2) (ρ 3)

theorem up_le (ρ : Nat → Q) (h : n4 ρ = ratR.one) : ∀ v, ab ratR ratO (up ρ v) ratR.one := pt_le _ _ _ _ h

/-! ## a grid on the interval -/

theorem grid0 (δ : Q) (hδ : ratO.le ratR.zero δ) : ∀ k : Nat, ∃ gs : List Q, ∀ x, ratO.le ratR.zero x → ratO.le x (ratR.mul (cN ratR k) δ) →
    ∃ g, g ∈ gs ∧ ab ratR ratO (ratR.add g (ratR.neg x)) δ
  | 0 => ⟨[ratR.zero], fun x h0 h1 => ⟨ratR.zero, List.Mem.head _, UVRec.of_cert ratR ratO _ _ _ (UVRec.nn_add ratR ratO _ _ hδ h0) (by lib_ring), by
      have h2 : ratO.le x (ratR.mul ratR.zero δ) := h1
      exact UVRec.of_cert ratR ratO _ _ _ (UVRec.nn_add ratR ratO _ _ hδ (UVRec.to_sub ratR ratO _ _ h2)) (by lib_ring)⟩⟩
  | k + 1 => by
    obtain ⟨gs, h⟩ := grid0 δ hδ k
    refine ⟨ratR.mul (cN ratR k) δ :: gs, fun x h0 h1 => ?_⟩
    cases ratO.le_total x (ratR.mul (cN ratR k) δ) with
    | inl a =>
      obtain ⟨g, hg, b⟩ := h x h0 a
      exact ⟨g, List.Mem.tail _ hg, b⟩
    | inr a =>
      have h2 : ratO.le x (ratR.mul (ratR.add ratR.one (cN ratR k)) δ) := h1
      exact ⟨_, List.Mem.head _, UVRec.of_cert ratR ratO _ _ _ (UVRec.nn_add ratR ratO _ _ hδ (UVRec.to_sub ratR ratO _ _ a)) (by lib_ring),
        UVRec.of_cert ratR ratO _ _ _ (UVRec.to_sub ratR ratO _ _ h2) (by lib_ring)⟩

theorem in_li {A B : Type} (f : A → List B) (a : A) (c : B) (hc : c ∈ f a) : ∀ m : List A, a ∈ m → c ∈ li f m
  | b :: m, h => by
    have l : ∀ p q : List B, c ∈ p → c ∈ p ++ q := fun p q hp => by
      induction hp with
      | head => exact List.Mem.head _
      | tail _ _ ih => exact List.Mem.tail _ ih
    have r : ∀ p q : List B, c ∈ q → c ∈ p ++ q := fun p q hq => by
      induction p with
      | nil => exact hq
      | cons _ _ ih => exact List.Mem.tail _ ih
    cases h with
    | head => exact l _ _ hc
    | tail _ k => exact r _ _ (in_li f a c hc m k)

/-- **a grid on [−1, 1]** -/
theorem grid (δ : Q) (hδ : Pos ratR ratO δ) : ∃ gs : List Q, ∀ x, ab ratR ratO x ratR.one → ∃ g, g ∈ gs ∧ ab ratR ratO (ratR.add g (ratR.neg x)) δ := by
  obtain ⟨n, hn⟩ := UpperRat.harchQ δ (ratR.add ratR.one ratR.one) hδ.1 hδ.2
  have hn' : ratO.le (ratR.add ratR.one ratR.one) (ratR.mul (cN ratR n) δ) := (ratO.le_total (ratR.add ratR.one ratR.one) (ratR.mul (cN ratR n) δ)).elim id (fun a => absurd a hn)
  obtain ⟨gs, h⟩ := grid0 δ hδ.1 n
  refine ⟨li (fun g => [ratR.add g (ratR.neg ratR.one)]) gs, fun x hx => ?_⟩
  obtain ⟨g, hg, b⟩ := h (ratR.add x ratR.one) (UVRec.of_cert ratR ratO _ _ _ (UVRec.to_sub ratR ratO _ _ hx.2) (by lib_ring))
    (ratO.le_trans _ _ _ (UVRec.of_cert ratR ratO _ _ _ (UVRec.to_sub ratR ratO _ _ hx.1) (by lib_ring)) hn')
  refine ⟨_, in_li _ g _ (List.Mem.head _) gs hg, ?_⟩
  rw [show ratR.add (ratR.add g (ratR.neg ratR.one)) (ratR.neg x) = ratR.add g (ratR.neg (ratR.add x ratR.one)) by lib_ring]
  exact b

/-! ## stereographic coordinates -/

def ql (a b c : Q) : Q := (ratR.add ratR.one (ratR.add (ratR.add (ratR.mul a a) (ratR.mul b b)) (ratR.mul c c)))

theorem ql_ge (a b c : Q) : ratO.le ratR.one (ql a b c) :=
  UVRec.of_cert ratR ratO _ _ _ (UVRec.nn_add ratR ratO _ _ (UVRec.nn_add ratR ratO _ _ (sq0 a) (sq0 b)) (sq0 c)) (by
    unfold ql
    lib_ring)

theorem one_pos : Pos ratR ratO ratR.one := ⟨one_nn, HaarGenS.one_ne⟩

theorem ql_pos (a b c : Q) : Pos ratR ratO (ql a b c) := HomPos.pos_ge _ (ql_ge a b c)

theorem ql_inv (a b c : Q) : ratR.mul (ql a b c) (invQ (ql a b c)) = ratR.one := mul_invQ _ (ql_pos a b c).2

theorem w_le (a b c : Q) : ratO.le (invQ (ql a b c)) ratR.one := by
  have i := ql_inv a b c
  have t := ratO.mul_nonneg _ _ (inv_pos _ (ql_pos a b c)).1 (UVRec.to_sub ratR ratO _ _ (ql_ge a b c))
  refine UVRec.of_cert ratR ratO _ _ _ t ?_
  generalize invQ (ql a b c) = w at i ⊢
  generalize ql a b c = q at i ⊢
  exact Eq.trans (b := ratR.add (ratR.mul q w) (ratR.neg w)) (by rw [i]) (by lib_ring)

/-- the point with the coordinates a, b, c -/
def sp (ε a b c : Q) : Nat → Q := pt4 (ratR.mul ε (ratR.add (ratR.mul (ratR.add ratR.one ratR.one) (invQ (ql a b c))) (ratR.neg ratR.one)))
  (ratR.mul (ratR.add ratR.one ratR.one) (ratR.mul a (invQ (ql a b c)))) (ratR.mul (ratR.add ratR.one ratR.one) (ratR.mul b (invQ (ql a b c)))) (ratR.mul (ratR.add ratR.one ratR.one) (ratR.mul c (invQ (ql a b c))))

theorem sp_unit (ε a b c : Q) (hε : ratR.mul ε ε = ratR.one) : n4 (sp ε a b c) = ratR.one := by
  have i : ratR.mul (ratR.add ratR.one (ratR.add (ratR.add (ratR.mul a a) (ratR.mul b b)) (ratR.mul c c))) (invQ (ql a b c)) = ratR.one := ql_inv a b c
  show ratR.add (ratR.add (ratR.mul (ratR.mul ε (ratR.add (ratR.mul (ratR.add ratR.one ratR.one) (invQ (ql a b c))) (ratR.neg ratR.one))) (ratR.mul ε (ratR.add (ratR.mul (ratR.add ratR.one ratR.one) (invQ (ql a b c))) (ratR.neg ratR.one))))
    (ratR.mul (ratR.mul (ratR.add ratR.one ratR.one) (ratR.mul a (invQ (ql a b c)))) (ratR.mul (ratR.add ratR.one ratR.one) (ratR.mul a (invQ (ql a b c))))))
    (ratR.add (ratR.mul (ratR.mul (ratR.add ratR.one ratR.one) (ratR.mul b (invQ (ql a b c)))) (ratR.mul (ratR.add ratR.one ratR.one) (ratR.mul b (invQ (ql a b c)))))
    (ratR.mul (ratR.mul (ratR.add ratR.one ratR.one) (ratR.mul c (invQ (ql a b c)))) (ratR.mul (ratR.add ratR.one ratR.one) (ratR.mul c (invQ (ql a b c)))))) = _
  generalize invQ (ql a b c) = w at i ⊢
  refine Eq.trans (b := ratR.add (ratR.mul (ratR.mul ε ε) (ratR.mul (ratR.add (ratR.mul (ratR.add ratR.one ratR.one) w) (ratR.neg ratR.one)) (ratR.add (ratR.mul (ratR.add ratR.one ratR.one) w) (ratR.neg ratR.one))))
    (ratR.add (ratR.mul (ratR.mul (ratR.mul (ratR.add ratR.one ratR.one) (ratR.add ratR.one ratR.one)) w) (ratR.mul (ratR.add ratR.one (ratR.add (ratR.add (ratR.mul a a) (ratR.mul b b)) (ratR.mul c c))) w)) (ratR.neg (ratR.mul (ratR.mul (ratR.add ratR.one ratR.one) (ratR.add ratR.one ratR.one)) (ratR.mul w w))))) (by lib_ring) ?_
  rw [i, hε]
  lib_ring

theorem sq_di (u v δ : Q) (hu : ab ratR ratO u ratR.one) (h : ab ratR ratO (ratR.add v (ratR.neg u)) δ) (h1 : ratO.le δ ratR.one) :
    ab ratR ratO (ratR.add (ratR.mul u u) (ratR.neg (ratR.mul v v))) (ratR.mul δ (ratR.add (ratR.add ratR.one ratR.one) ratR.one)) := by
  have t := TrunProd.ab_mul2 _ _ _ _ (TrBox.ab_neg _ _ h) (ab_add ratR ratO _ _ _ _ (ab_add ratR ratO _ _ _ _ hu hu) (ab_le ratR ratO _ _ _ h h1))
  rw [show ratR.add (ratR.mul u u) (ratR.neg (ratR.mul v v)) = ratR.mul (ratR.neg (ratR.add v (ratR.neg u))) (ratR.add (ratR.add u u) (ratR.add v (ratR.neg u))) by lib_ring]
  exact t

/-- **stereographic coordinates are close ⇒ the points are close** -/
theorem st_near (a b c x y z T w δ : Q) (ha : ab ratR ratO a ratR.one) (hb : ab ratR ratO b ratR.one) (hc : ab ratR ratO c ratR.one)
    (hx : ab ratR ratO (ratR.add x (ratR.neg a)) δ) (hy : ab ratR ratO (ratR.add y (ratR.neg b)) δ) (hz : ab ratR ratO (ratR.add z (ratR.neg c)) δ)
    (h1 : ratO.le δ ratR.one) (T0 : ratO.le ratR.zero T) (T2 : ratO.le T (ratR.add ratR.one ratR.one)) (w0 : ratO.le ratR.zero w) (w1 : ratO.le w ratR.one)
    (hT : ratR.mul (ratR.add ratR.one (ratR.add (ratR.add (ratR.mul a a) (ratR.mul b b)) (ratR.mul c c))) T = (ratR.add ratR.one ratR.one)) (hw : ratR.mul (ratR.add ratR.one (ratR.add (ratR.add (ratR.mul x x) (ratR.mul y y)) (ratR.mul z z))) w = ratR.one) :
    ab ratR ratO (ratR.add (ratR.mul (ratR.add ratR.one ratR.one) w) (ratR.neg T)) (ratR.mul (ratR.mul ratR.one (ratR.add ratR.one ratR.one)) (ratR.add (ratR.add (ratR.mul δ (ratR.add (ratR.add ratR.one ratR.one) ratR.one)) (ratR.mul δ (ratR.add (ratR.add ratR.one ratR.one) ratR.one))) (ratR.mul δ (ratR.add (ratR.add ratR.one ratR.one) ratR.one)))) ∧
    ∀ u v, ab ratR ratO u ratR.one → ab ratR ratO (ratR.add v (ratR.neg u)) δ →
      ab ratR ratO (ratR.add (ratR.mul (ratR.add ratR.one ratR.one) (ratR.mul v w)) (ratR.neg (ratR.mul u T))) (ratR.mul (cN ratR 20) δ) := by
  have k : ab ratR ratO (ratR.add (ratR.mul (ratR.add ratR.one ratR.one) w) (ratR.neg T)) (ratR.mul (ratR.mul ratR.one (ratR.add ratR.one ratR.one)) (ratR.add (ratR.add (ratR.mul δ (ratR.add (ratR.add ratR.one ratR.one) ratR.one)) (ratR.mul δ (ratR.add (ratR.add ratR.one ratR.one) ratR.one))) (ratR.mul δ (ratR.add (ratR.add ratR.one ratR.one) ratR.one)))) := by
    have t := TrunProd.ab_mul2 _ _ _ _ (TrunProd.ab_mul2 _ _ _ _ (ab_le ratR ratO _ _ _ (ab_self w w0) w1) (ab_le ratR ratO _ _ _ (ab_self T T0) T2))
      (ab_add ratR ratO _ _ _ _ (ab_add ratR ratO _ _ _ _ (sq_di a x δ ha hx h1) (sq_di b y δ hb hy h1)) (sq_di c z δ hc hz h1))
    rw [show ratR.add (ratR.mul (ratR.add ratR.one ratR.one) w) (ratR.neg T) = ratR.mul (ratR.mul w T) (ratR.add (ratR.add (ratR.add (ratR.mul a a) (ratR.neg (ratR.mul x x))) (ratR.add (ratR.mul b b) (ratR.neg (ratR.mul y y)))) (ratR.add (ratR.mul c c) (ratR.neg (ratR.mul z z)))) by
      refine Eq.trans (b := ratR.add (ratR.mul (ratR.mul (ratR.add ratR.one (ratR.add (ratR.add (ratR.mul a a) (ratR.mul b b)) (ratR.mul c c))) T) w) (ratR.neg (ratR.mul T (ratR.mul (ratR.add ratR.one (ratR.add (ratR.add (ratR.mul x x) (ratR.mul y y)) (ratR.mul z z))) w)))) ?_ (by lib_ring)
      rw [hT, hw]
      lib_ring]
    exact t
  refine ⟨k, fun u v hu hv => ?_⟩
  have t := ab_add ratR ratO _ _ _ _ (TrunProd.ab_mul2 _ _ _ _ (ab_add ratR ratO _ _ _ _ hv hv) (ab_le ratR ratO _ _ _ (ab_self w w0) w1)) (TrunProd.ab_mul2 _ _ _ _ hu k)
  rw [show ratR.add (ratR.mul (ratR.add ratR.one ratR.one) (ratR.mul v w)) (ratR.neg (ratR.mul u T)) =
      ratR.add (ratR.mul (ratR.add (ratR.add v (ratR.neg u)) (ratR.add v (ratR.neg u))) w) (ratR.mul u (ratR.add (ratR.mul (ratR.add ratR.one ratR.one) w) (ratR.neg T))) by lib_ring]
  refine ab_le ratR ratO _ _ _ t (R2aAbs.leq ratR ratO _ _ ?_)
  show _ = ratR.mul (ratR.add ratR.one (ratR.add ratR.one (ratR.add ratR.one (ratR.add ratR.one (ratR.add ratR.one (ratR.add ratR.one (ratR.add ratR.one (ratR.add ratR.one (ratR.add ratR.one (ratR.add ratR.one (ratR.add ratR.one (ratR.add ratR.one (ratR.add ratR.one (ratR.add ratR.one (ratR.add ratR.one (ratR.add ratR.one (ratR.add ratR.one (ratR.add ratR.one (ratR.add ratR.one (ratR.add ratR.one ratR.zero)))))))))))))))))))) δ
  lib_ring

/-- the point of the grid close to a unit quaternion ρ with ε ρ_0 ≥ 0 -/
theorem sp_near (ρ : Nat → Q) (hρ : n4 ρ = ratR.one) (ε δ : Q) (hε : ratR.mul ε ε = ratR.one) (ea : ab ratR ratO ε ratR.one) (h0 : ratO.le ratR.zero (ratR.mul ε (ρ 0))) (h1 : ratO.le δ ratR.one)
    (d0 : ratO.le ratR.zero δ) (gs : List Q) (hg : ∀ x, ab ratR ratO x ratR.one → ∃ g, g ∈ gs ∧ ab ratR ratO (ratR.add g (ratR.neg x)) δ) :
    ∃ a b c, a ∈ gs ∧ b ∈ gs ∧ c ∈ gs ∧ Nr (up ρ) (sp ε a b c) (ratR.mul (cN ratR 20) δ) := by
  have hT : ratO.le ratR.one (ratR.add ratR.one (ratR.mul ε (ρ 0))) := UVRec.of_cert ratR ratO _ _ _ h0 (by lib_ring)
  have pT := HomPos.pos_ge _ hT
  have pe := inv_pos _ pT
  have ie : ratR.mul (ratR.add ratR.one (ratR.mul ε (ρ 0))) (invQ (ratR.add ratR.one (ratR.mul ε (ρ 0)))) = ratR.one := mul_invQ _ pT.2
  generalize invQ (ratR.add ratR.one (ratR.mul ε (ρ 0))) = e at pe ie
  have e1 : ratO.le e ratR.one := UVRec.of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ pe.1 h0)
    (Eq.trans (b := ratR.add (ratR.mul (ratR.add ratR.one (ratR.mul ε (ρ 0))) e) (ratR.neg e)) (by rw [ie]) (by lib_ring))
  have co : ∀ v, ab ratR ratO (ratR.mul (up ρ v) e) ratR.one := fun v => by
    have t := TrunProd.ab_mul2 _ _ _ _ (up_le ρ hρ v) (ab_le ratR ratO _ _ _ (ab_self e pe.1) e1)
    rw [show ratR.mul ratR.one ratR.one = ratR.one by lib_ring] at t
    exact t
  have T2 : ratO.le (ratR.add ratR.one (ratR.mul ε (ρ 0))) (ratR.add ratR.one ratR.one) := by
    have t := TrunProd.ab_mul2 _ _ _ _ ea (up_le ρ hρ 0)
    have t1 : ratO.le (ratR.mul ε (ρ 0)) (ratR.mul ratR.one ratR.one) := t.1
    exact UVRec.of_cert ratR ratO _ _ _ (UVRec.to_sub ratR ratO _ _ t1) (by lib_ring)
  have c1 : ab ratR ratO (ratR.mul (ρ 1) e) ratR.one := co 1
  have c2 : ab ratR ratO (ratR.mul (ρ 2) e) ratR.one := co 2
  have c3 : ab ratR ratO (ratR.mul (ρ 3) e) ratR.one := co 3
  obtain ⟨a, a1, a2⟩ := hg _ c1
  obtain ⟨b, b1, b2⟩ := hg _ c2
  obtain ⟨c, d1, d2⟩ := hg _ c3
  have hu : ratR.add (ratR.add (ratR.mul (ρ 0) (ρ 0)) (ratR.mul (ρ 1) (ρ 1))) (ratR.add (ratR.mul (ρ 2) (ρ 2)) (ratR.mul (ρ 3) (ρ 3))) = ratR.one := hρ
  have hq : ratR.mul (ratR.add ratR.one (ratR.add (ratR.add (ratR.mul (ratR.mul (ρ 1) e) (ratR.mul (ρ 1) e)) (ratR.mul (ratR.mul (ρ 2) e) (ratR.mul (ρ 2) e))) (ratR.mul (ratR.mul (ρ 3) e) (ratR.mul (ρ 3) e)))) (ratR.add ratR.one (ratR.mul ε (ρ 0))) = (ratR.add ratR.one ratR.one) := by
    -- (1 + s e²) T = T + s e (e T), s = 1 − (ε ρ_0)² = (1 − ε ρ_0) T
    refine Eq.trans (b := ratR.add (ratR.add ratR.one (ratR.mul ε (ρ 0))) (ratR.mul (ratR.mul (ratR.add (ratR.add (ratR.add (ratR.mul (ρ 0) (ρ 0)) (ratR.mul (ρ 1) (ρ 1))) (ratR.add (ratR.mul (ρ 2) (ρ 2)) (ratR.mul (ρ 3) (ρ 3)))) (ratR.neg (ratR.mul (ρ 0) (ρ 0)))) e)
      (ratR.mul (ratR.add ratR.one (ratR.mul ε (ρ 0))) e))) (by lib_ring) ?_
    rw [hu, ie]
    refine Eq.trans (b := ratR.add (ratR.add ratR.one (ratR.mul ε (ρ 0))) (ratR.add (ratR.mul (ratR.add ratR.one (ratR.neg (ratR.mul ε (ρ 0)))) (ratR.mul (ratR.add ratR.one (ratR.mul ε (ρ 0))) e)) (ratR.mul (ratR.mul (ratR.add (ratR.mul ε ε) (ratR.neg ratR.one)) (ratR.mul (ρ 0) (ρ 0))) e))) (by lib_ring) ?_
    rw [ie, hε]
    lib_ring
  obtain ⟨k1, k2⟩ := st_near _ _ _ a b c _ _ δ c1 c2 c3 a2 b2 d2 h1 pT.1 T2 (inv_pos _ (ql_pos a b c)).1 (w_le a b c) hq (ql_inv a b c)
  have fin : ∀ (r g : Q), ab ratR ratO (ratR.mul r e) ratR.one → ab ratR ratO (ratR.add g (ratR.neg (ratR.mul r e))) δ →
      ab ratR ratO (ratR.add (ratR.mul (ratR.add ratR.one ratR.one) (ratR.mul g (invQ (ql a b c)))) (ratR.neg r)) (ratR.mul (cN ratR 20) δ) := fun r g h h' => by
    have t := k2 _ g h h'
    rw [show ratR.mul (ratR.mul r e) (ratR.add ratR.one (ratR.mul ε (ρ 0))) = ratR.mul r (ratR.mul (ratR.add ratR.one (ratR.mul ε (ρ 0))) e) by lib_ring, ie,
      show ratR.mul r ratR.one = r by lib_ring] at t
    exact t
  refine ⟨a, b, c, a1, b1, d1, fun v => ?_⟩
  match v with
  | 0 =>
    show ab ratR ratO (ratR.add (ratR.mul ε (ratR.add (ratR.mul (ratR.add ratR.one ratR.one) (invQ (ql a b c))) (ratR.neg ratR.one))) (ratR.neg (ρ 0))) _
    have t := TrunProd.ab_mul2 _ _ _ _ ea k1
    generalize invQ (ql a b c) = w at t ⊢
    rw [show ratR.add (ratR.mul ε (ratR.add (ratR.mul (ratR.add ratR.one ratR.one) w) (ratR.neg ratR.one))) (ratR.neg (ρ 0)) = ratR.mul ε (ratR.add (ratR.mul (ratR.add ratR.one ratR.one) w) (ratR.neg (ratR.add ratR.one (ratR.mul ε (ρ 0))))) by
      refine Eq.trans (b := ratR.add (ratR.mul ε (ratR.add (ratR.mul (ratR.add ratR.one ratR.one) w) (ratR.neg ratR.one))) (ratR.neg (ratR.mul (ratR.mul ε ε) (ρ 0)))) ?_ (by lib_ring)
      rw [hε]
      lib_ring]
    refine ab_le ratR ratO _ _ _ t (UVRec.of_cert ratR ratO _ _ _ (UVRec.nn_add ratR ratO _ _ d0 d0) ?_)
    show ratR.add (ratR.mul (ratR.add ratR.one (ratR.add ratR.one (ratR.add ratR.one (ratR.add ratR.one (ratR.add ratR.one (ratR.add ratR.one (ratR.add ratR.one (ratR.add ratR.one (ratR.add ratR.one (ratR.add ratR.one (ratR.add ratR.one (ratR.add ratR.one (ratR.add ratR.one (ratR.add ratR.one (ratR.add ratR.one (ratR.add ratR.one (ratR.add ratR.one (ratR.add ratR.one (ratR.add ratR.one (ratR.add ratR.one ratR.zero)))))))))))))))))))) δ) _ = _
    lib_ring
  | 1 => exact fin (ρ 1) a c1 a2
  | 2 => exact fin (ρ 2) b c2 b2
  | _ + 3 => exact fin (ρ 3) c c3 d2

/-- **finite nets of rational unit quaternions** -/
theorem net (h : Q) (hh : Pos ratR ratO h) : ∃ l : List (Nat → Q), (∀ σ, σ ∈ l → n4 σ = ratR.one ∧ ∀ v, ab ratR ratO (σ v) ratR.one) ∧
    ∀ ρ, n4 ρ = ratR.one → ∃ σ, σ ∈ l ∧ Nr (up ρ) σ h := by
  have p20 := ActLog.cN_pos 20 (Nat.succ_pos 19)
  obtain ⟨δ, hδ, δ1, δ2⟩ := qmin _ _ (pos_mul _ _ hh (inv_pos _ p20)) one_pos
  obtain ⟨gs, hg⟩ := grid δ hδ
  have hh' : ratO.le (ratR.mul (cN ratR 20) δ) h := by
    have i : ratR.mul (cN ratR 20) (invQ (cN ratR 20)) = ratR.one := mul_invQ _ p20.2
    have t := ratO.mul_nonneg _ _ p20.1 (UVRec.to_sub ratR ratO _ _ δ1)
    refine UVRec.of_cert ratR ratO _ _ _ t ?_
    generalize invQ (cN ratR 20) = j at i ⊢
    generalize cN ratR 20 = m at i ⊢
    refine Eq.trans (b := ratR.add (ratR.mul h (ratR.mul m j)) (ratR.neg (ratR.mul m δ))) ?_ (by lib_ring)
    rw [i]
    lib_ring
  have s1 : ratR.mul ratR.one ratR.one = ratR.one := by lib_ring
  have s2 : ratR.mul (ratR.neg ratR.one) (ratR.neg ratR.one) = ratR.one := by lib_ring
  refine ⟨li (fun ε => li (fun a => li (fun b => li (fun c => [sp ε a b c]) gs) gs) gs) [ratR.one, ratR.neg ratR.one], fun σ hσ => ?_, fun ρ hρ => ?_⟩
  · obtain ⟨ε, h1, hσ⟩ := CubLink.li_mem _ _ _ hσ
    obtain ⟨a, _, hσ⟩ := CubLink.li_mem _ _ _ hσ
    obtain ⟨b, _, hσ⟩ := CubLink.li_mem _ _ _ hσ
    obtain ⟨c, _, hσ⟩ := CubLink.li_mem _ _ _ hσ
    have he : ratR.mul ε ε = ratR.one := by
      cases h1 with
      | head => exact s1
      | tail _ h1 =>
        cases h1 with
        | head => exact s2
        | tail _ h1 => exact nomatch h1
    cases hσ with
    | head => exact ⟨sp_unit ε a b c he, pt_le _ _ _ _ (sp_unit ε a b c he)⟩
    | tail _ k => exact nomatch k
  · have go : ∀ ε, ε ∈ [ratR.one, ratR.neg ratR.one] → ratR.mul ε ε = ratR.one → ab ratR ratO ε ratR.one → ratO.le ratR.zero (ratR.mul ε (ρ 0)) →
        ∃ σ, σ ∈ li (fun ε => li (fun a => li (fun b => li (fun c => [sp ε a b c]) gs) gs) gs) [ratR.one, ratR.neg ratR.one] ∧ Nr (up ρ) σ h := fun ε m he ea h0 => by
      obtain ⟨a, b, c, ha, hb, hc, n⟩ := sp_near ρ hρ ε δ he ea h0 δ2 hδ.1 gs hg
      exact ⟨sp ε a b c, in_li _ ε _ (in_li _ a _ (in_li _ b _ (in_li _ c _ (List.Mem.head _) gs hc) gs hb) gs ha) _ m, fun v => ab_le ratR ratO _ _ _ (n v) hh'⟩
    cases ratO.le_total ratR.zero (ρ 0) with
    | inl p => exact go ratR.one (List.Mem.head _) s1 (ab_self _ one_nn) (ratO.le_trans _ _ _ p (R2aAbs.leq ratR ratO _ _ (by lib_ring)))
    | inr p => exact go (ratR.neg ratR.one) (List.Mem.tail _ (List.Mem.head _)) s2 (TrBox.ab_neg _ _ (ab_self _ one_nn)) (UVRec.of_cert ratR ratO _ _ _ (UVRec.to_sub ratR ratO _ _ p) (by lib_ring))

end SphNet

#print axioms SphNet.mono_lip
#print axioms SphNet.poly_lip
#print axioms SphNet.poly_bd
#print axioms SphNet.pt_le
#print axioms SphNet.grid0
#print axioms SphNet.in_li
#print axioms SphNet.grid
#print axioms SphNet.ql_inv
#print axioms SphNet.w_le
#print axioms SphNet.sp_unit
#print axioms SphNet.sq_di
#print axioms SphNet.st_near
#print axioms SphNet.sp_near
#print axioms SphNet.net
