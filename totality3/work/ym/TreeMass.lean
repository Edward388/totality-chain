/-
  ym/TreeMass — T45, CL1-b3 (Band0, region of BandP, step 47m-15as): a field in the tree gauge is bounded by every field in its gauge class.
  Each site i < a has a parent of smaller number, or the parent is the root where φ = 0 (HYPOTHESIS hq on the matrix p of ym/TreeNum); v is the difference dφ on the tree.
    path     φ_i² ≤ (i + 1) Σ_{k ≤ i} v_k²
    poin     **Σ φ² ≤ a² Σ v²**
    mass     for the maps and the numbering of ym/GaugeLow, B = 0 on the tree: **Σ |B|² ≤ (2 + 8 n a²) Σ |B + dφ|²** for every φ
    masses   the hypothesis on the masses in ym/GaugeUp.up_box, if μ' (2 + 32 a²) ≤ μ
  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.GaugeUp

namespace TreeMass

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec (to_sub of_cert nn_add)
open YMChain (Pos)
open OrthSys OpHodge SiteForm LinkBox GaugeLow
open PivFun (su)
open ModeSum (su_ext su_add su_mul su_nn)
open BoxPiv (su_le su_spl)
open RootLow (cj o1)
open NumSys (Nm')
open SU2Char (cN)

theorem two_nn : ratO.le ratR.zero OpHodge.t2 := nn_add ratR ratO _ _ o1 o1

/-- one more step of the path -/
theorem one_step (m v f S : Q) (hm : Pos ratR ratO m) (h : ratO.le (ratR.mul f f) (ratR.mul m S)) :
    ratO.le (ratR.mul (ratR.add v f) (ratR.add v f)) (ratR.mul (ratR.add ratR.one m) (ratR.add (ratR.mul v v) S)) := by
  have d := to_sub ratR ratO _ _ h
  have q := B2Box.nn_cancel ratR ratO m (ratR.add (ratR.add (ratR.mul m (ratR.mul v v)) S) (ratR.neg (ratR.mul OpHodge.t2 (ratR.mul v f)))) hm (by
    have z := nn_add ratR ratO _ _ (TwistGap.sq0 ratR ratO (ratR.add (ratR.mul m v) (ratR.neg f))) d
    refine ratO.le_trans _ _ _ z (R2aAbs.leq ratR ratO _ _ ?_)
    unfold OpHodge.t2
    lib_ring)
  refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ q d) ?_
  unfold OpHodge.t2
  lib_ring

theorem su_mono (f : Nat → Q) (h : ∀ i, ratO.le ratR.zero (f i)) (m n : Nat) (l : m ≤ n) : ratO.le (su m f) (su n f) := by
  induction l with
  | refl => exact ratO.le_refl _
  | @step k _ ih =>
    refine ratO.le_trans _ _ _ ih (of_cert ratR ratO _ _ (f k) (h k) ?_)
    show ratR.add (ratR.add (f k) (su k f)) (ratR.neg (su k f)) = f k
    lib_ring

theorem su_c (c : Q) : ∀ n, su n (fun _ => c) = ratR.mul (cN ratR n) c
  | 0 => by
    show ratR.zero = ratR.mul ratR.zero c
    lib_ring
  | n + 1 => by
    show ratR.add c (su n (fun _ => c)) = ratR.mul (ratR.add ratR.one (cN ratR n)) c
    rw [su_c c n]
    lib_ring

section
variable (a : Nat) (p : Nat → Nat → Q) (hq : ∀ i, i < a → (∀ φ : Nat → Q, su i (fun j => ratR.mul (p i j) (φ j)) = ratR.zero) ∨ ∃ q, q < i ∧ ∀ φ : Nat → Q, su i (fun j => ratR.mul (p i j) (φ j)) = ratR.neg (φ q))
  (φ v : Nat → Q) (hv : ∀ i, i < a → v i = ratR.add (φ i) (su i (fun j => ratR.mul (p i j) (φ j))))

include hq hv in
theorem path : ∀ m i, i < m → i < a → ratO.le (ratR.mul (φ i) (φ i)) (ratR.mul (cN ratR (i + 1)) (su (i + 1) (fun k => ratR.mul (v k) (v k))))
  | 0, i, h, _ => absurd h (Nat.not_lt_zero i)
  | m + 1, i, h, ha => by
    have c0 := SU2CharExp.cN_nn ratR ratO o1 i
    have s0 := su_nn i (fun k => ratR.mul (v k) (v k)) (fun _ _ => TwistGap.sq0 ratR ratO _)
    have e := hv i ha
    show ratO.le _ (ratR.mul (ratR.add ratR.one (cN ratR i)) (ratR.add (ratR.mul (v i) (v i)) (su i (fun k => ratR.mul (v k) (v k)))))
    cases hq i ha with
    | inl z =>
      rw [z φ] at e
      have e' : φ i = v i := by
        rw [e]
        lib_ring
      rw [e']
      refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ s0 (ratO.mul_nonneg _ _ c0 (nn_add ratR ratO _ _ (TwistGap.sq0 ratR ratO (v i)) s0))) ?_
      generalize su i (fun k => ratR.mul (v k) (v k)) = x
      generalize cN ratR i = y
      lib_ring
    | inr z =>
      obtain ⟨q, q1, q2⟩ := z
      rw [q2 φ] at e
      have e' : φ i = ratR.add (v i) (φ q) := by
        rw [e]
        lib_ring
      rw [e']
      have ih := path m q (Nat.lt_of_lt_of_le q1 (Nat.le_of_lt_succ h)) (Nat.lt_trans q1 ha)
      have g1 := SU2CharExp.cN_mono ratR ratO o1 (q + 1) i q1
      have g2 := su_mono (fun k => ratR.mul (v k) (v k)) (fun _ => TwistGap.sq0 ratR ratO _) (q + 1) i q1
      refine one_step _ _ _ _ (ActLog.cN_pos i (Nat.lt_of_le_of_lt (Nat.zero_le q) q1)) (ratO.le_trans _ _ _ ih ?_)
      refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (ratO.mul_nonneg _ _ (to_sub ratR ratO _ _ g1) (su_nn (q + 1) (fun k => ratR.mul (v k) (v k)) (fun _ _ => TwistGap.sq0 ratR ratO _))) (ratO.mul_nonneg _ _ c0 (to_sub ratR ratO _ _ g2))) ?_
      generalize su i (fun k => ratR.mul (v k) (v k)) = x
      generalize su (q + 1) (fun k => ratR.mul (v k) (v k)) = x'
      generalize cN ratR i = y
      generalize cN ratR (q + 1) = y'
      lib_ring

include hq hv in
/-- **the tree bounds the function** -/
theorem poin : ratO.le (su a (fun i => ratR.mul (φ i) (φ i))) (ratR.mul (ratR.mul (cN ratR a) (cN ratR a)) (su a (fun k => ratR.mul (v k) (v k)))) := by
  have c0 := SU2CharExp.cN_nn ratR ratO o1 a
  have h : ∀ i, i < a → ratO.le (ratR.mul (φ i) (φ i)) (ratR.mul (cN ratR a) (su a (fun k => ratR.mul (v k) (v k)))) := fun i hi => by
    have g1 := SU2CharExp.cN_mono ratR ratO o1 (i + 1) a hi
    have g2 := su_mono (fun k => ratR.mul (v k) (v k)) (fun _ => TwistGap.sq0 ratR ratO _) (i + 1) a hi
    refine ratO.le_trans _ _ _ (path a p hq φ v hv a i hi hi) ?_
    refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (ratO.mul_nonneg _ _ (to_sub ratR ratO _ _ g1) (su_nn (i + 1) (fun k => ratR.mul (v k) (v k)) (fun _ _ => TwistGap.sq0 ratR ratO _))) (ratO.mul_nonneg _ _ c0 (to_sub ratR ratO _ _ g2))) ?_
    generalize su a (fun k => ratR.mul (v k) (v k)) = x
    generalize su (i + 1) (fun k => ratR.mul (v k) (v k)) = x'
    generalize cN ratR a = y
    generalize cN ratR (i + 1) = y'
    lib_ring
  refine ratO.le_trans _ _ _ (su_le a _ _ h) (R2aAbs.leq ratR ratO _ _ ?_)
  rw [su_c, ratR.mul_assoc]
end

section
variable {X : Type} {s : (X → Q) → Q} (hs : Sm s) (U R : Nat → (X → Q) → X → Q) (o : ∀ i, Ob s s (U i) (R i) ratR.one) (n r a b : Nat)
  (κ : Nat → X) (κ' : X → Nat) (hN : Nm' s (r + a) κ κ') (σ t1 t2 : Nat → Nat) (hb : Nb n (r + a) (a + b) σ t1 t2)
  (p : Nat → Nat → Q) (hp : ∀ φ i, i < a → dd' U r κ κ' t1 t2 φ i = ratR.add (φ i) (su i (fun j => ratR.mul (p i j) (φ j))))
  (hq : ∀ i, i < a → (∀ φ : Nat → Q, su i (fun j => ratR.mul (p i j) (φ j)) = ratR.zero) ∨ ∃ q, q < i ∧ ∀ φ : Nat → Q, su i (fun j => ratR.mul (p i j) (φ j)) = ratR.neg (φ q))

/-- the mass of a sum of two fields -/
theorem sq2 (x y : Q) : ratO.le (ratR.mul (ratR.add x y) (ratR.add x y)) (ratR.add (ratR.mul OpHodge.t2 (ratR.mul x x)) (ratR.mul OpHodge.t2 (ratR.mul y y))) := by
  refine of_cert ratR ratO _ _ _ (TwistGap.sq0 ratR ratO (ratR.add x (ratR.neg y))) ?_
  unfold OpHodge.t2
  lib_ring

include hs o hN in
/-- the length of a difference -/
theorem df_le (i : Nat) (f : X → Q) : ratO.le (nm (s := s) (df U i f)) (ratR.mul (ratR.mul OpHodge.t2 OpHodge.t2) (nm (s := s) f)) := by
  have u : nm (s := s) (U i f) = nm (s := s) f := (pars hs (o i) f).trans (ratR.one_mul _)
  have h : ratO.le (nm (s := s) (df U i f)) (ratR.add (ratR.mul OpHodge.t2 (nm (s := s) (U i f))) (ratR.mul OpHodge.t2 (nm (s := s) f))) := by
    unfold nm
    rw [← hs.ml, ← hs.ml, ← hs.ad, hN.2.2.2, hN.2.2.2]
    refine su_le _ _ _ (fun k _ => ?_)
    refine ratO.le_trans _ _ _ (sq2 (U i f (κ k)) (ratR.neg (f (κ k)))) (R2aAbs.leq ratR ratO _ _ ?_)
    generalize U i f (κ k) = x
    generalize f (κ k) = y
    lib_ring
  rw [u] at h
  refine ratO.le_trans _ _ _ h (R2aAbs.leq ratR ratO _ _ ?_)
  generalize nm (s := s) f = x
  unfold OpHodge.t2
  lib_ring

/-- 2 + 8 n a² -/
def Cm (n a : Nat) : Q := ratR.add OpHodge.t2 (ratR.mul OpHodge.t2 (ratR.mul (ratR.mul (cN ratR n) (ratR.mul OpHodge.t2 OpHodge.t2)) (ratR.mul (cN ratR a) (cN ratR a))))

set_option maxHeartbeats 1000000 in
include hs o hN hb hp hq in
/-- **the tree gauge is short** -/
theorem mass (φ B : Nat → Q) : ratO.le (su n (fun i => nm (s := s) (Bf a κ' (fun i y => σ ((r + a) * i + y)) B i)))
    (ratR.mul (Cm n a) (su n (fun i => nm (s := s) (gg U (Bf a κ' (fun i y => σ ((r + a) * i + y)) B) (Pf r κ' φ) i)))) := by
  have t0 := two_nn
  have cn := SU2CharExp.cN_nn ratR ratO o1 n
  have ca := SU2CharExp.cN_nn ratR ratO o1 a
  -- the three sums over the links
  have e1 : su n (fun i => nm (s := s) (Bf a κ' (fun i y => σ ((r + a) * i + y)) B i)) = su (a + b) (fun l => ratR.mul (cj a (fun _ => ratR.zero) B l) (cj a (fun _ => ratR.zero) B l)) := by
    rw [← sum hb]
    refine su_ext n _ _ (fun i _ => s_n (r + a) κ κ' hN _ _ (fun y hy => ?_))
    show ratR.mul (cj a (fun _ => ratR.zero) B (σ ((r + a) * i + κ' (κ y)))) (cj a (fun _ => ratR.zero) B (σ ((r + a) * i + κ' (κ y)))) = _
    rw [hN.2.2.1 y hy]
  have e2 : su n (fun i => nm (s := s) (gg U (Bf a κ' (fun i y => σ ((r + a) * i + y)) B) (Pf r κ' φ) i)) =
      su (a + b) (fun l => ratR.mul (ratR.add (cj a (fun _ => ratR.zero) B l) (dd' U r κ κ' t1 t2 φ l)) (ratR.add (cj a (fun _ => ratR.zero) B l) (dd' U r κ κ' t1 t2 φ l))) := by
    rw [← sum hb]
    refine su_ext n _ _ (fun i hi => s_n (r + a) κ κ' hN _ _ (fun y hy => ?_))
    obtain ⟨v1, v2⟩ := hb.val i y hi hy
    have d : dd' U r κ κ' t1 t2 φ (σ ((r + a) * i + y)) = df U i (Pf r κ' φ) (κ y) := by
      unfold dd'
      rw [v1, v2]
    rw [d]
    show ratR.mul (ratR.add (cj a (fun _ => ratR.zero) B (σ ((r + a) * i + κ' (κ y)))) (df U i (Pf r κ' φ) (κ y))) (ratR.add (cj a (fun _ => ratR.zero) B (σ ((r + a) * i + κ' (κ y)))) (df U i (Pf r κ' φ) (κ y))) = _
    rw [hN.2.2.1 y hy]
  have e3 : su n (fun i => nm (s := s) (df U i (Pf r κ' φ))) = su (a + b) (fun l => ratR.mul (dd' U r κ κ' t1 t2 φ l) (dd' U r κ κ' t1 t2 φ l)) := by
    rw [← sum hb]
    refine su_ext n _ _ (fun i hi => s_n (r + a) κ κ' hN _ _ (fun y hy => ?_))
    obtain ⟨v1, v2⟩ := hb.val i y hi hy
    unfold dd'
    rw [v1, v2]
  have e4 : nm (s := s) (Pf r κ' φ) = su a (fun i => ratR.mul (φ i) (φ i)) := by
    have h := s_n (r + a) κ κ' hN (fun x => ratR.mul (Pf r κ' φ x) (Pf r κ' φ x)) (fun i => ratR.mul (cj r (fun _ => ratR.zero) φ i) (cj r (fun _ => ratR.zero) φ i)) (fun i hi => by
      show ratR.mul (cj r (fun _ => ratR.zero) φ (κ' (κ i))) (cj r (fun _ => ratR.zero) φ (κ' (κ i))) = _
      rw [hN.2.2.1 i hi])
    refine h.trans ((RootTop.cz r a (cj r (fun _ => ratR.zero) φ) φ).trans (su_ext a _ _ (fun i _ => ?_)))
    have q : cj r (fun _ => ratR.zero) φ (r + i) = φ i := (BoxPiv.pick_f _ _ (Nat.not_lt_of_ge (Nat.le_add_right r i)) _).trans (congrArg φ (PivCat.sb_ad r i))
    rw [q]
  -- the tree
  have h1 := poin a p hq φ (fun i => ratR.add (cj a (fun _ => ratR.zero) B i) (dd' U r κ κ' t1 t2 φ i)) (fun i hi => by
    have c : cj a (fun _ => ratR.zero) B i = ratR.zero := BoxPiv.pick_t _ _ hi _
    show ratR.add (cj a (fun _ => ratR.zero) B i) (dd' U r κ κ' t1 t2 φ i) = _
    rw [c, hp φ i hi]
    generalize ratR.add (φ i) (su i (fun j => ratR.mul (p i j) (φ j))) = z
    lib_ring)
  have h2 := su_mono (fun l => ratR.mul (ratR.add (cj a (fun _ => ratR.zero) B l) (dd' U r κ κ' t1 t2 φ l)) (ratR.add (cj a (fun _ => ratR.zero) B l) (dd' U r κ κ' t1 t2 φ l))) (fun _ => TwistGap.sq0 ratR ratO _) a (a + b) (Nat.le_add_right a b)
  have h3 : ratO.le (su n (fun i => nm (s := s) (df U i (Pf r κ' φ)))) (ratR.mul (ratR.mul (cN ratR n) (ratR.mul OpHodge.t2 OpHodge.t2)) (nm (s := s) (Pf r κ' φ))) := by
    refine ratO.le_trans _ _ _ (su_le n _ _ (fun i _ => df_le hs U R o r a κ κ' hN i (Pf r κ' φ))) (R2aAbs.leq ratR ratO _ _ ?_)
    rw [su_c]
    exact (ratR.mul_assoc _ _ _).symm
  rw [e3, e4] at h3
  have h4 : ratO.le (su (a + b) (fun l => ratR.mul (cj a (fun _ => ratR.zero) B l) (cj a (fun _ => ratR.zero) B l)))
      (ratR.add (ratR.mul OpHodge.t2 (su (a + b) (fun l => ratR.mul (ratR.add (cj a (fun _ => ratR.zero) B l) (dd' U r κ κ' t1 t2 φ l)) (ratR.add (cj a (fun _ => ratR.zero) B l) (dd' U r κ κ' t1 t2 φ l)))))
        (ratR.mul OpHodge.t2 (su (a + b) (fun l => ratR.mul (dd' U r κ κ' t1 t2 φ l) (dd' U r κ κ' t1 t2 φ l))))) := by
    rw [← su_mul, ← su_mul, ← su_add]
    refine su_le _ _ _ (fun l _ => ?_)
    generalize cj a (fun _ => ratR.zero) B l = x
    generalize dd' U r κ κ' t1 t2 φ l = y
    have z := sq2 (ratR.add x y) (ratR.neg y)
    have w : ratR.add (ratR.add x y) (ratR.neg y) = x := by lib_ring
    have w' : ratR.mul (ratR.neg y) (ratR.neg y) = ratR.mul y y := by lib_ring
    rw [w, w'] at z
    exact z
  rw [e1, e2]
  generalize su (a + b) (fun l => ratR.mul (cj a (fun _ => ratR.zero) B l) (cj a (fun _ => ratR.zero) B l)) = nB at h4 ⊢
  generalize su (a + b) (fun l => ratR.mul (dd' U r κ κ' t1 t2 φ l) (dd' U r κ κ' t1 t2 φ l)) = nD at h3 h4
  generalize su (a + b) (fun l => ratR.mul (ratR.add (cj a (fun _ => ratR.zero) B l) (dd' U r κ κ' t1 t2 φ l)) (ratR.add (cj a (fun _ => ratR.zero) B l) (dd' U r κ κ' t1 t2 φ l))) = nA at h2 h4 ⊢
  generalize su a (fun i => ratR.mul (ratR.add (cj a (fun _ => ratR.zero) B i) (dd' U r κ κ' t1 t2 φ i)) (ratR.add (cj a (fun _ => ratR.zero) B i) (dd' U r κ κ' t1 t2 φ i))) = nT at h1 h2
  generalize su a (fun i => ratR.mul (φ i) (φ i)) = nP at h1 h3
  have g := ratO.mul_nonneg _ _ cn (ratO.mul_nonneg _ _ t0 t0)
  have k1 := ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ t0 (ratO.mul_nonneg _ _ g (ratO.mul_nonneg _ _ ca ca))) (to_sub ratR ratO _ _ h2)
  have k2 := ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ t0 g) (to_sub ratR ratO _ _ h1)
  have k3 := ratO.mul_nonneg _ _ t0 (to_sub ratR ratO _ _ h3)
  refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ h4) k3) (nn_add ratR ratO _ _ k2 k1)) ?_
  unfold Cm
  generalize cN ratR n = u
  generalize cN ratR a = w
  generalize OpHodge.t2 = t
  lib_ring

include hs o hN hb hp hq in
/-- **the hypothesis on the masses** -/
theorem masses (μ μ' : Q) (m0 : ratO.le ratR.zero μ') (h : ratO.le (ratR.mul μ' (Cm n a)) μ) (φ B : Nat → Q) :
    ratO.le (ratR.mul μ' (su n (fun i => nm (s := s) (Bf a κ' (fun i y => σ ((r + a) * i + y)) B i))))
      (ratR.mul μ (su n (fun i => nm (s := s) (gg U (Bf a κ' (fun i y => σ ((r + a) * i + y)) B) (Pf r κ' φ) i)))) := by
  have k := mass hs U R o n r a b κ κ' hN σ t1 t2 hb p hp hq φ B
  have z := su_nn n (fun i => nm (s := s) (gg U (Bf a κ' (fun i y => σ ((r + a) * i + y)) B) (Pf r κ' φ) i)) (fun i _ => nm_nn (r + a) κ κ' hN _)
  refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (ratO.mul_nonneg _ _ m0 (to_sub ratR ratO _ _ k)) (ratO.mul_nonneg _ _ (to_sub ratR ratO _ _ h) z)) ?_
  generalize su n (fun i => nm (s := s) (gg U (Bf a κ' (fun i y => σ ((r + a) * i + y)) B) (Pf r κ' φ) i)) = x
  generalize su n (fun i => nm (s := s) (Bf a κ' (fun i y => σ ((r + a) * i + y)) B i)) = y
  lib_ring
end

end TreeMass
#print axioms TreeMass.two_nn
#print axioms TreeMass.one_step
#print axioms TreeMass.su_mono
#print axioms TreeMass.su_c
#print axioms TreeMass.path
#print axioms TreeMass.poin
#print axioms TreeMass.sq2
#print axioms TreeMass.df_le
#print axioms TreeMass.mass
#print axioms TreeMass.masses
