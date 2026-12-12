/-
  ym/FlowBridge — T45, G74c (part 1): the truncated Migdal–Kadanoff map of the TM covers (ProjMK.Wm, truncation
  L + 1) and the full-length map of the v-good flow (FlowStep.mk) agree: for X of length M + 2 and
  L + 1 = 4M + 5 + p,
      Wm L X = padZ (FlowStep.mk X M) p        (padZ = append p zeros).
  Zero padding changes neither weighted sums (dot), Clebsch–Gordan products (cgc), nor decimation beyond the
  padded zeros. Lean 4 core only, no axioms.
-/
import ym.ProjMK
import ym.FlowStep
import ym.ConeBound
import ym.FlowRatio
import ym.HeatL1All
import ym.FlowIter
import ym.SU2Strong4D
import ym.TuranCoef

namespace FlowBridge

open YMChain LinkIntegral SU2Char MigdalCone Projective HeatPair

variable {R : Type} (K : DetChain.CRing R) (O : ORing K) (F : OField.OF K O)

/-- append p zeros -/
def padZ (a : List R) : Nat → List R
  | 0 => a
  | p + 1 => padZ a p ++ [K.zero]

theorem dot_snoc0 (f : Nat → R) : ∀ (m : Nat) (a : List R), dot K m (a ++ [K.zero]) f = dot K m a f
  | m, [] => by show K.add (K.mul K.zero (f m)) K.zero = K.zero; lib_ring
  | m, c :: a => by
    show K.add (K.mul c (f m)) (dot K (m + 1) (a ++ [K.zero]) f) = K.add (K.mul c (f m)) (dot K (m + 1) a f)
    rw [dot_snoc0 f (m + 1) a]

theorem dot_pad (f : Nat → R) (m : Nat) (a : List R) : ∀ p, dot K m (padZ K a p) f = dot K m a f
  | 0 => rfl
  | p + 1 => by
    show dot K m (padZ K a p ++ [K.zero]) f = _
    rw [dot_snoc0, dot_pad f m a p]

theorem dot_congr (f g : Nat → R) (h : ∀ j, f j = g j) : ∀ (m : Nat) (l : List R), dot K m l f = dot K m l g
  | _, [] => rfl
  | m, c :: l => by
    show K.add (K.mul c (f m)) (dot K (m + 1) l f) = K.add (K.mul c (g m)) (dot K (m + 1) l g)
    rw [h m, dot_congr f g h (m + 1) l]

theorem cgc_pad (a b : List R) (p q : Nat) (n : Nat) : cgc K (padZ K a p) (padZ K b q) n = cgc K a b n := by
  show dot K 0 (padZ K a p) (fun j => dot K 0 (padZ K b q) (fun k => cN K (Fusion.cg j k n))) = _
  rw [dot_pad]
  exact dot_congr K _ _ (fun j => dot_pad K _ 0 b q) 0 a

theorem lmap_snoc (f : Nat → R) : ∀ (m L : Nat), lmap f m (L + 1) = lmap f m L ++ [f (m + L)]
  | m, 0 => by show [f m] = [] ++ [f (m + 0)]; rfl
  | m, L + 1 => by
    show f m :: lmap f (m + 1) (L + 1) = (f m :: lmap f (m + 1) L) ++ [f (m + (L + 1))]
    rw [lmap_snoc f (m + 1) L, show m + 1 + L = m + (L + 1) by lib_nat]
    rfl

theorem listF_lmap (f : Nat → R) : ∀ (m N : Nat), ListRow.listF f m N = lmap f m N
  | _, 0 => rfl
  | m, N + 1 => by
    show f m :: ListRow.listF f (m + 1) N = f m :: lmap f (m + 1) N
    rw [listF_lmap f (m + 1) N]

/-- lmap past the support is zero padding -/
theorem lmap_pad (f : Nat → R) (N : Nat) (hf : ∀ n, N ≤ n → f n = K.zero) :
    ∀ p, lmap f 0 (N + p) = padZ K (lmap f 0 N) p
  | 0 => rfl
  | p + 1 => by
    show lmap f 0 (N + p + 1) = padZ K (lmap f 0 N) p ++ [K.zero]
    rw [lmap_snoc, lmap_pad f N hf p, hf (0 + (N + p)) (by rw [Nat.zero_add]; exact Nat.le_add_right N p)]

theorem decM_snoc0 (h1 : O.le K.zero K.one) : ∀ (m : Nat) (a : List R),
    decM K O F m (a ++ [K.zero]) = decM K O F m a ++ [K.zero]
  | m, [] => by
    show [K.mul (pwR K K.zero 4) (pwR K (F.inv (cN K (m + 1))) 3)] = [K.zero]
    rw [show pwR K K.zero 4 = K.zero by show K.mul (K.mul (K.mul (K.mul K.one K.zero) K.zero) K.zero) K.zero = K.zero; lib_ring]
    rw [show K.mul K.zero (pwR K (F.inv (cN K (m + 1))) 3) = K.zero by lib_ring]
  | m, c :: a => by
    show _ :: decM K O F (m + 1) (a ++ [K.zero]) = _ :: (decM K O F (m + 1) a ++ [K.zero])
    rw [decM_snoc0 h1 (m + 1) a]

theorem decM_pad (h1 : O.le K.zero K.one) (m : Nat) (a : List R) : ∀ p, decM K O F m (padZ K a p) = padZ K (decM K O F m a) p
  | 0 => rfl
  | p + 1 => by
    show decM K O F m (padZ K a p ++ [K.zero]) = padZ K (decM K O F m a) p ++ [K.zero]
    rw [decM_snoc0 K O F h1, decM_pad h1 m a p]

/-- **Wm L X = FlowStep.mk X M padded with zeros**, X of length M + 2, L + 1 = 4M + 5 + p -/
theorem Wm_mk (h1 : O.le K.zero K.one) (X : List R) (M p L : Nat) (hX : X.length = M + 2) (hL : L + 1 = 4 * M + 5 + p) :
    ProjMK.Wm K O F L X = padZ K (FlowStep.mk K O F X M) p := by
  have hZl : (L1Full.prodL K X M).length = 2 * M + 1 + 2 := HeatSecondStep.len_prodL K X M
  -- first product: cgP X X (L+1) = padZ (prodL X M) (2M + 2 + p)
  have e1 : ProjMK.cgP K X X (L + 1) = padZ K (L1Full.prodL K X M) (2 * M + 2 + p) := by
    unfold ProjMK.cgP L1Full.prodL
    rw [listF_lmap, hL, show 4 * M + 5 + p = (2 * M + 3) + (2 * M + 2 + p) by lib_nat]
    exact lmap_pad K _ _ (fun n hn => L1Full.cgc_far K X M hX n hn) _
  -- second product
  have e2 : ProjMK.cgP K (ProjMK.cgP K X X (L + 1)) (ProjMK.cgP K X X (L + 1)) (L + 1)
      = padZ K (FlowStep.Ysq K X M) p := by
    rw [e1]
    show ProjMK.cgP K (padZ K (L1Full.prodL K X M) (2 * M + 2 + p)) (padZ K (L1Full.prodL K X M) (2 * M + 2 + p)) (L + 1)
      = padZ K (L1Full.prodL K (L1Full.prodL K X M) (2 * M + 1)) p
    generalize L1Full.prodL K X M = Z at hZl ⊢
    unfold ProjMK.cgP L1Full.prodL
    rw [listF_lmap, hL]
    have e : lmap (fun n => cgc K (padZ K Z (2 * M + 2 + p)) (padZ K Z (2 * M + 2 + p)) n) 0 (4 * M + 5 + p)
        = lmap (fun n => cgc K Z Z n) 0 (4 * M + 5 + p) :=
      Projective.lmap_ext _ _ (fun n => cgc_pad K Z Z _ _ n) 0 _
    rw [e, show 4 * M + 5 + p = 2 * (2 * M + 1) + 3 + p by lib_nat]
    exact lmap_pad K _ _ (fun n hn => L1Full.cgc_far K Z (2 * M + 1) hZl n hn) p
  unfold ProjMK.Wm FlowStep.mk
  rw [e2, decM_pad K O F h1]

theorem co_snoc0 : ∀ (a : List R) (n : Nat), co K (a ++ [K.zero]) n = co K a n
  | [], 0 => rfl
  | [], _ + 1 => rfl
  | _ :: _, 0 => rfl
  | _ :: a, n + 1 => co_snoc0 a n

/-- zero padding does not change coefficients -/
theorem co_pad (a : List R) (n : Nat) : ∀ p, co K (padZ K a p) n = co K a n
  | 0 => rfl
  | p + 1 => by
    show co K (padZ K a p ++ [K.zero]) n = _
    rw [co_snoc0, co_pad a n p]

/-- the cone bound survives removing trailing zeros -/
theorem bd_snoc0 (r : R) : ∀ (m : Nat) (a : List R), ConeBound.Bd K O r m (a ++ [K.zero]) → ConeBound.Bd K O r m a
  | _, [], _ => trivial
  | m, c :: a, h => ⟨h.1, bd_snoc0 r (m + 1) a h.2⟩

theorem bd_unpad (r : R) (m : Nat) (a : List R) : ∀ p, ConeBound.Bd K O r m (padZ K a p) → ConeBound.Bd K O r m a
  | 0, h => h
  | p + 1, h => bd_unpad r m a p (bd_snoc0 K O r m _ h)

/-- Wm does not see trailing zeros of its input -/
theorem Wm_pad (X : List R) (L p : Nat) : ProjMK.Wm K O F L (padZ K X p) = ProjMK.Wm K O F L X := by
  have e : ProjMK.cgP K (padZ K X p) (padZ K X p) (L + 1) = ProjMK.cgP K X X (L + 1) :=
    Projective.lmap_ext _ _ (fun n => cgc_pad K X X p p n) 0 (L + 1)
  unfold ProjMK.Wm
  rw [e]

/-- **one Migdal step of the TM flow is a rescaled, zero-padded FlowStep.mk step**: if 1 :: a = c·padZ X p with
  |X| = M + 2 and L + 1 = 4M + 5 + p', then mk L a = (q⁴c¹⁶)·padZ (FlowStep.mk X M) p' (q⁻¹ the normaliser) -/
theorem step_rel (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (L M p p' : Nat) (a X : List R) (c : R)
    (hX : X.length = M + 2) (hrel : K.one :: a = scaleL K c (padZ K X p)) (hL : L + 1 = 4 * M + 5 + p')
    (hP : cgc K (K.one :: a) (K.one :: a) 0 ≠ K.zero)
    (hQ : cgc K (ProjMK.cgP K (K.one :: a) (K.one :: a) (L + 1)) (ProjMK.cgP K (K.one :: a) (K.one :: a) (L + 1)) 0 ≠ K.zero) :
    mk K O F L a = scaleL K (K.mul (pwR K (F.inv (cgc K (ProjMK.cgP K (K.one :: a) (K.one :: a) (L + 1))
        (ProjMK.cgP K (K.one :: a) (K.one :: a) (L + 1)) 0)) 4) (pwR K c 16)) (padZ K (FlowStep.mk K O F X M) p') := by
  rw [ProjMK.mk_eq K O F h10 L a hP hQ]
  generalize pwR K (F.inv (cgc K (ProjMK.cgP K (K.one :: a) (K.one :: a) (L + 1))
    (ProjMK.cgP K (K.one :: a) (K.one :: a) (L + 1)) 0)) 4 = q
  rw [hrel, ProjMK.Wm_scale, Wm_pad, Wm_mk K O F h1 X M p' L hX hL, ProjMK.scale_scaleL]

theorem scale_snoc0 (c : R) : ∀ a : List R, scaleL K c (a ++ [K.zero]) = scaleL K c a ++ [K.zero]
  | [] => by show [K.mul c K.zero] = [K.zero]; rw [show K.mul c K.zero = K.zero by lib_ring]
  | x :: a => by
    show K.mul c x :: scaleL K c (a ++ [K.zero]) = K.mul c x :: (scaleL K c a ++ [K.zero])
    rw [scale_snoc0 c a]

theorem scale_pad (c : R) (a : List R) : ∀ p, scaleL K c (padZ K a p) = padZ K (scaleL K c a) p
  | 0 => rfl
  | p + 1 => by
    show scaleL K c (padZ K a p ++ [K.zero]) = padZ K (scaleL K c a) p ++ [K.zero]
    rw [scale_snoc0, scale_pad c a p]

/-- x₀y₀ ≤ c₀ for nonnegative lists (generalises MigdalCone.c0_ge_one) -/
theorem c0_ge_mul (h1 : O.le K.zero K.one) (x0 y0 : R) (hx : O.le K.zero x0) (hy : O.le K.zero y0) (a b : List R)
    (ha : ∀ x, memL x a → O.le K.zero x) (hb : ∀ x, memL x b → O.le K.zero x) :
    O.le (K.mul x0 y0) (cgc K (x0 :: a) (y0 :: b) 0) := by
  have cgnn : ∀ j k, O.le K.zero (cN K (Fusion.cg j k 0)) := fun j k => SU2CharExp.cN_nn K O h1 _
  have inner : ∀ j, O.le K.zero (dot K 0 (y0 :: b) (fun k => cN K (Fusion.cg j k 0))) := fun j =>
    ConeBound.dot_nn K O _ (cgnn j) 0 _ (fun x hx' => by cases hx' with | inl e => rw [e]; exact hy | inr h => exact hb x h)
  have o := MigdalCone.dot_head_le K O _ inner x0 a 0 ha
  have i0 := MigdalCone.dot_head_le K O _ (cgnn 0) y0 b 0 hb
  have e : cN K (Fusion.cg 0 0 0) = K.one := SU2CharExp.cN_one K
  rw [e, show K.mul y0 K.one = y0 by rw [K.mul_comm, K.one_mul]] at i0
  have m := O.mul_le_mul_right _ _ x0 i0 hx
  rw [K.mul_comm y0 x0, K.mul_comm (dot K 0 (y0 :: b) (fun k => cN K (Fusion.cg 0 k 0))) x0] at m
  exact O.le_trans _ _ _ m o

theorem ne_of_ge_one (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (x : R) (hx : O.le K.one x) : x ≠ K.zero := by
  intro e
  rw [e] at hx
  exact h10 (O.le_antisymm _ _ hx h1)

/-- **the TM flow is the rescaled, zero-padded v-good flow at every step that fits the truncation** -/
theorem flow_rel (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (L M p0 : Nat) (a X0 : List R)
    (hrel0 : K.one :: a = padZ K X0 p0) (hL0 : L + 1 = M + 2 + p0)
    (hnn : ∀ k j, O.le K.zero (co K (FlowIter.itX K O F X0 M k) j))
    (hlen : ∀ k, (FlowIter.itX K O F X0 M k).length = FlowIter.itM M k + 2) :
    ∀ k p, L + 1 = FlowIter.itM M k + 2 + p → ∃ c : R, O.le K.zero c ∧
      K.one :: mkIt K O F L a k = scaleL K c (padZ K (FlowIter.itX K O F X0 M k) p)
  | 0, p, hp => by
    have hpp : p = p0 := TuranCoef.add_cancel p p0 (M + 2) (by
      rw [show p + (M + 2) = M + 2 + p by lib_nat, show p0 + (M + 2) = M + 2 + p0 by lib_nat, ← hL0]; exact hp.symm)
    refine ⟨K.one, h1, ?_⟩
    rw [hpp, FlowRatio.scale_one]
    exact hrel0
  | k + 1, p, hp => by
    have hpk : L + 1 = FlowIter.itM M k + 2 + (3 * FlowIter.itM M k + 3 + p) := by
      rw [hp]; show 4 * FlowIter.itM M k + 3 + 2 + p = _; lib_nat
    have ⟨c, hc, hrel⟩ := flow_rel h1 h10 L M p0 a X0 hrel0 hL0 hnn hlen k _ hpk
    -- nonnegativity of the TM list
    have hco : ∀ j, O.le K.zero (co K (K.one :: mkIt K O F L a k) j) := fun j => by
      rw [hrel, FlowRatio.co_scale, co_pad]
      exact O.mul_nonneg _ _ hc (hnn k j)
    have hb : ∀ x, memL x (mkIt K O F L a k) → O.le K.zero x := fun x hx =>
      RatioStep.mem_nn K O _ hco x (Or.inr hx)
    have hP1 := MigdalCone.c0_ge_one K O h1 (mkIt K O F L a k) (mkIt K O F L a k) hb hb
    have hP := ne_of_ge_one K O h1 h10 _ hP1
    -- the second normaliser
    have vco : ∀ j, O.le K.zero (co K (K.one :: mkIt K O F L a k) j) := hco
    have c0nn := HeatL1All.cgc_nn K O (K.one :: mkIt K O F L a k) (K.one :: mkIt K O F L a k) (mkIt K O F L a k).length rfl vco vco
    have hrest : ∀ x, memL x (lmap (fun n => cgc K (K.one :: mkIt K O F L a k) (K.one :: mkIt K O F L a k) n) 1 L) →
        O.le K.zero x := fun x hx => by
      refine RatioStep.mem_nn K O _ (fun j => ?_) x hx
      cases Nat.lt_or_ge j L with
      | inl h => rw [RatioStep.co_lmap K _ L 1 j h]; exact c0nn _
      | inr h => rw [RatioStep.co_lmap_ge K _ L 1 j h]; exact O.le_refl _
    have hQ1 := c0_ge_mul K O h1 _ _ (c0nn 0) (c0nn 0) _ _ hrest hrest
    have sq : O.le K.one (K.mul (cgc K (K.one :: mkIt K O F L a k) (K.one :: mkIt K O F L a k) 0)
        (cgc K (K.one :: mkIt K O F L a k) (K.one :: mkIt K O F L a k) 0)) := by
      have m := O.mul_le_mul_right _ _ _ hP1 (c0nn 0)
      rw [K.one_mul] at m
      exact O.le_trans _ _ _ hP1 m
    have hQ : cgc K (ProjMK.cgP K (K.one :: mkIt K O F L a k) (K.one :: mkIt K O F L a k) (L + 1))
        (ProjMK.cgP K (K.one :: mkIt K O F L a k) (K.one :: mkIt K O F L a k) (L + 1)) 0 ≠ K.zero :=
      ne_of_ge_one K O h1 h10 _ (O.le_trans _ _ _ sq hQ1)
    have st := step_rel K O F h1 h10 L (FlowIter.itM M k) (3 * FlowIter.itM M k + 3 + p) p (mkIt K O F L a k)
      (FlowIter.itX K O F X0 M k) c (hlen k) hrel (by rw [hp]; show 4 * FlowIter.itM M k + 3 + 2 + p = _; lib_nat) hP hQ
    have qnn : O.le K.zero (pwR K (F.inv (cgc K (ProjMK.cgP K (K.one :: mkIt K O F L a k) (K.one :: mkIt K O F L a k) (L + 1))
        (ProjMK.cgP K (K.one :: mkIt K O F L a k) (K.one :: mkIt K O F L a k) (L + 1)) 0)) 4) :=
      AreaLower.pw_nn K O _ (F.inv_pos _ (O.le_trans _ _ _ h1 (O.le_trans _ _ _ sq hQ1)) hQ) h1 4
    refine ⟨_, O.mul_nonneg _ _ qnn (AreaLower.pw_nn K O c hc h1 16), ?_⟩
    have hd := ProjMK.mk_head1 K O F h10 L (mkIt K O F L a k) hP hQ
    show K.one :: (mk K O F L (mkIt K O F L a k)).tail = _
    rw [← hd, st]
    rfl

/-- **cone transfer**: if the TM flow 1 :: mkIt L a k lies in the cone Bd r, then so does the v-good flow X_k
  rescaled by the same constant (which normalises its head to 1) -/
theorem cone_transfer (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (L M p0 : Nat) (a X0 : List R) (r : R)
    (hrel0 : K.one :: a = padZ K X0 p0) (hL0 : L + 1 = M + 2 + p0)
    (hnn : ∀ k j, O.le K.zero (co K (FlowIter.itX K O F X0 M k) j))
    (hlen : ∀ k, (FlowIter.itX K O F X0 M k).length = FlowIter.itM M k + 2)
    (k p : Nat) (hp : L + 1 = FlowIter.itM M k + 2 + p)
    (hbd : ConeBound.Bd K O r 0 (K.one :: mkIt K O F L a k)) :
    ∃ c : R, O.le K.zero c ∧ ConeBound.Bd K O r 0 (scaleL K c (FlowIter.itX K O F X0 M k)) := by
  have ⟨c, hc, hrel⟩ := flow_rel K O F h1 h10 L M p0 a X0 hrel0 hL0 hnn hlen k p hp
  refine ⟨c, hc, ?_⟩
  rw [hrel, scale_pad] at hbd
  exact bd_unpad K O r 0 _ p hbd

/-- truncation is multiplication by the nonincreasing 0/1 weight g = [n < N]: co (lmap (co X) 0 N) n = co X n · g n -/
theorem trunc_weight (X : List R) (N n : Nat) :
    co K (lmap (fun j => co K X j) 0 N) n = K.mul (co K X n) (if n < N then K.one else K.zero) := by
  cases Nat.lt_or_ge n N with
  | inl h =>
    rw [RatioStep.co_lmap K _ N 0 n h, Nat.zero_add]
    rw [if_pos h]
    lib_ring
  | inr h =>
    rw [RatioStep.co_lmap_ge K _ N 0 n h]
    have hn : ¬ n < N := fun h' => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le h' h)
    rw [if_neg hn]
    lib_ring

/-- dot of a nonnegative list against nonnegative weights is nonnegative -/
theorem dot_nn0 (f : Nat → R) (hf : ∀ j, O.le K.zero (f j)) :
    ∀ (b' : List R) (m : Nat), (∀ k, O.le K.zero (co K b' k)) → O.le K.zero (dot K m b' f)
  | [], _, _ => O.le_refl _
  | y :: b', m, h' => by
    show O.le K.zero (K.add (K.mul y (f m)) (dot K (m + 1) b' f))
    have a := dot_nn0 f hf b' (m + 1) (fun k => h' (k + 1))
    have := O.add_le_add _ _ _ _ (O.mul_nonneg _ _ (h' 0) (hf m)) a
    rw [show K.add K.zero K.zero = K.zero by lib_ring] at this
    exact this

/-- dot of a nonpositive list against nonnegative weights is nonpositive -/
theorem dot_np0 (f : Nat → R) (hf : ∀ j, O.le K.zero (f j)) :
    ∀ (b : List R) (m : Nat), (∀ k, O.le (co K b k) K.zero) → O.le (dot K m b f) K.zero
  | [], _, _ => O.le_refl _
  | x :: b, m, h => by
    show O.le (K.add (K.mul x (f m)) (dot K (m + 1) b f)) K.zero
    have a := dot_np0 f hf b (m + 1) (fun k => h (k + 1))
    have h0 : O.le x K.zero := h 0
    have x0 : O.le (K.mul x (f m)) (K.mul K.zero (f m)) := O.mul_le_mul_right _ _ (f m) h0 (hf m)
    rw [show K.mul K.zero (f m) = K.zero by lib_ring] at x0
    have := O.add_le_add _ _ _ _ x0 a
    rw [show K.add K.zero K.zero = K.zero by lib_ring] at this
    exact this

/-- dot is monotone in the coefficients (any lengths), for nonnegative weights -/
theorem dot_mono (f : Nat → R) (hf : ∀ j, O.le K.zero (f j)) :
    ∀ (b b' : List R) (m : Nat), (∀ k, O.le (co K b k) (co K b' k)) → (∀ k, O.le K.zero (co K b' k)) →
      O.le (dot K m b f) (dot K m b' f)
  | [], b', m, _, h' => dot_nn0 K O f hf b' m h'
  | x :: b, b', m, h, h' => by
    cases b' with
    | nil => exact dot_np0 K O f hf (x :: b) m h
    | cons y b' =>
      show O.le (K.add (K.mul x (f m)) (dot K (m + 1) b f)) (K.add (K.mul y (f m)) (dot K (m + 1) b' f))
      exact O.add_le_add _ _ _ _ (O.mul_le_mul_right _ _ _ (h 0) (hf m))
        (dot_mono f hf b b' (m + 1) (fun k => h (k + 1)) (fun k => h' (k + 1)))

/-- dot is monotone in the weight function, for nonnegative lists -/
theorem dot_fmono (f g : Nat → R) (hfg : ∀ j, O.le (f j) (g j)) :
    ∀ (m : Nat) (a : List R), (∀ k, O.le K.zero (co K a k)) → O.le (dot K m a f) (dot K m a g)
  | _, [], _ => O.le_refl _
  | m, x :: a, h => by
    show O.le (K.add (K.mul x (f m)) (dot K (m + 1) a f)) (K.add (K.mul x (g m)) (dot K (m + 1) a g))
    have w := O.mul_le_mul_right _ _ x (hfg m) (h 0)
    rw [K.mul_comm (f m), K.mul_comm (g m)] at w
    exact O.add_le_add _ _ _ _ w (dot_fmono f g hfg (m + 1) a (fun k => h (k + 1)))

/-- **cgc is monotone in both coefficient lists** (nonnegative coefficients, any lengths) -/
theorem cgc_mono (h1 : O.le K.zero K.one) (a a' b b' : List R) (n : Nat)
    (ha : ∀ k, O.le K.zero (co K a k)) (haa : ∀ k, O.le (co K a k) (co K a' k))
    (hb : ∀ k, O.le K.zero (co K b k)) (hbb : ∀ k, O.le (co K b k) (co K b' k)) :
    O.le (cgc K a b n) (cgc K a' b' n) := by
  have ha' : ∀ k, O.le K.zero (co K a' k) := fun k => O.le_trans _ _ _ (ha k) (haa k)
  have hb' : ∀ k, O.le K.zero (co K b' k) := fun k => O.le_trans _ _ _ (hb k) (hbb k)
  have gnn : ∀ j k, O.le K.zero (cN K (Fusion.cg j k n)) := fun j k => SU2CharExp.cN_nn K O h1 _
  have inner : ∀ j, O.le (dot K 0 b (fun k => cN K (Fusion.cg j k n))) (dot K 0 b' (fun k => cN K (Fusion.cg j k n))) :=
    fun j => dot_mono K O _ (gnn j) b b' 0 hbb hb'
  have innn : ∀ j, O.le K.zero (dot K 0 b' (fun k => cN K (Fusion.cg j k n))) := fun j =>
    ConeBound.dot_nn K O _ (gnn j) 0 b' (RatioStep.mem_nn K O b' hb')
  show O.le (dot K 0 a (fun j => dot K 0 b (fun k => cN K (Fusion.cg j k n))))
    (dot K 0 a' (fun j => dot K 0 b' (fun k => cN K (Fusion.cg j k n))))
  exact O.le_trans _ _ _ (dot_fmono K O _ _ inner 0 a ha) (dot_mono K O _ innn a a' 0 haa ha')

/-- truncating a nonnegative list lowers every coefficient -/
theorem trunc_le (h1 : O.le K.zero K.one) (X : List R) (hX : ∀ k, O.le K.zero (co K X k)) (N n : Nat) :
    O.le (co K (lmap (fun j => co K X j) 0 N) n) (co K X n) ∧ O.le K.zero (co K (lmap (fun j => co K X j) 0 N) n) := by
  rw [trunc_weight]
  cases Nat.lt_or_ge n N with
  | inl h =>
    rw [if_pos h, show K.mul (co K X n) K.one = co K X n by lib_ring]
    exact ⟨O.le_refl _, hX n⟩
  | inr h =>
    have hn : ¬ n < N := fun h' => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le h' h)
    rw [if_neg hn, show K.mul (co K X n) K.zero = K.zero by lib_ring]
    exact ⟨hX n, O.le_refl _⟩

/-- **the projected product is coefficientwise below the full product** -/
theorem proj_le (h1 : O.le K.zero K.one) (X Y : List R) (hX : ∀ k, O.le K.zero (co K X k))
    (hY : ∀ k, O.le K.zero (co K Y k)) (N n : Nat) :
    O.le (cgc K (lmap (fun j => co K X j) 0 N) (lmap (fun j => co K Y j) 0 N) n) (cgc K X Y n) :=
  cgc_mono K O h1 _ _ _ _ n (fun k => (trunc_le K O h1 X hX N k).2) (fun k => (trunc_le K O h1 X hX N k).1)
    (fun k => (trunc_le K O h1 Y hY N k).2) (fun k => (trunc_le K O h1 Y hY N k).1)

/-- decimation is coefficientwise monotone on nonnegative lists -/
theorem decM_mono (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (a b : List R) (m n : Nat)
    (ha : O.le K.zero (co K a n)) (hab : O.le (co K a n) (co K b n)) :
    O.le (co K (decM K O F m a) n) (co K (decM K O F m b) n) := by
  rw [RatioStep.co_decM K O F a m n, RatioStep.co_decM K O F b m n]
  have c := SU2CharExp.pos_of_ge_one K O h1 h10 (m + n + 1) (Nat.le_add_left 1 (m + n))
  have i := AreaLower.pw_nn K O _ (F.inv_pos _ c.1 c.2) h1 3
  have p4 := SU2Strong4D.pw_mono K O h1 _ _ ha hab 4
  exact O.mul_le_mul_right _ _ _ p4 i

/-- cgc is at most the product of the coefficient sums (cg ≤ 1) -/
theorem cgc_le_tot (h1 : O.le K.zero K.one) (a b : List R) (n : Nat)
    (ha : ∀ k, O.le K.zero (co K a k)) (hb : ∀ k, O.le K.zero (co K b k)) :
    O.le (cgc K a b n) (dot K 0 a (fun _ => dot K 0 b (fun _ => K.one))) := by
  have c1 : ∀ j k, O.le (cN K (Fusion.cg j k n)) K.one := fun j k => by
    have := SU2CharExp.cN_mono K O h1 _ _ (Fusion.cg_le_one j k n)
    rw [SU2CharExp.cN_one K] at this; exact this
  have inner : ∀ j, O.le (dot K 0 b (fun k => cN K (Fusion.cg j k n))) (dot K 0 b (fun _ => K.one)) :=
    fun j => dot_fmono K O _ _ (c1 j) 0 b hb
  show O.le (dot K 0 a (fun j => dot K 0 b (fun k => cN K (Fusion.cg j k n)))) _
  exact dot_fmono K O _ _ inner 0 a ha

theorem dot_ht (f : Nat → R) (m : Nat) : ∀ l : List R, dot K m l f = K.add (K.mul (co K l 0) (f m)) (dot K (m + 1) l.tail f)
  | [] => by show K.zero = K.add (K.mul K.zero (f m)) K.zero; lib_ring
  | _ :: _ => rfl

theorem co_tail : ∀ (l : List R) (k : Nat), co K l.tail k = co K l (k + 1)
  | [], _ => rfl
  | _ :: _, _ => rfl

theorem len_tail (n : Nat) : ∀ l : List R, l.length ≤ n + 1 → l.tail.length ≤ n
  | [], _ => Nat.zero_le _
  | _ :: _, h => Nat.le_of_succ_le_succ h

theorem nil_of_len0 : ∀ l : List R, l.length ≤ 0 → l = []
  | [], _ => rfl
  | _ :: _, h => absurd h (Nat.not_succ_le_zero _)

/-- **dot is additive in the coefficients** (any lengths; fuel n bounds the lengths) -/
theorem dot_split (f : Nat → R) : ∀ (n : Nat) (a a1 a2 : List R) (m : Nat), a.length ≤ n → a1.length ≤ n → a2.length ≤ n →
    (∀ k, co K a k = K.add (co K a1 k) (co K a2 k)) → dot K m a f = K.add (dot K m a1 f) (dot K m a2 f)
  | 0, a, a1, a2, m, h, h1', h2', _ => by
    rw [nil_of_len0 a h, nil_of_len0 a1 h1', nil_of_len0 a2 h2']
    show K.zero = K.add K.zero K.zero; lib_ring
  | n + 1, a, a1, a2, m, h, h1', h2', hc => by
    rw [dot_ht K f m a, dot_ht K f m a1, dot_ht K f m a2, hc 0,
      dot_split f n a.tail a1.tail a2.tail (m + 1) (len_tail n a h) (len_tail n a1 h1') (len_tail n a2 h2')
        (fun k => by rw [co_tail, co_tail, co_tail]; exact hc (k + 1))]
    lib_ring

/-- cgc is additive in its first list (lengths ≤ n) -/
theorem cgc_split (n : Nat) (a a1 a2 b : List R) (t : Nat) (h : a.length ≤ n) (h1' : a1.length ≤ n) (h2' : a2.length ≤ n)
    (hc : ∀ k, co K a k = K.add (co K a1 k) (co K a2 k)) :
    cgc K a b t = K.add (cgc K a1 b t) (cgc K a2 b t) :=
  dot_split K _ n a a1 a2 0 h h1' h2' hc

/-- the projection error of one product: cgc a b − cgc (Pa) (Pb) ≤ cgc (Ta) b + cgc (Pa) (Tb) form,
  stated as cgc a b ≤ cgc Pa Pb + cgc Ta b + cgc Pa Tb when a = Pa + Ta, b = Pb + Tb coefficientwise -/
theorem cgc_proj_err (n : Nat) (a pa ta b pb tb : List R) (t : Nat)
    (ha : a.length ≤ n) (hpa : pa.length ≤ n) (hta : ta.length ≤ n)
    (hb : b.length ≤ n) (hpb : pb.length ≤ n) (htb : tb.length ≤ n)
    (hsa : ∀ k, co K a k = K.add (co K pa k) (co K ta k)) (hsb : ∀ k, co K b k = K.add (co K pb k) (co K tb k)) :
    cgc K a b t = K.add (cgc K pa pb t) (K.add (cgc K ta b t) (cgc K pa tb t)) := by
  rw [cgc_split K n a pa ta b t ha hpa hta hsa, L1Full.cgc_comm K pa b, L1Full.cgc_comm K pa tb,
    cgc_split K n b pb tb pa t hb hpb htb hsb, L1Full.cgc_comm K pb pa]
  lib_ring

/-- **one-product projection error bound**: cgc a b ≤ cgc Pa Pb + (ΣTa)(Σb) + (ΣPa)(ΣTb) -/
theorem proj_err_bound (h1 : O.le K.zero K.one) (n : Nat) (a pa ta b pb tb : List R) (t : Nat)
    (ha : a.length ≤ n) (hpa : pa.length ≤ n) (hta : ta.length ≤ n)
    (hb : b.length ≤ n) (hpb : pb.length ≤ n) (htb : tb.length ≤ n)
    (hsa : ∀ k, co K a k = K.add (co K pa k) (co K ta k)) (hsb : ∀ k, co K b k = K.add (co K pb k) (co K tb k))
    (npa : ∀ k, O.le K.zero (co K pa k)) (nta : ∀ k, O.le K.zero (co K ta k))
    (nb : ∀ k, O.le K.zero (co K b k)) (ntb : ∀ k, O.le K.zero (co K tb k)) :
    O.le (cgc K a b t) (K.add (cgc K pa pb t) (K.add (dot K 0 ta (fun _ => dot K 0 b (fun _ => K.one)))
      (dot K 0 pa (fun _ => dot K 0 tb (fun _ => K.one))))) := by
  rw [cgc_proj_err K n a pa ta b pb tb t ha hpa hta hb hpb htb hsa hsb]
  exact O.add_le_add _ _ _ _ (O.le_refl _) (O.add_le_add _ _ _ _ (cgc_le_tot K O h1 ta b t nta nb)
    (cgc_le_tot K O h1 pa tb t npa ntb))

end FlowBridge

#print axioms FlowBridge.dot_snoc0
#print axioms FlowBridge.dot_pad
#print axioms FlowBridge.cgc_pad
#print axioms FlowBridge.lmap_snoc
#print axioms FlowBridge.listF_lmap
#print axioms FlowBridge.lmap_pad
#print axioms FlowBridge.decM_snoc0
#print axioms FlowBridge.decM_pad
#print axioms FlowBridge.Wm_mk
#print axioms FlowBridge.co_snoc0
#print axioms FlowBridge.co_pad
#print axioms FlowBridge.bd_snoc0
#print axioms FlowBridge.bd_unpad
#print axioms FlowBridge.Wm_pad
#print axioms FlowBridge.step_rel
#print axioms FlowBridge.scale_snoc0
#print axioms FlowBridge.scale_pad
#print axioms FlowBridge.c0_ge_mul
#print axioms FlowBridge.ne_of_ge_one
#print axioms FlowBridge.flow_rel
#print axioms FlowBridge.cone_transfer
#print axioms FlowBridge.trunc_weight
#print axioms FlowBridge.dot_nn0
#print axioms FlowBridge.dot_np0
#print axioms FlowBridge.dot_mono
#print axioms FlowBridge.dot_fmono
#print axioms FlowBridge.cgc_mono
#print axioms FlowBridge.trunc_le
#print axioms FlowBridge.proj_le
#print axioms FlowBridge.decM_mono
#print axioms FlowBridge.cgc_le_tot
#print axioms FlowBridge.dot_ht
#print axioms FlowBridge.co_tail
#print axioms FlowBridge.dot_split
#print axioms FlowBridge.cgc_split
#print axioms FlowBridge.cgc_proj_err
#print axioms FlowBridge.len_tail
#print axioms FlowBridge.nil_of_len0
#print axioms FlowBridge.proj_err_bound
