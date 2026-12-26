/-
  ym/TwoParent — T45, MK-dec step M8 (a): one row of a list product with a fixed gain, from the neighbour ratios alone.
  Let y_j = (j+1) u_j, u_{j+1} = r_j u_j, and A_n = Σ_{j,k<N} cg(j,k,n) y_j y_k.  For T, P > 0, μ ≥ 0 and B assume
    (i)   r_i r_A ≤ (T P)²                     whenever n ≤ i + A + 1
    (ii)  4 (1 + μ) r_A ≤ T                    whenever n ≤ A + B
    (iii) (i + 2)(1 + μ) P ≤ i + 1             whenever B ≤ i + 1.
  Then (1 + μ)(n+1) A_{n+1} ≤ (n+2) T A_n for every length N.
  Each pair (j,k) at level n + 1 is covered by its parents (j−1,k) and (j,k−1) at level n, and every pair at level n is used at most
  twice; for two parents the inequality 2 r s ≤ m (r + s) (from r s ≤ m²) replaces the mean inequality.
  No heat-kernel identity is used, so the lemma applies to the two-slope lists.  Lean 4 core only, no axioms.
-/
import ym.MKSplit
import ym.CgShift
import ym.HeatCg

namespace TwoParent

open YMChain LinkIntegral SU2Char HeatPair

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

/-! ## algebra -/

/-- r s ≤ m² gives 2 r s ≤ m (r + s) -/
theorem hmean (m r s : R) (hm : YMChain.Pos K O m) (hr : O.le K.zero r) (hs : O.le K.zero s) (h : O.le (K.mul r s) (K.mul m m)) :
    O.le (K.add (K.mul r s) (K.mul r s)) (K.mul m (K.add r s)) := by
  have hd := UVRec.to_sub K O _ _ h
  have key : ∀ a b : R, O.le K.zero a → O.le K.zero b → O.le m b → O.le (K.mul a b) (K.mul m m) →
      O.le (K.add (K.mul a b) (K.mul a b)) (K.mul m (K.add a b)) := by
    intro a b ha hb hmb hab
    apply VThetaLo.le_of_sub_nn K O
    apply B2Box.nn_cancel K O m _ hm
    have p := O.mul_nonneg _ _ hb (UVRec.to_sub K O _ _ hab)
    have d := UVRec.to_sub K O _ _ hmb
    have q := O.mul_nonneg _ _ ha (O.mul_nonneg _ _ d d)
    exact O.le_trans _ _ _ (UVRec.nn_add K O _ _ p q) (R2aAbs.leq K O _ _ (by lib_ring))
  cases O.le_total m s with
  | inl hms => exact key r s hr hs hms h
  | inr hsm =>
    cases O.le_total m r with
    | inl hmr =>
      have e : K.mul s r = K.mul r s := by lib_ring
      have t := key s r hs hr hmr (by rw [e]; exact h)
      rw [e, show K.add s r = K.add r s by lib_ring] at t
      exact t
    | inr hrm =>
      exact UVRec.of_cert K O _ _ _ (UVRec.nn_add K O _ _ (O.mul_nonneg _ _ hr (UVRec.to_sub K O _ _ hsm))
        (O.mul_nonneg _ _ hs (UVRec.to_sub K O _ _ hrm))) (by lib_ring)

/-- one parent: 4 (1 + μ) r ≤ T -/
theorem one_par (h1 : O.le K.zero K.one) (n A : Nat) (μ T r V Y : R) (hμ : O.le K.zero μ) (hr : O.le K.zero r) (hV : O.le K.zero V)
    (hY : O.le K.zero Y) (h : O.le (K.mul (cN K 4) (K.mul (K.add K.one μ) r)) T) :
    O.le (K.mul (K.mul (cN K 2) (K.mul (K.add K.one μ) (cN K (n + 1)))) (K.mul Y (K.mul (cN K (A + 2)) (K.mul r V))))
      (K.mul (K.mul (cN K (n + 2)) T) (K.mul Y (K.mul (cN K (A + 1)) V))) := by
  have c : ∀ k, O.le K.zero (cN K k) := fun k => B2Box.cN_nn K O h1 k
  have a := O.mul_nonneg _ _ (UVRec.to_sub K O _ _ h) (O.mul_nonneg _ _ (c (n + 2)) (c (A + 1)))
  have b := O.mul_nonneg _ _ (O.mul_nonneg _ _ (UVRec.nn_add K O _ _ h1 hμ) hr)
    (UVRec.nn_add K O _ _ (O.mul_nonneg _ _ (c 4) (c (A + 1))) (O.mul_nonneg _ _ (c 2) (O.mul_nonneg _ _ (c (n + 1)) (c A))))
  refine UVRec.of_cert K O _ _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ hY hV) (UVRec.nn_add K O _ _ a b)) ?_
  rw [show cN K (n + 2) = K.add K.one (cN K (n + 1)) from rfl, show cN K (A + 2) = K.add K.one (K.add K.one (cN K A)) from rfl,
    show cN K (A + 1) = K.add K.one (cN K A) from rfl]
  generalize cN K (n + 1) = N1
  generalize cN K A = A0
  unfold cN
  ring_z

/-- two parents -/
theorem two_par (h1 : O.le K.zero K.one) (n i A : Nat) (hiA : i ≤ A) (μ T P r s U V : R) (hμ : O.le K.zero μ)
    (hT : YMChain.Pos K O T) (hP : YMChain.Pos K O P) (hr : O.le K.zero r) (hs : O.le K.zero s) (hU : O.le K.zero U) (hV : O.le K.zero V)
    (hp : O.le (K.mul r s) (K.mul (K.mul T P) (K.mul T P)))
    (hk : O.le (K.mul (cN K (i + 2)) (K.mul (K.add K.one μ) P)) (cN K (i + 1))) :
    O.le (K.mul (K.mul (cN K 2) (K.mul (K.add K.one μ) (cN K (n + 1))))
        (K.mul (K.mul (cN K (i + 2)) (K.mul s U)) (K.mul (cN K (A + 2)) (K.mul r V))))
      (K.mul (K.mul (cN K (n + 2)) T) (K.add (K.mul (K.mul (cN K (i + 1)) U) (K.mul (cN K (A + 2)) (K.mul r V)))
        (K.mul (K.mul (cN K (i + 2)) (K.mul s U)) (K.mul (cN K (A + 1)) V)))) := by
  have c : ∀ k, O.le K.zero (cN K k) := fun k => B2Box.cN_nn K O h1 k
  have hh := UVRec.to_sub K O _ _ (hmean K O (K.mul T P) r s (B2Box.pos_mul K O _ _ hT hP) hr hs hp)
  have hkk := UVRec.to_sub K O _ _ hk
  have hrs := UVRec.nn_add K O _ _ hr hs
  obtain ⟨D, hD⟩ := VQChunk.le_ex hiA
  have a := O.mul_nonneg _ _ (O.mul_nonneg _ _ (c (n + 2)) hT.1) (O.mul_nonneg _ _ hs (c D))
  have b := O.mul_nonneg _ _ (c (A + 2)) (UVRec.nn_add K O _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ hT.1 (c (i + 1))) hrs)
    (O.mul_nonneg _ _ (c (n + 1)) (UVRec.nn_add K O _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ hT.1 hrs) hkk)
      (O.mul_nonneg _ _ (O.mul_nonneg _ _ (c (i + 2)) (UVRec.nn_add K O _ _ h1 hμ)) hh))))
  refine UVRec.of_cert K O _ _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ hU hV) (UVRec.nn_add K O _ _ a b)) ?_
  subst hD
  rw [show cN K (n + 2) = K.add K.one (cN K (n + 1)) from rfl, show cN K (i + D + 2) = K.add K.one (K.add K.one (cN K (i + D))) from rfl,
    show cN K (i + D + 1) = K.add K.one (cN K (i + D)) from rfl, SU2Char.cN_add K i D,
    show cN K (i + 2) = K.add K.one (K.add K.one (cN K i)) from rfl, show cN K (i + 1) = K.add K.one (cN K i) from rfl]
  generalize cN K (n + 1) = N1
  generalize cN K i = I
  generalize cN K D = Δ
  unfold cN
  ring_z

/-! ## sums over pairs -/

/-- the sequence shifted by one, starting with 0 -/
def pre (f : Nat → R) : Nat → R
  | 0 => K.zero
  | j + 1 => f j

theorem pre_nn (f : Nat → R) (hf : ∀ j, O.le K.zero (f j)) : ∀ j, O.le K.zero (pre K f j)
  | 0 => O.le_refl _
  | j + 1 => hf j

theorem sum_congr (f g : Nat → R) (h : ∀ j, f j = g j) : ∀ N, QBinom.sumN K f N = QBinom.sumN K g N
  | 0 => rfl
  | N + 1 => by
    show K.add (QBinom.sumN K f N) (f N) = K.add (QBinom.sumN K g N) (g N)
    rw [sum_congr f g h N, h N]

theorem sum_zero : ∀ N, QBinom.sumN K (fun _ => K.zero) N = K.zero
  | 0 => rfl
  | N + 1 => by
    show K.add (QBinom.sumN K (fun _ => K.zero) N) K.zero = K.zero
    rw [sum_zero N]
    lib_ring

theorem sum_pre (f : Nat → R) (hf : ∀ j, O.le K.zero (f j)) : ∀ N, O.le (QBinom.sumN K (pre K f) N) (QBinom.sumN K f N)
  | 0 => O.le_refl _
  | N + 1 => by
    rw [QBinom.sumN_shift K (pre K f) N]
    show O.le (K.add K.zero (QBinom.sumN K f N)) (K.add (QBinom.sumN K f N) (f N))
    exact UVRec.of_cert K O _ _ _ (hf N) (by lib_ring)

/-- sum over all pairs j, k < N -/
def SS (f : Nat → Nat → R) (N : Nat) : R := QBinom.sumN K (fun j => QBinom.sumN K (f j) N) N

theorem SS_mul (c : R) (f : Nat → Nat → R) (N : Nat) : SS K (fun j k => K.mul c (f j k)) N = K.mul c (SS K f N) := by
  unfold SS
  rw [← QBinom.sumN_mul K c]
  exact sum_congr K _ _ (fun j => QBinom.sumN_mul K c (f j) N) N

theorem SS_add (f g : Nat → Nat → R) (N : Nat) : SS K (fun j k => K.add (f j k) (g j k)) N = K.add (SS K f N) (SS K g N) := by
  unfold SS
  rw [← QBinom.sumN_add K]
  exact sum_congr K _ _ (fun j => QBinom.sumN_add K (f j) (g j) N) N

theorem SS_mono (f g : Nat → Nat → R) (N : Nat) (h : ∀ j k, O.le (f j k) (g j k)) : O.le (SS K f N) (SS K g N) :=
  TripleE.sumN_mono_lt K O _ _ N (fun j _ => TripleE.sumN_mono_lt K O _ _ N (fun k _ => h j k))

theorem SS_right (f : Nat → Nat → R) (hf : ∀ j k, O.le K.zero (f j k)) (N : Nat) :
    O.le (SS K (fun j k => pre K (f j) k) N) (SS K f N) :=
  TripleE.sumN_mono_lt K O _ _ N (fun j _ => sum_pre K O (f j) (hf j) N)

theorem SS_left (f : Nat → Nat → R) (hf : ∀ j k, O.le K.zero (f j k)) (N : Nat) :
    O.le (SS K (fun j k => pre K (fun i => f i k) j) N) (SS K f N) := by
  have e : ∀ j, QBinom.sumN K (fun k => pre K (fun i => f i k) j) N = pre K (fun i => QBinom.sumN K (f i) N) j := by
    intro j
    cases j with
    | zero => exact sum_zero K N
    | succ i => rfl
  unfold SS
  rw [sum_congr K _ _ e N]
  exact sum_pre K O _ (fun i => TripleE.sumN_nn K O _ (hf i) N) N

/-! ## the row -/

/-- one pair term -/
def tm (y : Nat → R) (n j k : Nat) : R := K.mul (cN K (Fusion.cg j k n)) (K.mul (y j) (y k))

/-- the product coefficient of a sequence cut at length N -/
def dbl (y : Nat → R) (N n : Nat) : R := SS K (tm K y n) N

section row
variable (h1 : O.le K.zero K.one) (u r : Nat → R) (hu0 : ∀ k, O.le K.zero (u k)) (hr0 : ∀ k, O.le K.zero (r k))
  (hu : ∀ k, u (k + 1) = K.mul (r k) (u k)) (n B : Nat) (μ T P : R) (hμ : O.le K.zero μ) (hT : YMChain.Pos K O T) (hP : YMChain.Pos K O P)
  (H1 : ∀ i A, n ≤ i + A + 1 → O.le (K.mul (r A) (r i)) (K.mul (K.mul T P) (K.mul T P)))
  (H2 : ∀ A, n ≤ A + B → O.le (K.mul (cN K 4) (K.mul (K.add K.one μ) (r A))) T)
  (H3 : ∀ i, B ≤ i + 1 → O.le (K.mul (cN K (i + 2)) (K.mul (K.add K.one μ) P)) (cN K (i + 1)))

/-- y_j = (j+1) u_j -/
def yy (u : Nat → R) (j : Nat) : R := K.mul (cN K (j + 1)) (u j)

include h1 hu0 in
theorem yy_nn (j : Nat) : O.le K.zero (yy K u j) := O.mul_nonneg _ _ (B2Box.cN_nn K O h1 _) (hu0 j)

include h1 hu0 in
theorem tm_nn (m j k : Nat) : O.le K.zero (tm K (yy K u) m j k) :=
  O.mul_nonneg _ _ (B2Box.cN_nn K O h1 _) (O.mul_nonneg _ _ (yy_nn K O h1 u hu0 j) (yy_nn K O h1 u hu0 k))

include h1 hu0 hr0 hu hμ hT hP H1 H2 H3 in
/-- **one pair and its parents** -/
theorem pt0 (j k : Nat) (hjk : j ≤ k) :
    O.le (K.mul (K.mul (cN K 2) (K.mul (K.add K.one μ) (cN K (n + 1)))) (tm K (yy K u) (n + 1) j k))
      (K.mul (K.mul (cN K (n + 2)) T) (K.add (pre K (fun i => tm K (yy K u) n i k) j) (pre K (tm K (yy K u) n j) k))) := by
  have C2 := O.mul_nonneg _ _ (B2Box.cN_nn K O h1 (n + 2)) hT.1
  cases k with
  | zero =>
    have j0 : j = 0 := Nat.le_antisymm hjk (Nat.zero_le _)
    subst j0
    refine R2aAbs.leq K O _ _ ?_
    show K.mul _ (K.mul K.zero _) = K.mul _ (K.add K.zero K.zero)
    lib_ring
  | succ A =>
    have e := CgShift.cg_shift j A n hjk
    have hX := pre_nn K O (fun i => tm K (yy K u) n i (A + 1)) (fun i => tm_nn K O h1 u hu0 n i (A + 1)) j
    have hYj := yy_nn K O h1 u hu0 j
    show O.le (K.mul _ (K.mul (cN K (Fusion.cg j (A + 1) (n + 1))) (K.mul (yy K u j) (yy K u (A + 1)))))
      (K.mul _ (K.add _ (K.mul (cN K (Fusion.cg j A n)) (K.mul (yy K u j) (yy K u A)))))
    rw [e]
    have two : Fusion.cg j A n = 0 ∨ Fusion.cg j A n = 1 := by
      have t := Fusion.cg_le_one j A n
      generalize Fusion.cg j A n = v at t
      cases v with
      | zero => exact Or.inl rfl
      | succ w => exact Or.inr (Nat.le_antisymm t (Nat.succ_le_succ (Nat.zero_le w)))
    cases two with
    | inl z =>
      rw [z]
      refine UVRec.of_cert K O _ _ _ (O.mul_nonneg _ _ C2 hX) ?_
      generalize pre K (fun i => tm K (yy K u) n i (A + 1)) j = X
      show K.add (K.mul _ (K.add X (K.mul K.zero _))) (K.neg (K.mul _ (K.mul K.zero _))) = _
      lib_ring
    | inr z =>
      have top : n ≤ j + A := by
        cases Nat.lt_or_ge (j + A) n with
        | inr h => exact h
        | inl h =>
          have t := Fusion.cg_top j A n h
          rw [z] at t
          exact Nat.noConfusion t
      have yA : yy K u (A + 1) = K.mul (cN K (A + 2)) (K.mul (r A) (u A)) := by
        show K.mul (cN K (A + 1 + 1)) (u (A + 1)) = _
        rw [hu A]
      have big : n ≤ A + B → O.le (K.mul (K.mul (cN K 2) (K.mul (K.add K.one μ) (cN K (n + 1)))) (K.mul (cN K 1) (K.mul (yy K u j) (yy K u (A + 1)))))
          (K.mul (K.mul (cN K (n + 2)) T) (K.add (pre K (fun i => tm K (yy K u) n i (A + 1)) j) (K.mul (cN K 1) (K.mul (yy K u j) (yy K u A))))) := by
        intro hb
        have t := one_par K O h1 n A μ T (r A) (u A) (yy K u j) hμ (hr0 A) (hu0 A) hYj (H2 A hb)
        rw [← yA] at t
        have s := UVRec.nn_add K O _ _ (UVRec.to_sub K O _ _ t) (O.mul_nonneg _ _ C2 hX)
        refine UVRec.of_cert K O _ _ _ s ?_
        generalize pre K (fun i => tm K (yy K u) n i (A + 1)) j = X
        generalize yy K u (A + 1) = y1
        rw [show yy K u A = K.mul (cN K (A + 1)) (u A) from rfl, show cN K 1 = K.add K.one K.zero from rfl]
        lib_ring
      rw [z]
      cases Nat.lt_or_ge j B with
      | inl hb => exact big (Nat.le_trans top (by rw [Nat.add_comm j A]; exact Nat.add_le_add_left (Nat.le_of_lt hb) A))
      | inr hb =>
        cases j with
        | zero => exact big (Nat.le_trans top (by rw [Nat.zero_add]; exact Nat.le_add_right A B))
        | succ i =>
          obtain ⟨D, hD⟩ := VQChunk.le_ex hjk
          have hA : A = i + D := Nat.succ.inj (by rw [show Nat.succ (i + D) = i + 1 + D by lib_nat]; exact hD)
          cases Nat.lt_or_ge D n with
          | inr hn =>
            refine big (Nat.le_trans hn (Nat.le_trans ?_ (Nat.le_add_right A B)))
            rw [hA]
            exact Nat.le_add_left D i
          | inl hn =>
            have v2 : Fusion.cg i (A + 1) n = 1 := by
              have z2 : Fusion.cg (i + 1) (i + 1 + D) (n + 1) = 1 := by
                rw [← hD]
                exact e.trans z
              rw [HeatCg.cg_near (i + 1) D (n + 1) (Nat.le_succ_of_le (Nat.le_of_lt hn)),
                show i + 1 + (i + 1 + D) = i + (i + (D + 1)) + 1 by lib_nat] at z2
              rw [show A + 1 = i + (D + 1) by rw [hA]; lib_nat, HeatCg.cg_near i (D + 1) n hn]
              exact z2
            have hiA : i ≤ A := by rw [hA]; exact Nat.le_add_right i D
            have t := two_par K O h1 n i A hiA μ T P (r A) (r i) (u i) (u A) hμ hT hP (hr0 A) (hr0 i) (hu0 i) (hu0 A)
              (H1 i A (by rw [show i + A + 1 = i + 1 + A by lib_nat]; exact top)) (H3 i hb)
            show O.le _ (K.mul _ (K.add (K.mul (cN K (Fusion.cg i (A + 1) n)) (K.mul (yy K u i) (yy K u (A + 1)))) _))
            rw [v2, yA, show yy K u (i + 1) = K.mul (cN K (i + 2)) (K.mul (r i) (u i)) by
              show K.mul (cN K (i + 1 + 1)) (u (i + 1)) = _
              rw [hu i]]
            refine O.le_trans _ _ _ (R2aAbs.leq K O _ _ ?_) (O.le_trans _ _ _ t (R2aAbs.leq K O _ _ ?_))
            · rw [show cN K 1 = K.add K.one K.zero from rfl]
              lib_ring
            · unfold yy
              rw [show cN K 1 = K.add K.one K.zero from rfl]
              lib_ring

theorem tm_comm (y : Nat → R) (m j k : Nat) : tm K y m j k = tm K y m k j := by
  unfold tm
  rw [L1Full.cg_comm]
  lib_ring

theorem pre_congr (f g : Nat → R) (h : ∀ j, f j = g j) : ∀ j, pre K f j = pre K g j
  | 0 => rfl
  | j + 1 => h j

include h1 hu0 hr0 hu hμ hT hP H1 H2 H3 in
theorem pt (j k : Nat) :
    O.le (K.mul (K.mul (cN K 2) (K.mul (K.add K.one μ) (cN K (n + 1)))) (tm K (yy K u) (n + 1) j k))
      (K.mul (K.mul (cN K (n + 2)) T) (K.add (pre K (fun i => tm K (yy K u) n i k) j) (pre K (tm K (yy K u) n j) k))) := by
  cases Nat.le_total j k with
  | inl h => exact pt0 K O h1 u r hu0 hr0 hu n B μ T P hμ hT hP H1 H2 H3 j k h
  | inr h =>
    have t := pt0 K O h1 u r hu0 hr0 hu n B μ T P hμ hT hP H1 H2 H3 k j h
    rw [tm_comm K (yy K u) (n + 1) k j, pre_congr K _ _ (fun i => tm_comm K (yy K u) n i j) k,
      pre_congr K _ _ (fun i => tm_comm K (yy K u) n k i) j] at t
    refine O.le_trans _ _ _ t (R2aAbs.leq K O _ _ ?_)
    show K.mul _ (K.add (pre K (tm K (yy K u) n j) k) (pre K (fun i => tm K (yy K u) n i k) j)) = _
    lib_ring

include h1 hu0 hr0 hu hμ hT hP H1 H2 H3 in
/-- **the row with the gain 1 + μ** -/
theorem row_gain (h10 : K.one ≠ K.zero) (N : Nat) :
    O.le (K.mul (K.mul (K.add K.one μ) (cN K (n + 1))) (dbl K (yy K u) N (n + 1))) (K.mul (K.mul (cN K (n + 2)) T) (dbl K (yy K u) N n)) := by
  have C2 := O.mul_nonneg _ _ (B2Box.cN_nn K O h1 (n + 2)) hT.1
  have s := SS_mono K O _ _ N (pt K O h1 u r hu0 hr0 hu n B μ T P hμ hT hP H1 H2 H3)
  rw [SS_mul, SS_mul, SS_add] at s
  have a := O.mul_nonneg _ _ C2 (UVRec.to_sub K O _ _ (SS_left K O _ (tm_nn K O h1 u hu0 n) N))
  have b := O.mul_nonneg _ _ C2 (UVRec.to_sub K O _ _ (SS_right K O _ (tm_nn K O h1 u hu0 n) N))
  apply VThetaLo.le_of_sub_nn K O
  apply B2Box.nn_cancel K O (cN K 2) _ (B2Box.pos_succ K O h1 h10 1)
  refine O.le_trans _ _ _ (UVRec.nn_add K O _ _ (UVRec.nn_add K O _ _ (UVRec.to_sub K O _ _ s) a) b) (R2aAbs.leq K O _ _ ?_)
  unfold dbl
  generalize SS K (tm K (yy K u) (n + 1)) N = S1
  generalize SS K (tm K (yy K u) n) N = S0
  generalize SS K (fun j k => pre K (fun i => tm K (yy K u) n i k) j) N = SL
  generalize SS K (fun j k => pre K (tm K (yy K u) n j) k) N = SR
  generalize cN K (n + 1) = p
  generalize cN K (n + 2) = q
  unfold cN
  ring_z

end row

/-! ## the coefficients of a list product -/

theorem dbl_ext (y z : Nat → R) (N n : Nat) (h : ∀ j, j < N → y j = z j) : dbl K y N n = dbl K z N n := by
  have cg_lt : ∀ (f g : Nat → R) M, (∀ j, j < M → f j = g j) → QBinom.sumN K f M = QBinom.sumN K g M := by
    intro f g M
    induction M with
    | zero => intro _; rfl
    | succ M ih =>
      intro hM
      show K.add (QBinom.sumN K f M) (f M) = K.add (QBinom.sumN K g M) (g M)
      rw [ih (fun j hj => hM j (Nat.lt_succ_of_lt hj)), hM M (Nat.lt_succ_self M)]
  unfold dbl SS
  refine cg_lt _ _ N (fun j hj => cg_lt _ _ N (fun k hk => ?_))
  unfold tm
  rw [h j hj, h k hk]

theorem cgc_dbl (X : List R) (M n : Nat) (hX : X.length = M + 1) : MigdalCone.cgc K X X n = dbl K (co K X) (M + 1) n := by
  rw [OneStep.cgc_sum K X X M n hX]
  unfold dbl SS
  refine sum_congr K _ _ (fun j => ?_) (M + 1)
  unfold CgWindow.Psi
  rw [TripleA.dot_sumN, hX, ← QBinom.sumN_mul K]
  refine sum_congr K _ _ (fun k => ?_) (M + 1)
  unfold tm
  rw [Nat.zero_add]
  lib_ring

end TwoParent

#print axioms TwoParent.hmean
#print axioms TwoParent.one_par
#print axioms TwoParent.two_par
#print axioms TwoParent.sum_pre
#print axioms TwoParent.SS_left
#print axioms TwoParent.SS_right
#print axioms TwoParent.pt0
#print axioms TwoParent.pt
#print axioms TwoParent.row_gain
#print axioms TwoParent.dbl_ext
#print axioms TwoParent.cgc_dbl
