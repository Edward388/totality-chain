/-
  ym/MKSplit — T45, MK-dec: the gain of one product split into a heat-kernel part and an extra part.
  B = T(P0²; P0⁴)² (product of the heat list), A = T(P²; P0⁴)² for P ≤ P0, w(n) = 2n+3 for n ≤ L and 2L+3 beyond.
    HeatHalf   for every long enough N:  T(P0²; P0⁴)·T(P0²; P0⁴)  ≼_LR  T(η P0; P0²)          (one parameter only)
    Extra      A_{n+1} B_n P0^w(n) ≤ P^w(n) A_n B_{n+1} for every P ≤ P0, every long enough N, every n
    rs_pow     P0^w(n) r_n(ηP) = P^w(n) r_n(ηP0) for the u-ratios of the two-slope lists
    half_split HeatHalf ∧ Extra ⇒ MKHalf.HalfGain
  Status: HeatHalf and Extra are hypotheses (open); double-precision runs support both for L ≥ 2/√s0
  (work/cert/A/mkdec/halfgain.py), and show that Extra can fail for shorter L.  Lean 4 core only, no axioms.
-/
import ym.MKHalf

namespace MKSplit

open YMChain LinkIntegral SU2Char UVRec HeatPair MKDecFlow MKHalf

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

/-- the weight w(n): 2n + 3 up to L, 2L + 3 beyond -/
def wt : Nat → Nat → Nat
  | 0, _ => 3
  | _ + 1, 0 => 3
  | L + 1, k + 1 => wt L k + 2

/-- **the strict gain of one heat-kernel product** (hypothesis) -/
def HeatHalf (F : OField.OF K O) (P0 : R) (L : Nat) (η : R) : Prop :=
  ∀ N : Nat, L ≤ N → FlowAll.Long K O (K.mul P0 P0) (N + 1) →
    FlowCmp.Below K O (L1Full.prodL K (T K (f4 K P0) L (K.mul P0 P0) N) (N + 1)) (T K (K.mul P0 P0) L (K.mul η P0) (2 * N + 2))

/-- **the extra gain for P ≤ P0 is nonnegative** (hypothesis) -/
def Extra (P0 : R) (L : Nat) : Prop :=
  ∀ (P : R) (N : Nat), O.le K.zero P → P ≠ K.zero → O.le P P0 → L ≤ N → FlowAll.Long K O (K.mul P0 P0) (N + 1) → ∀ n,
    O.le (K.mul (K.mul (co K (L1Full.prodL K (T K (f4 K P0) L (K.mul P P) N) (N + 1)) (n + 1))
        (co K (L1Full.prodL K (T K (f4 K P0) L (K.mul P0 P0) N) (N + 1)) n)) (pwR K P0 (wt L n)))
      (K.mul (pwR K P (wt L n)) (K.mul (co K (L1Full.prodL K (T K (f4 K P0) L (K.mul P P) N) (N + 1)) n)
        (co K (L1Full.prodL K (T K (f4 K P0) L (K.mul P0 P0) N) (N + 1)) (n + 1))))

theorem wt0 : ∀ L, wt L 0 = 3
  | 0 => rfl
  | _ + 1 => rfl

/-- the weight grows by 2 exactly where the ratio-of-ratios is the first value -/
theorem wt_step : ∀ L k, (wt L (k + 1) = wt L k + 2 ∧ ∀ a b : R, MonoRef.step a b L k = a) ∨
    (wt L (k + 1) = wt L k ∧ ∀ a b : R, MonoRef.step a b L k = b)
  | 0, _ => Or.inr ⟨rfl, fun _ _ => rfl⟩
  | L + 1, 0 => Or.inl ⟨congrArg (fun t => t + 2) (wt0 L), fun _ _ => rfl⟩
  | L + 1, k + 1 => by
    cases wt_step L k with
    | inl h => exact Or.inl ⟨congrArg (fun t => t + 2) h.1, h.2⟩
    | inr h => exact Or.inr ⟨congrArg (fun t => t + 2) h.1, h.2⟩

/-- the u-ratios of T b L p N -/
def rT (b : R) (L : Nat) (p : R) : Nat → R := MonoRef.rs K (K.mul (K.mul p p) p) (MonoRef.step (K.mul p p) b L)

/-- **the u-ratios scale with the weight** -/
theorem rs_pow (b : R) (L : Nat) (p q η : R) : ∀ n,
    K.mul (pwR K q (wt L n)) (rT K b L (K.mul η p) n) = K.mul (pwR K p (wt L n)) (rT K b L (K.mul η q) n)
  | 0 => by
    rw [wt0]
    show K.mul (K.mul (K.mul (K.mul K.one q) q) q) (K.mul (K.mul (K.mul η p) (K.mul η p)) (K.mul η p))
      = K.mul (K.mul (K.mul (K.mul K.one p) p) p) (K.mul (K.mul (K.mul η q) (K.mul η q)) (K.mul η q))
    lib_ring
  | n + 1 => by
    have ih := rs_pow b L p q η n
    show K.mul (pwR K q (wt L (n + 1))) (K.mul (MonoRef.step (K.mul (K.mul η p) (K.mul η p)) b L n) (rT K b L (K.mul η p) n))
      = K.mul (pwR K p (wt L (n + 1))) (K.mul (MonoRef.step (K.mul (K.mul η q) (K.mul η q)) b L n) (rT K b L (K.mul η q) n))
    cases wt_step (R := R) L n with
    | inl h =>
      rw [h.1, h.2, h.2]
      show K.mul (K.mul (K.mul (pwR K q (wt L n)) q) q) (K.mul (K.mul (K.mul η p) (K.mul η p)) (rT K b L (K.mul η p) n))
        = K.mul (K.mul (K.mul (pwR K p (wt L n)) p) p) (K.mul (K.mul (K.mul η q) (K.mul η q)) (rT K b L (K.mul η q) n))
      generalize rT K b L (K.mul η p) n = a at ih ⊢
      generalize rT K b L (K.mul η q) n = c at ih ⊢
      generalize pwR K q (wt L n) = u at ih ⊢
      generalize pwR K p (wt L n) = v at ih ⊢
      rw [show K.mul (K.mul (K.mul u q) q) (K.mul (K.mul (K.mul η p) (K.mul η p)) a)
          = K.mul (K.mul (K.mul (K.mul η p) (K.mul η p)) (K.mul q q)) (K.mul u a) by lib_ring, ih]
      lib_ring
    | inr h =>
      rw [h.1, h.2, h.2]
      generalize rT K b L (K.mul η p) n = a at ih ⊢
      generalize rT K b L (K.mul η q) n = c at ih ⊢
      generalize pwR K q (wt L n) = u at ih ⊢
      generalize pwR K p (wt L n) = v at ih ⊢
      rw [show K.mul u (K.mul b a) = K.mul b (K.mul u a) by lib_ring, ih]
      lib_ring

/-- the coefficients of T b L p N inside the list -/
theorem co_in (b : R) (L : Nat) (p : R) (N k : Nat) (hk : k < N + 3) :
    co K (T K b L p N) k = K.mul (cN K (k + 1)) (MonoRef.us K (rT K b L p) k) := by
  rw [co_T, MonoRef.cut_lt K _ _ _ hk]
  rfl

/-- **U_{n+1} V_n P0^w = V_{n+1} U_n P^w** for U = T(ηP), V = T(ηP0) -/
theorem uv_pow (b : R) (L : Nat) (p q η : R) (N n : Nat) (hn : n + 1 < N + 3) :
    K.mul (K.mul (co K (T K b L (K.mul η p) N) (n + 1)) (co K (T K b L (K.mul η q) N) n)) (pwR K q (wt L n))
      = K.mul (K.mul (co K (T K b L (K.mul η q) N) (n + 1)) (co K (T K b L (K.mul η p) N) n)) (pwR K p (wt L n)) := by
  have h := rs_pow K b L p q η n
  rw [co_in K b L _ N _ hn, co_in K b L _ N _ hn, co_in K b L _ N _ (Nat.lt_of_succ_lt hn), co_in K b L _ N _ (Nat.lt_of_succ_lt hn)]
  show K.mul (K.mul (K.mul (cN K (n + 1 + 1)) (K.mul (rT K b L (K.mul η p) n) (MonoRef.us K (rT K b L (K.mul η p)) n))) _) _
    = K.mul (K.mul (K.mul (cN K (n + 1 + 1)) (K.mul (rT K b L (K.mul η q) n) (MonoRef.us K (rT K b L (K.mul η q)) n))) _) _
  generalize rT K b L (K.mul η p) n = a at h ⊢
  generalize rT K b L (K.mul η q) n = c at h ⊢
  generalize pwR K q (wt L n) = u at h ⊢
  generalize pwR K p (wt L n) = v at h ⊢
  generalize MonoRef.us K (rT K b L (K.mul η p)) n = x
  generalize MonoRef.us K (rT K b L (K.mul η q)) n = y
  generalize cN K (n + 1 + 1) = d
  generalize cN K (n + 1) = e
  rw [show K.mul (K.mul (K.mul d (K.mul a x)) (K.mul e y)) u = K.mul (K.mul (K.mul d e) (K.mul x y)) (K.mul u a) by lib_ring, h]
  lib_ring

/-- the ratio form gives the LR inequality -/
theorem lr_below (X Y : List R) (hY : ∀ k, O.le K.zero (co K Y k)) (h : FlowCmp.Below K O X Y) (n : Nat) :
    O.le (K.mul (co K X (n + 1)) (co K Y n)) (K.mul (co K X n) (co K Y (n + 1))) := by
  obtain ⟨g, gd, gn, gx⟩ := h
  rw [gx n, gx (n + 1)]
  exact of_cert K O _ _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ (hY n) (hY (n + 1))) (to_sub K O _ _ (gd n))) (by lib_ring)

/-- **the split** -/
theorem half_split (F : OField.OF K O) (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (P0 η : R) (L : Nat)
    (hP0 : O.le K.zero P0) (hP0n : P0 ≠ K.zero) (hP1 : O.le P0 K.one) (hd : YMChain.Pos K O (K.add K.one (K.neg (K.mul P0 P0))))
    (hη : O.le K.zero η) (hηn : η ≠ K.zero) (hη1 : O.le η K.one)
    (hH : HeatHalf K O F P0 L η) (hE : Extra K O P0 L) : HalfGain K O F P0 L η := by
  intro P N hP hPn hPP hLN hl
  have b0 := O.mul_nonneg _ _ hP0 hP0
  have b1 := mul_le_one K O h1 _ _ hP0 hP1 hP1
  have s1 := long_sq K O h1 _ b0 hd
  have up : N + 1 ≤ 2 * N + 2 + 1 := Nat.succ_le_succ (Nat.le_trans (Nat.le_add_right N (N + 2)) (Nat.le_of_eq (by lib_nat)))
  have hl2 := FlowAll.long_mono K O h1 _ hd _ _ up hl
  have hL2 := Nat.le_trans hLN (Nat.le_of_succ_le_succ up)
  have shr : ∀ x : R, O.le K.zero x → O.le (K.mul η x) x := fun x hx =>
    O.le_trans _ _ _ (mul_mono K O η K.one x x hη hx hη1 (O.le_refl _)) (TripleE.le_of_eq' K O _ _ (by lib_ring))
  have ⟨gX, _⟩ := t_good K O F h1 h10 (K.mul P0 P0) (K.mul P P) L N (O.mul_nonneg _ _ hP hP) (FlowStep.mul_ne K O F h10 _ _ hPn hPn)
    (mul_mono K O P P0 P P0 hP hP0 hPP hPP) b1 hLN (s1.2 _ hl)
  have ⟨gY, _⟩ := t_good K O F h1 h10 (K.mul P0 P0) (K.mul P0 P0) L N b0 (FlowStep.mul_ne K O F h10 _ _ hP0n hP0n)
    (O.le_refl _) b1 hLN (s1.2 _ hl)
  have ⟨gU, _⟩ := t_good K O F h1 h10 P0 (K.mul η P) L (2 * N + 2) (O.mul_nonneg _ _ hη hP) (FlowStep.mul_ne K O F h10 _ _ hηn hPn)
    (O.le_trans _ _ _ (shr P hP) hPP) hP1 hL2 hl2
  have ⟨gV, _⟩ := t_good K O F h1 h10 P0 (K.mul η P0) L (2 * N + 2) (O.mul_nonneg _ _ hη hP0) (FlowStep.mul_ne K O F h10 _ _ hηn hP0n)
    (shr P0 hP0) hP1 hL2 hl2
  have gA : L1Full.Good K O (L1Full.prodL K (T K (f4 K P0) L (K.mul P P) N) (N + 1)) :=
    L1Full.Good_prod K O _ gX (N + 1) (len_T K _ _ _ _) F
  have gB : L1Full.Good K O (L1Full.prodL K (T K (f4 K P0) L (K.mul P0 P0) N) (N + 1)) :=
    L1Full.Good_prod K O _ gY (N + 1) (len_T K _ _ _ _) F
  have lA : (L1Full.prodL K (T K (f4 K P0) L (K.mul P P) N) (N + 1)).length = 2 * N + 2 + 3 := HeatSecondStep.len_prodL K _ _
  have lB : (L1Full.prodL K (T K (f4 K P0) L (K.mul P0 P0) N) (N + 1)).length = 2 * N + 2 + 3 := HeatSecondStep.len_prodL K _ _
  have lU : (T K (K.mul P0 P0) L (K.mul η P) (2 * N + 2)).length = 2 * N + 2 + 3 := len_T K _ _ _ _
  have lV : (T K (K.mul P0 P0) L (K.mul η P0) (2 * N + 2)).length = 2 * N + 2 + 3 := len_T K _ _ _ _
  refine FlowCmp.ratio_formB K O F _ _ (2 * N + 2 + 3) lA lU gU gA.1 ?_
  intro n
  cases Nat.lt_or_ge (n + 1) (2 * N + 2 + 3) with
  | inr h =>
    rw [HeatLR.co_out K (L1Full.prodL K (T K (f4 K P0) L (K.mul P P) N) (N + 1)) (n + 1) (by rw [lA]; exact h)]
    exact O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ (by lib_ring)) (O.mul_nonneg _ _ (gA.1 n) (gU.1 (n + 1)))
  | inl h =>
    have hn := Nat.lt_of_succ_lt h
    have e := hE P N hP hPn hPP hLN hl n
    have v := lr_below K O _ _ gV.1 (hH N hLN hl) n
    have c := uv_pow K (K.mul P0 P0) L P P0 η (2 * N + 2) n h
    have Bn := gB.1 n
    have Bne := gB.2.1 n (by rw [lB]; exact hn)
    have Vn := gV.1 n
    have Vne := gV.2.1 n (by rw [lV]; exact hn)
    have An := gA.1 n
    have Un := gU.1 n
    have q0 := AreaLower.pw_nn K O P0 hP0 h1 (wt L n)
    have p0 := AreaLower.pw_nn K O P hP h1 (wt L n)
    have qne : ∀ j, pwR K P0 j ≠ K.zero := by
      intro j
      induction j with
      | zero => exact h10
      | succ j ih => exact FlowStep.mul_ne K O F h10 _ _ ih hP0n
    have qn := qne (wt L n)
    generalize co K (L1Full.prodL K (T K (f4 K P0) L (K.mul P P) N) (N + 1)) (n + 1) = A' at e ⊢
    generalize co K (L1Full.prodL K (T K (f4 K P0) L (K.mul P P) N) (N + 1)) n = A at e An ⊢
    generalize co K (L1Full.prodL K (T K (f4 K P0) L (K.mul P0 P0) N) (N + 1)) (n + 1) = B' at e v
    generalize co K (L1Full.prodL K (T K (f4 K P0) L (K.mul P0 P0) N) (N + 1)) n = B at e v Bn Bne
    generalize co K (T K (K.mul P0 P0) L (K.mul η P) (2 * N + 2)) (n + 1) = U' at c ⊢
    generalize co K (T K (K.mul P0 P0) L (K.mul η P) (2 * N + 2)) n = U at c Un ⊢
    generalize co K (T K (K.mul P0 P0) L (K.mul η P0) (2 * N + 2)) (n + 1) = V' at v c
    generalize co K (T K (K.mul P0 P0) L (K.mul η P0) (2 * N + 2)) n = V at v c Vn Vne
    generalize pwR K P0 (wt L n) = q at e c q0 qn
    generalize pwR K P (wt L n) = p at e c p0
    apply GridQ.cancel K O F (K.mul q (K.mul B V)) _ _ (O.mul_nonneg _ _ q0 (O.mul_nonneg _ _ Bn Vn))
      (FlowStep.mul_ne K O F h10 _ _ qn (FlowStep.mul_ne K O F h10 _ _ Bne Vne))
    have s1 := O.mul_le_mul_right _ _ _ e (O.mul_nonneg _ _ Un Vn)
    have s2 := O.mul_le_mul_right _ _ _ v (O.mul_nonneg _ _ p0 (O.mul_nonneg _ _ An Un))
    have fin : K.mul (K.mul B V') (K.mul p (K.mul A U)) = K.mul (K.mul A B) (K.mul (K.mul U' V) q) := by
      rw [c]
      lib_ring
    rw [fin] at s2
    refine O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ ?_) (O.le_trans _ _ _ s1 (O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ ?_)
      (O.le_trans _ _ _ s2 (TripleE.le_of_eq' K O _ _ ?_))))
    · lib_ring
    · lib_ring
    · lib_ring

end MKSplit

#print axioms MKSplit.wt0
#print axioms MKSplit.wt_step
#print axioms MKSplit.rs_pow
#print axioms MKSplit.co_in
#print axioms MKSplit.uv_pow
#print axioms MKSplit.lr_below
#print axioms MKSplit.half_split
