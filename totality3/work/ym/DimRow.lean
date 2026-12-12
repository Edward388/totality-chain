/-
  ym/DimRow — T45, G44 (A, nonincreasing half): the CG row sums of the dimension list d_k = k + 1 are
  Ψ^d_t(j) = (j+1)(t+1), so Σ_k (k+1) Ψ^X_t(k) = (t+1) Σ_j (j+1) X_j. Lean 4 core only, no axioms.
-/
import ym.DecVV

namespace DimRow

open YMChain LinkIntegral SU2Char QBinom HeatPair

variable {R : Type} (K : DetChain.CRing R)

theorem arith (c : Nat) : ∀ l, sumN K (fun i => cN K (c + 2 * i + 1)) l = cN K (l * (c + l))
  | 0 => by show K.zero = cN K (0 * (c + 0)); rw [Nat.zero_mul]; rfl
  | l + 1 => by
    show K.add (sumN K (fun i => cN K (c + 2 * i + 1)) l) (cN K (c + 2 * l + 1)) = _
    rw [arith c l, ← cN_add, show l * (c + l) + (c + 2 * l + 1) = (l + 1) * (c + (l + 1)) by lib_nat]

theorem P_congr2 (f g : Nat → R) (c : Nat) : ∀ l, (∀ j, j + 2 ≤ c + 2 * l → f j = g j) → Window.P K f c l = Window.P K g c l
  | 0, _ => rfl
  | l + 1, h => by
    rw [Window.P_succ, Window.P_succ, P_congr2 f g c l (fun j hj => h j (Nat.le_trans hj (by
      rw [show c + 2 * (l + 1) = c + 2 * l + 2 by lib_nat]; exact Nat.le_add_right _ _))),
      h (c + 2 * l) (by rw [show c + 2 * (l + 1) = c + 2 * l + 2 by lib_nat]; exact Nat.le_refl _)]

/-- the dimension list cut at N -/
def dims (N : Nat) : List R := ListRow.listF (fun k => cN K (k + 1)) 0 N

theorem P_dims (N c l : Nat) (h : c + 2 * l ≤ N + 1) :
    Window.P K (co K (dims K N)) c l = cN K (l * (c + l)) := by
  rw [P_congr2 K _ (fun k => cN K (k + 1)) c l (fun j hj => by
    unfold dims; rw [ListRow.co_listF K _ N 0 j (Nat.lt_of_succ_le (Nat.le_of_succ_le_succ (Nat.le_trans hj h))), Nat.zero_add])]
  unfold Window.P
  rw [sumN_ext K _ (fun i => cN K (c + 2 * i + 1)) (fun i => rfl)]
  exact arith K c l

/-- **Ψ^d_t(j) = (j+1)(t+1)** for a long enough dimension list -/
theorem Psi_dims (N j t : Nat) (h : j + t + 1 ≤ N) : CgWindow.Psi K (dims K N) j t = cN K ((j + 1) * (t + 1)) := by
  cases Nat.lt_or_ge j t with
  | inl hl =>
    have ⟨e, he⟩ := L1Zero.ex_add j t (Nat.le_of_lt hl)
    subst he
    rw [CgWindow.Psi_lo, P_dims K N e (j + 1) (by
      rw [show e + 2 * (j + 1) = j + (j + e) + 1 + 1 by lib_nat]; exact Nat.succ_le_succ h)]
    rw [show (j + 1) * (e + (j + 1)) = (j + 1) * (j + e + 1) by lib_nat]
  | inr hg =>
    have ⟨d, hd⟩ := L1Zero.ex_add t j hg
    subst hd
    rw [CgWindow.Psi_hi, P_dims K N d (t + 1) (by
      rw [show d + 2 * (t + 1) = t + d + t + 1 + 1 by lib_nat]; exact Nat.succ_le_succ h)]
    rw [show (t + 1) * (d + (t + 1)) = (t + d + 1) * (t + 1) by lib_nat]

/-- **dimension sum**: Σ_{k<N} (k+1) Ψ^X_t(k) = (t+1) Σ_j (j+1) X_j  (N ≥ |X| + t) -/
theorem dimsum (X : List R) (M t N : Nat) (hX : X.length = M + 2) (hN : M + 1 + t + 1 ≤ N) :
    sumN K (fun k => K.mul (cN K (k + 1)) (CgWindow.Psi K X k t)) N
      = K.mul (cN K (t + 1)) (sumN K (fun j => K.mul (co K X j) (cN K (j + 1))) (M + 2)) := by
  have e1 : ∀ k, K.mul (cN K (k + 1)) (CgWindow.Psi K X k t)
      = sumN K (fun j => K.mul (co K X j) (K.mul (cN K (k + 1)) (cN K (Fusion.cg j k t)))) (M + 2) := fun k => by
    show K.mul (cN K (k + 1)) (dot K 0 X (fun j => cN K (Fusion.cg k j t))) = _
    rw [TripleA.dot_sumN, hX, ← sumN_mul]
    exact sumN_ext K _ _ (fun j => by rw [Nat.zero_add, L1Full.cg_comm]; lib_ring) _
  rw [sumN_ext K _ _ e1 N, ← AbelLR.sum_swap]
  have e2 : ∀ j, j < M + 2 → sumN K (fun k => K.mul (co K X j) (K.mul (cN K (k + 1)) (cN K (Fusion.cg j k t)))) N
      = K.mul (cN K (t + 1)) (K.mul (co K X j) (cN K (j + 1))) := fun j hj => by
    rw [sumN_mul]
    have ps := Psi_dims K N j t (Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.le_of_lt_succ hj) t) 1) hN)
    have : CgWindow.Psi K (dims K N) j t = sumN K (fun k => K.mul (cN K (k + 1)) (cN K (Fusion.cg j k t))) N := by
      show dot K 0 (dims K N) (fun k => cN K (Fusion.cg j k t)) = _
      rw [TripleA.dot_sumN, show (dims K N).length = N from OneStep.len_listF _ N 0]
      exact HalfRatio.sum_congr K _ _ N (fun k hk => by
        rw [Nat.zero_add]; unfold dims; rw [ListRow.co_listF K _ N 0 k hk, Nat.zero_add])
    rw [← this, ps, SU2CharExp.cN_mul]; lib_ring
  rw [HalfRatio.sum_congr K _ _ (M + 2) e2, sumN_mul]

variable (O : ORing K)

theorem cN_pos (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (k : Nat) : cN K (k + 1) ≠ K.zero := by
  intro e
  have lo : O.le K.one (cN K (k + 1)) := by
    rw [cN_add, SU2CharExp.cN_one]
    have := O.add_le_add _ _ _ _ (SU2CharExp.cN_nn K O h1 k) (O.le_refl K.one)
    rw [show K.add K.zero K.one = K.one by lib_ring] at this; exact this
  rw [e] at lo; exact h10 (O.le_antisymm _ _ lo h1)

/-- **the product keeps a = c/(n+1) nonincreasing**: X v-good with X_{k+1}(k+1) ≤ X_k(k+2) ⇒ same for c = X·X -/
theorem prod_anoninc (F : OField.OF K O) (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (X : List R)
    (hXg : L1Full.Good K O X) (M : Nat) (hX : X.length = M + 2)
    (ha : ∀ k, O.le (K.mul (co K X (k + 1)) (cN K (k + 1))) (K.mul (co K X k) (cN K (k + 2)))) (n : Nat) :
    O.le (K.mul (MigdalCone.cgc K X X (n + 1)) (cN K (n + 1))) (K.mul (MigdalCone.cgc K X X n) (cN K (n + 2))) := by
  have ⟨hb, hpos, _, _⟩ := hXg
  let y := fun k => cN K (k + 1)
  have hy : ∀ k, O.le K.zero (y k) := fun k => SU2CharExp.cN_nn K O h1 _
  have hyne : ∀ k, y k ≠ K.zero := fun k => cN_pos K O h1 h10 k
  let g := fun k => K.mul (co K X k) (F.inv (y k))
  have hg0 : ∀ k, O.le K.zero (g k) := fun k => O.mul_nonneg _ _ (hb k) (F.inv_pos _ (hy k) (hyne k))
  have gy : ∀ k, K.mul (y k) (g k) = co K X k := fun k => by
    show K.mul (y k) (K.mul (co K X k) (F.inv (y k))) = _
    rw [show K.mul (y k) (K.mul (co K X k) (F.inv (y k))) = K.mul (co K X k) (K.mul (y k) (F.inv (y k))) by lib_ring, F.mul_inv _ (hyne k)]; lib_ring
  have hg : ∀ k, O.le (g (k + 1)) (g k) := fun k => by
    have t := O.mul_le_mul_right _ _ _ (ha k) (O.mul_nonneg _ _ (F.inv_pos _ (hy k) (hyne k)) (F.inv_pos _ (hy (k + 1)) (hyne (k + 1))))
    have e1 : K.mul (K.mul (co K X (k + 1)) (cN K (k + 1))) (K.mul (F.inv (y k)) (F.inv (y (k + 1)))) = g (k + 1) := by
      show _ = K.mul (co K X (k + 1)) (F.inv (y (k + 1)))
      rw [show K.mul (K.mul (co K X (k + 1)) (cN K (k + 1))) (K.mul (F.inv (y k)) (F.inv (y (k + 1))))
        = K.mul (K.mul (co K X (k + 1)) (F.inv (y (k + 1)))) (K.mul (y k) (F.inv (y k))) by show _ = K.mul _ (K.mul (cN K (k + 1)) _); lib_ring,
        F.mul_inv _ (hyne k)]; lib_ring
    rw [show k + 2 = k + 1 + 1 from rfl] at t
    have e2 : K.mul (K.mul (co K X k) (cN K (k + 1 + 1))) (K.mul (F.inv (y k)) (F.inv (y (k + 1)))) = g k := by
      show _ = K.mul (co K X k) (F.inv (y k))
      rw [show K.mul (K.mul (co K X k) (cN K (k + 1 + 1))) (K.mul (F.inv (y k)) (F.inv (y (k + 1))))
        = K.mul (K.mul (co K X k) (F.inv (y k))) (K.mul (y (k + 1)) (F.inv (y (k + 1)))) by show _ = K.mul _ (K.mul (cN K (k + 1 + 1)) _); lib_ring,
        F.mul_inv _ (hyne (k + 1))]; lib_ring
    rw [e1, e2] at t; exact t
  have os := L1Full.one_step_gen K O F X hXg (n + M + 2) n (by rw [hX]; exact Nat.le_of_eq (by lib_nat)) y g hy hg hg0
  -- Σ (y Ψ_t) g = c_t
  have cg_eq : ∀ t, sumN K (fun k => K.mul (K.mul (y k) (CgWindow.Psi K X k t)) (g k)) (n + M + 2 + 1) = MigdalCone.cgc K X X t := fun t => by
    rw [OneStep.cgc_sum K X X (M + 1) t hX, show n + M + 2 + 1 = (M + 1 + 1) + (n + 1) by lib_nat, OneFactor.sum_split]
    rw [HalfRatio.sum_congr K _ (fun j => K.mul (co K X j) (CgWindow.Psi K X j t)) (M + 1 + 1) (fun k _ => by
      show K.mul (K.mul (y k) _) (g k) = _
      rw [show K.mul (K.mul (y k) (CgWindow.Psi K X k t)) (g k) = K.mul (K.mul (y k) (g k)) (CgWindow.Psi K X k t) by lib_ring, gy])]
    have tail : sumN K (fun j => K.mul (K.mul (y (M + 1 + 1 + j)) (CgWindow.Psi K X (M + 1 + 1 + j) t)) (g (M + 1 + 1 + j))) (n + 1) = K.zero := by
      rw [HalfRatio.sum_congr K _ (fun _ => K.zero) (n + 1) (fun j _ => by
        rw [show K.mul (K.mul (y (M + 1 + 1 + j)) (CgWindow.Psi K X (M + 1 + 1 + j) t)) (g (M + 1 + 1 + j))
          = K.mul (K.mul (y (M + 1 + 1 + j)) (g (M + 1 + 1 + j))) (CgWindow.Psi K X (M + 1 + 1 + j) t) by lib_ring, gy,
          HeatLR.co_out K X _ (by rw [hX]; exact Nat.le_add_right _ _)]; lib_ring)]
      have : ∀ N, sumN K (fun _ => (K.zero : R)) N = K.zero := by
        intro N; induction N with
        | zero => rfl
        | succ N ih => show K.add _ K.zero = K.zero; rw [ih]; lib_ring
      exact this _
    rw [tail]; lib_ring
  have dn := dimsum K X M n (n + M + 2 + 1) hX (by rw [show n + M + 2 + 1 = M + 1 + n + 1 + 1 by lib_nat]; exact Nat.le_succ _)
  have dn1 := dimsum K X M (n + 1) (n + M + 2 + 1) hX (by rw [show n + M + 2 + 1 = M + 1 + (n + 1) + 1 by lib_nat]; exact Nat.le_refl _)
  have ey : ∀ t, sumN K (fun k => K.mul (y k) (CgWindow.Psi K X k t)) (n + M + 2 + 1) = sumN K (fun k => K.mul (cN K (k + 1)) (CgWindow.Psi K X k t)) (n + M + 2 + 1) := fun t => rfl
  rw [cg_eq, cg_eq, ey, ey, dn, dn1] at os
  -- cancel E = Σ X_j (j+1) > 0
  have hE : O.le K.zero (sumN K (fun j => K.mul (co K X j) (cN K (j + 1))) (M + 2)) :=
    OneFactor.sum_nn K O _ (fun j => O.mul_nonneg _ _ (hb j) (hy j)) _
  have hEne : sumN K (fun j => K.mul (co K X j) (cN K (j + 1))) (M + 2) ≠ K.zero := by
    have lo := L1Full.term_le_sum K O (fun j => K.mul (co K X j) (cN K (j + 1))) (fun j => O.mul_nonneg _ _ (hb j) (hy j)) (M + 2) 0 (Nat.zero_lt_succ _)
    exact L1Full.ne_of_ge K O _ _ (O.mul_nonneg _ _ (hb 0) (hy 0)) lo (fun z =>
      hpos 0 (by rw [hX]; exact Nat.zero_lt_succ _) (O.pos_mul_eq_zero _ _ (hy 0) (hyne 0) (by rw [K.mul_comm]; exact z)))
  rw [show n + 2 = n + 1 + 1 from rfl]
  apply GridQ.cancel K O F _ _ _ hE hEne
  refine O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ ?_) (O.le_trans _ _ _ os (TripleE.le_of_eq' K O _ _ ?_)) <;> lib_ring

/-- **the decimated list in the (n+1)a⁴ form**: co(decM Y)_n = (n+1) a_n⁴ with a_n = Y_n/(n+1) -/
theorem decM_Yd (F : OField.OF K O) (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Y : List R) (n : Nat) :
    co K (MigdalCone.decM K O F 0 Y) n
      = K.mul (cN K (n + 1)) (K.mul (K.mul (K.mul (co K Y n) (F.inv (cN K (n + 1)))) (K.mul (co K Y n) (F.inv (cN K (n + 1)))))
          (K.mul (K.mul (co K Y n) (F.inv (cN K (n + 1)))) (K.mul (co K Y n) (F.inv (cN K (n + 1)))))) := by
  rw [DecLR.co_decM, Nat.zero_add]
  have e := F.mul_inv _ (cN_pos K O h1 h10 n)
  show K.mul (K.mul (K.mul (K.mul (K.mul K.one (co K Y n)) (co K Y n)) (co K Y n)) (co K Y n))
      (K.mul (K.mul (K.mul K.one (F.inv (cN K (n + 1)))) (F.inv (cN K (n + 1)))) (F.inv (cN K (n + 1)))) = _
  generalize F.inv (cN K (n + 1)) = i at e ⊢
  generalize cN K (n + 1) = d at e ⊢
  have r : K.mul d (K.mul (K.mul (K.mul (co K Y n) i) (K.mul (co K Y n) i)) (K.mul (K.mul (co K Y n) i) (K.mul (co K Y n) i)))
      = K.mul (K.mul d i) (K.mul (K.mul (K.mul (K.mul (co K Y n) (co K Y n)) (co K Y n)) (co K Y n)) (K.mul (K.mul i i) i)) := by lib_ring
  rw [r, e]; lib_ring

/-- **decimation keeps the flow class (list form)**: with a_n = Y_n/(n+1) ≥ 0 nonincreasing and log-concave, if the
  coefficients of Y are v-monotone with the base condition then so are those of decM Y -/
theorem decM_good (F : OField.OF K O) (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Y : List R)
    (ha : ∀ n, O.le K.zero (K.mul (co K Y n) (F.inv (cN K (n + 1)))))
    (hdec : ∀ n, O.le (K.mul (co K Y (n + 1)) (F.inv (cN K (n + 1 + 1)))) (K.mul (co K Y n) (F.inv (cN K (n + 1)))))
    (hlc : ∀ n, O.le (K.mul (K.mul (co K Y n) (F.inv (cN K (n + 1)))) (K.mul (co K Y (n + 2)) (F.inv (cN K (n + 2 + 1)))))
      (K.mul (K.mul (co K Y (n + 1)) (F.inv (cN K (n + 1 + 1)))) (K.mul (co K Y (n + 1)) (F.inv (cN K (n + 1 + 1))))))
    (hv : ∀ m, HalfRatio.VV K O (co K Y) m)
    (hb : O.le (K.mul (co K Y 1) (co K Y 1)) (K.mul (K.add (co K Y 0) (co K Y 2)) (co K Y 0))) :
    (∀ m, HalfRatio.VV K O (co K (MigdalCone.decM K O F 0 Y)) m) ∧
      O.le (K.mul (co K (MigdalCone.decM K O F 0 Y) 1) (co K (MigdalCone.decM K O F 0 Y) 1))
        (K.mul (K.add (co K (MigdalCone.decM K O F 0 Y) 0) (co K (MigdalCone.decM K O F 0 Y) 2)) (co K (MigdalCone.decM K O F 0 Y) 0)) := by
  let a := fun n => K.mul (co K Y n) (F.inv (cN K (n + 1)))
  have ya : ∀ n, DecVV.Yd K a n = co K Y n := fun n => by
    show K.mul (cN K (n + 1)) (K.mul (co K Y n) (F.inv (cN K (n + 1)))) = co K Y n
    rw [show K.mul (cN K (n + 1)) (K.mul (co K Y n) (F.inv (cN K (n + 1)))) = K.mul (co K Y n) (K.mul (cN K (n + 1)) (F.inv (cN K (n + 1)))) by lib_ring,
      F.mul_inv _ (cN_pos K O h1 h10 n)]; lib_ring
  have hv' : ∀ m, HalfRatio.VV K O (DecVV.Yd K a) m := fun m => by
    unfold HalfRatio.VV; rw [ya, ya, ya, ya]; exact hv m
  have hb' : O.le (K.mul (DecVV.Yd K a 1) (DecVV.Yd K a 1)) (K.mul (K.add (DecVV.Yd K a 0) (DecVV.Yd K a 2)) (DecVV.Yd K a 0)) := by
    rw [ya, ya, ya]; exact hb
  have dg := DecVV.dec_good K O h1 h10 a ha hdec hlc hv' hb'
  have eq : ∀ n, co K (MigdalCone.decM K O F 0 Y) n = DecVV.Yd K (fun n => K.mul (K.mul (a n) (a n)) (K.mul (a n) (a n))) n :=
    fun n => decM_Yd K O F h1 h10 Y n
  refine ⟨fun m => ?_, ?_⟩
  · unfold HalfRatio.VV; rw [eq, eq, eq, eq]; exact dg.1 m
  · rw [eq, eq, eq]; exact dg.2

end DimRow

#print axioms DimRow.arith
#print axioms DimRow.Psi_dims
#print axioms DimRow.dimsum
#print axioms DimRow.prod_anoninc
#print axioms DimRow.decM_Yd
#print axioms DimRow.decM_good
#print axioms DimRow.P_congr2
#print axioms DimRow.P_dims
#print axioms DimRow.cN_pos
