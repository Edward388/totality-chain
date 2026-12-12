/-
  ym/VolumeMono — T45, cycle 26 (ℤ₂, any dimension): ⟨W⟩ is nondecreasing in the volume (free boundary conditions).

  Weights 1 + t U_q, 0 ≤ t ≤ 1, 1 ≠ 0. A larger volume is a longer plaquette list Q ++ P on the same links (links
  not touched by any plaquette or by the loop factor out of N and Z alike).
    gks_step        N_W(P) Z(q :: P) ≤ N_W(q :: P) Z(P)          (GKS II in the N, Z notation of StrongZ2)
    volume_mono     N_W(P) Z(Q ++ P) ≤ N_W(Q ++ P) Z(P),  i.e. ⟨W⟩_P ≤ ⟨W⟩_{Q ++ P}
  With WilsonBound (⟨W⟩ ≤ 1) and AreaLower (⟨W⟩ ≥ t^|S|): along any increasing sequence of volumes the expectations
  form a nondecreasing sequence in [t^|S|, 1]; over the reals it converges (the infinite-volume limit with free
  boundary conditions), and the limit keeps both bounds.

  Lean 4 core only, proofs by hand, no axioms.
-/
import ym.AreaLower

namespace VolumeMono

open YMChain LinkIntegral GKS StrongZ2 WilsonBound PlaqLower

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem gks_step (h1 : O.le K.zero K.one) (t : R) (ht0 : O.le K.zero t) (ht1 : O.le t K.one)
    (L : Nat) (p q : List Nat) (hp : p.length = L) (hq : q.length = L) (P : List (List Nat))
    (hP : ∀ r, memL r P → r.length = L) :
    O.le (K.mul (N K t L p P) (N K t L (zl L) (q :: P))) (K.mul (N K t L p (q :: P)) (N K t L (zl L) P)) := by
  have hPE : ∀ x, memL x (mapE K t P) → x.1.length = L ∧ O.le K.zero x.2.2 ∧ O.le x.2.2 x.2.1 := fun x hx =>
    match mem_mapE K t x P hx with
    | ⟨r, hr, er⟩ => by rw [er]; exact ⟨hP r hr, ht0, ht1⟩
  have m := GKS2.monotone_plaquette K O h1 L (mapE K t P) hPE p q hp hq K.one t ht0
  have eN : sumK K (fun c => K.mul (mono K p c) (prodQ' K (mapE K t P) c)) (bools L) = N K t L p P :=
    sumK_ext K _ _ (fun c => by rw [prodQ'_mapE]) _
  have eZ : sumK K (prodQ' K (mapE K t P)) (bools L) = N K t L (zl L) P :=
    sumK_ext K _ _ (fun c => by rw [prodQ'_mapE, mono_zl K L c, K.one_mul]) _
  have eN' : sumK K (fun c => K.mul (K.mul (mono K p c) (prodQ' K (mapE K t P) c)) (K.add K.one (K.mul t (mono K q c)))) (bools L)
      = N K t L p (q :: P) :=
    sumK_ext K _ _ (fun c => by
      rw [prodQ'_mapE, K.mul_assoc, K.mul_comm (prodQ K K.one t P c)]; rfl) _
  have eZ' : sumK K (fun c => K.mul (prodQ' K (mapE K t P) c) (K.add K.one (K.mul t (mono K q c)))) (bools L)
      = N K t L (zl L) (q :: P) :=
    sumK_ext K _ _ (fun c => by
      rw [prodQ'_mapE, mono_zl K L c, K.one_mul, K.mul_comm]; rfl) _
  rw [eN, eZ, eN', eZ'] at m
  exact m

theorem mem_app_len (L : Nat) (r : List Nat) : ∀ Q P : List (List Nat), memL r (Q ++ P) →
    (∀ q, memL q Q → q.length = L) → (∀ q, memL q P → q.length = L) → r.length = L
  | [], _, h, _, hP => hP r h
  | q :: Q, P, h, hQ, hP => by
    cases h with
    | inl e => rw [e]; exact hQ q (Or.inl rfl)
    | inr e => exact mem_app_len L r Q P e (fun q' hq' => hQ q' (Or.inr hq')) hP

/-- **Volume monotonicity.** `⟨W⟩_P ≤ ⟨W⟩_{Q ++ P}`. -/
theorem volume_mono (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (t : R) (ht0 : O.le K.zero t)
    (ht1 : O.le t K.one) (L : Nat) (nW : List Nat) (hW : nW.length = L) (P : List (List Nat))
    (hP : ∀ r, memL r P → r.length = L) :
    ∀ Q : List (List Nat), (∀ q, memL q Q → q.length = L) →
      O.le (K.mul (N K t L nW P) (N K t L (zl L) (Q ++ P))) (K.mul (N K t L nW (Q ++ P)) (N K t L (zl L) P))
  | [], _ => O.le_refl _
  | q :: Q, hQ => by
    have hQP : ∀ r, memL r (Q ++ P) → r.length = L := fun r hr =>
      mem_app_len L r Q P hr (fun q' hq' => hQ q' (Or.inr hq')) hP
    have ih := volume_mono h1 h10 t ht0 ht1 L nW hW P hP Q (fun q' hq' => hQ q' (Or.inr hq'))
    have st := gks_step K O h1 t ht0 ht1 L nW q hW (hQ q (Or.inl rfl)) (Q ++ P) hQP
    -- names
    have Z0 := O.le_trans _ _ _ h1 (Z_ge_one K O h1 t ht0 L P hP)
    have Z1' := Z_ge_one K O h1 t ht0 L (Q ++ P) hQP
    have Z1 := O.le_trans _ _ _ h1 Z1'
    have Z2 := O.le_trans _ _ _ h1 (Z_ge_one K O h1 t ht0 L (q :: (Q ++ P)) (fun r hr => by
      cases hr with
      | inl e => rw [e]; exact hQ q (Or.inl rfl)
      | inr e => exact hQP r e))
    -- N(P) Z(qQP) Z(QP) ≤ N(QP) Z(P) Z(qQP) ≤ N(qQP) Z(QP) Z(P)
    have a := O.mul_le_mul_right _ _ _ ih Z2
    have b := O.mul_le_mul_right _ _ _ st Z0
    have e1 : K.mul (K.mul (N K t L nW P) (N K t L (zl L) (Q ++ P))) (N K t L (zl L) (q :: (Q ++ P)))
        = K.mul (K.mul (N K t L nW P) (N K t L (zl L) (q :: (Q ++ P)))) (N K t L (zl L) (Q ++ P)) := by
      rw [K.mul_assoc, K.mul_comm (N K t L (zl L) (Q ++ P)), ← K.mul_assoc]
    have e2 : K.mul (K.mul (N K t L nW (Q ++ P)) (N K t L (zl L) P)) (N K t L (zl L) (q :: (Q ++ P)))
        = K.mul (K.mul (N K t L nW (Q ++ P)) (N K t L (zl L) (q :: (Q ++ P)))) (N K t L (zl L) P) := by
      rw [K.mul_assoc, K.mul_comm (N K t L (zl L) P), ← K.mul_assoc]
    have e3 : K.mul (K.mul (N K t L nW (q :: (Q ++ P))) (N K t L (zl L) (Q ++ P))) (N K t L (zl L) P)
        = K.mul (K.mul (N K t L nW (q :: (Q ++ P))) (N K t L (zl L) P)) (N K t L (zl L) (Q ++ P)) := by
      rw [K.mul_assoc, K.mul_comm (N K t L (zl L) (Q ++ P)), ← K.mul_assoc]
    rw [e1, e2] at a
    rw [e3] at b
    have c := O.le_trans _ _ _ a b
    have Zne : N K t L (zl L) (Q ++ P) ≠ K.zero := fun hz => by
      rw [hz] at Z1'
      exact h10 (O.le_antisymm _ _ Z1' h1)
    exact O.pos_cancel _ _ _ Z1 Zne c

end VolumeMono

#print axioms VolumeMono.gks_step
#print axioms VolumeMono.mem_app_len
#print axioms VolumeMono.volume_mono
