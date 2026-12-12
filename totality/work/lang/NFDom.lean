/-
  lang/NFDom — ℤ[y]/(f) has no zero divisors when f is monic with IrrQ f (tool F4 of NFDom): if g h ≡ 0 (mod f)
  then g ≡ 0 or h ≡ 0. With g' = g mod f ≠ 0, Bézout (NFBez) gives u f + v g' = c ≠ 0, so
      c (h mod f) = f W        (a ring identity in ZPRing.polyR),
  and a multiple of the monic f vanishing from deg f on is 0 (small_zero), hence c (h mod f) = 0 and h ≡ 0.
    small_zero     W f vanishing from index deg f ⇒ W f = 0
    dom            g h ≡ 0 (mod f) ⇒ g ≡ 0 ∨ h ≡ 0
  Lean 4 core plus lang/NFBez, lang/DvdZero; proofs by hand (lib_ring), no axioms.
-/
import lang.NFBez
import lang.DvdZero

namespace NFDom

open NumField ZPDeg ZPDeg2 ZPRed ZPRed2 ZPRed3 ZPMod GalFin ZPRing PDiv NFBez CycAut

/-- a multiple of a monic g vanishing from index deg g on is 0. -/
theorem small_zero (g : ZP) (hg : Monic g) (W : ZP) (hW : ∀ i, cf (mulZ W g) (i + degZ g) = 0) :
    ∀ i, cf (mulZ W g) i = 0 := fun i =>
  have hall := PlaceQ.all_mod_s 0 g hg 0 (degZ g) (zadd _).symm W (fun j => ⟨0, by rw [hW j]; lib_int⟩) _
    (ConstMod.van_len 0 _)
  match ZPMod.mod_zero_mul 0 g W hall i with
  | ⟨_, ht⟩ => ht.trans (by lib_int)

/-- **ℤ[y]/(f) is an integral domain**: g h ≡ 0 ⇒ g ≡ 0 ∨ h ≡ 0. -/
theorem dom (f : ZP) (hirr : IrrQ f) (hmon : Monic f) (n : Nat) (hfv : VanAbove f (n + 1)) (hft : cf f (n + 1) = 1)
    (g h : ZP) (hz : ZeroIn f (mulZ g h)) : ZeroIn f g ∨ ZeroIn f h := by
  have hdeg : degZ f = n + 1 := deg_of_top f (n + 1) hfv (by rw [hft]; exact fun e => zero_ne_one' e.symm)
  match hg' : (nz (reduce f g)).1 with
  | [] => exact Or.inl (fun i => (cf_nz (reduce f g) i).symm.trans (by rw [hg']))
  | a :: t =>
    have hsmall : ∀ i, cf (nz (reduce f g)).1 (i + (n + 1)) = 0 := fun i => by
      rw [cf_nz, ← hdeg]
      exact reduce_small f g i
    have hlen : t.length < n + 1 := len_lt (nz (reduce f g)) a t hg' (n + 1) hsmall
    match bez f hirr n hfv hft t.length (nz (reduce f g)) a t hg' (Nat.le_refl _) (Nat.le_of_lt_succ hlen),
      reduce_congr f hmon g, zero_dvd f (mulZ g h) hmon hz, reduce_congr f hmon h with
    | ⟨c, u, v, hc, hb⟩, ⟨q0, hq0⟩, ⟨q1, hq1⟩, ⟨qh, hqh⟩ =>
      have hRg : nz (reduce f g) = polyR.add (nz g) (polyR.neg (polyR.mul (nz q0) (nz f))) := by
        rw [nz_peq g _ (fun i => (hq0 i).trans (cf_addZ _ _ i).symm), nz_add, nz_mul]
        lib_ring
      have hRh : nz (reduce f h) = polyR.add (nz h) (polyR.neg (polyR.mul (nz qh) (nz f))) := by
        rw [nz_peq h _ (fun i => (hqh i).trans (cf_addZ _ _ i).symm), nz_add, nz_mul]
        lib_ring
      have hGH : polyR.mul (nz g) (nz h) = polyR.mul (nz q1) (nz f) :=
        (nz_mul g h).symm.trans ((nz_peq _ _ hq1).trans (nz_mul q1 f))
      have key : Exists fun W : T => polyR.mul (cst c) (nz (reduce f h)) = polyR.mul (nz f) W := ⟨_, by
        rw [← hb, hRh, hRg]
        calc polyR.mul (polyR.add (polyR.mul u (nz f)) (polyR.mul v (polyR.add (nz g) (polyR.neg (polyR.mul (nz q0) (nz f))))))
              (polyR.add (nz h) (polyR.neg (polyR.mul (nz qh) (nz f))))
            = polyR.add (polyR.mul (nz f) (polyR.add (polyR.mul u (nz h)) (polyR.add
                (polyR.neg (polyR.mul u (polyR.mul (nz qh) (nz f))))
                (polyR.add (polyR.neg (polyR.mul v (polyR.mul (nz g) (nz qh))))
                  (polyR.add (polyR.neg (polyR.mul v (polyR.mul (nz q0) (nz h))))
                    (polyR.mul v (polyR.mul (nz q0) (polyR.mul (nz qh) (nz f)))))))))
                (polyR.mul v (polyR.mul (nz g) (nz h))) := by lib_ring
          _ = polyR.add (polyR.mul (nz f) (polyR.add (polyR.mul u (nz h)) (polyR.add
                (polyR.neg (polyR.mul u (polyR.mul (nz qh) (nz f))))
                (polyR.add (polyR.neg (polyR.mul v (polyR.mul (nz g) (nz qh))))
                  (polyR.add (polyR.neg (polyR.mul v (polyR.mul (nz q0) (nz h))))
                    (polyR.mul v (polyR.mul (nz q0) (polyR.mul (nz qh) (nz f)))))))))
                (polyR.mul v (polyR.mul (nz q1) (nz f))) := by rw [hGH]
          _ = polyR.mul (nz f) (polyR.add (polyR.add (polyR.mul u (nz h)) (polyR.add
                (polyR.neg (polyR.mul u (polyR.mul (nz qh) (nz f))))
                (polyR.add (polyR.neg (polyR.mul v (polyR.mul (nz g) (nz qh))))
                  (polyR.add (polyR.neg (polyR.mul v (polyR.mul (nz q0) (nz h))))
                    (polyR.mul v (polyR.mul (nz q0) (polyR.mul (nz qh) (nz f))))))))
                (polyR.mul v (nz q1))) := by lib_ring⟩
      match key with
      | ⟨W, hW⟩ =>
        have hcf : ∀ i, c * cf (reduce f h) i = cf (mulZ W.1 f) i := fun i =>
          have e1 : cf (polyR.mul (cst c) (nz (reduce f h))).1 i = c * cf (reduce f h) i :=
            (congrArg (fun t : T => cf t.1 i) (nz_sc c (reduce f h)).symm).trans
              ((cf_nz _ i).trans (cf_scZ c _ i))
          have e2 : cf (polyR.mul (nz f) W).1 i = cf (mulZ W.1 f) i :=
            (cfM (nz f) W i).trans ((mul_congr_l W.1 _ _ (cf_nz f) i).trans (mul_comm_cf _ _ i))
          e1.symm.trans ((congrArg (fun t : T => cf t.1 i) hW).trans e2)
        have hzero := small_zero f hmon W.1 (fun i => by rw [← hcf, reduce_small]; lib_int)
        exact Or.inr (fun i => match AutI.mul_zero_or _ _ ((hcf i).trans (hzero i)) with
          | Or.inl h0 => absurd h0 hc
          | Or.inr h0 => h0.trans (cf_nil i).symm)

end NFDom

#print axioms NFDom.small_zero
#print axioms NFDom.dom
