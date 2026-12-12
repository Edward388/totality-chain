/-
  lang/PDiv — pseudo-division in ℤ[y] (tool F1 of NFDom). For g vanishing above m + 1, with l = g_(m+1), and f
  vanishing above n there are k, q, r with
      l^k f = q g + r,   r_i = 0 for i ≥ m + 1.
  Induction on n: if n + 1 ≤ m the remainder is f; otherwise f' = l f − f_(n+1) y^t g (n + 1 = t + m + 1) vanishes
  above n and l^(k+1) f = (q' + l^k f_(n+1) y^t) g + r. The identity is checked in ZPRing.polyR by lib_ring, the
  degrees coefficientwise.
    ipw, cst                 integer powers; constants in ℤ[y]
    nz_sc, cst_mul, cst_neg  scalar multiples and constants in ℤ[y]
    cf_monoMul               (y^t g)_(i+t) = g_i
    pdiv                     the pseudo-division
  Lean 4 core plus lang/CycAut; proofs by hand (lib_ring), no axioms.
-/
import lang.CycAut

namespace PDiv

open NumField ZPDeg ZPDeg2 ZPRed2 ZPMod ZPRing CycAut

/-- l^k. -/
def ipw (l : Int) : Nat → Int
  | 0 => 1
  | k + 1 => ipw l k * l

/-- the constant c in ℤ[y]. -/
def cst (c : Int) : T := nz [c]

theorem nz_sc (c : Int) (p : ZP) : nz (scZ c p) = polyR.mul (cst c) (nz p) := eqT _ _ fun i => by
  show cf (nz (scZ c p)).1 i = cf (mul (nz [c]) (nz p)).1 i
  rw [cf_nz, cfM, mul_congr_l (nz p).1 (nz [c]).1 [c] (cf_nz [c]) i, CompY1.cf_c, cf_nz, cf_scZ]

theorem cst_mul (a b : Int) : cst (a * b) = polyR.mul (cst a) (cst b) :=
  (nz_peq [a * b] (mulZ [a] [b]) fun i => match i with
    | 0 => by
      show a * b = cf (mulZ [a] [b]) 0
      (rw [CompY1.cf_c]) <;> rfl
    | i + 1 => by
      show cf [] i = cf (mulZ [a] [b]) (i + 1)
      rw [CompY1.cf_c]
      show cf [] i = a * cf [] i
      rw [cf_nil]
      lib_int).trans (nz_mul [a] [b])

theorem cst_neg (c : Int) : cst (-c) = polyR.neg (cst c) := eqT _ _ fun i => by
  show cf (nz [-c]).1 i = cf (neg (nz [c])).1 i
  rw [cfN, cf_nz, cf_nz]
  cases i with
  | zero => rfl
  | succ i =>
    show cf [] i = - cf [] i
    rw [cf_nil]
    lib_int

/-- (y^t g)_(i+t) = g_i. -/
theorem cf_monoMul : ∀ (t : Nat) (g : ZP) (i : Nat), cf (mulZ (mono t) g) (i + t) = cf g i
  | 0, g, i => CompY1.cf_one g i
  | t + 1, g, i => (mul_zero_cons (mono t) g (i + (t + 1))).trans (cf_monoMul t g i)

/-- **pseudo-division**: l^k f = q g + r with r vanishing from index m + 1 on, l = g_(m+1). -/
theorem pdiv (g : ZP) (m : Nat) (hg : VanAbove g (m + 1)) :
    ∀ (n : Nat) (f : ZP), VanAbove f n → Exists fun k : Nat => Exists fun q : T => Exists fun r : T =>
      polyR.mul (cst (ipw (cf g (m + 1)) k)) (nz f) = polyR.add (polyR.mul q (nz g)) r ∧
      ∀ i, cf r.1 (i + (m + 1)) = 0
  | 0, f, hf => ⟨0, polyR.zero, nz f, by
      show polyR.mul polyR.one (nz f) = polyR.add (polyR.mul polyR.zero (nz g)) (nz f)
      lib_ring, fun i => by
      rw [cf_nz]
      exact hf (i + m)⟩
  | n + 1, f, hf =>
    match Nat.decLt n m with
    | isTrue hlt =>
      match le_ex hlt with
      | ⟨d, hd⟩ => ⟨0, polyR.zero, nz f, by
          show polyR.mul polyR.one (nz f) = polyR.add (polyR.mul polyR.zero (nz g)) (nz f)
          lib_ring, fun i => by
          rw [cf_nz, hd, (by lib_nat : i + (d + (n + 1) + 1) = i + d + (n + 1 + 1))]
          exact hf (i + d)⟩
    | isFalse hge =>
      match le_ex (ZPRed3.not_lt_le n m hge) with
      | ⟨t, ht⟩ =>
        have hf' : VanAbove (addZ (scZ (cf g (m + 1)) f) (scZ (-cf f (n + 1)) (mulZ (mono t) g))) n := fun j =>
          match j with
          | 0 => by
            rw [cf_addZ, cf_scZ, cf_scZ]
            have e : cf (mulZ (mono t) g) (n + 1) = cf g (m + 1) := by
              rw [(by rw [ht]; lib_nat : n + 1 = m + 1 + t)]
              exact cf_monoMul t g (m + 1)
            rw [(by lib_nat : 0 + (n + 1) = n + 1), e]
            lib_int
          | j + 1 => by
            rw [cf_addZ, cf_scZ, cf_scZ]
            rw [(by lib_nat : j + 1 + (n + 1) = j + (n + 1 + 1)), hf j,
              (by rw [ht]; lib_nat : j + (n + 1 + 1) = j + (m + 1 + 1) + t), cf_monoMul, hg j]
            lib_int
        match pdiv g m hg n _ hf' with
        | ⟨k, q', r, he, hr⟩ =>
          have hnz : nz (addZ (scZ (cf g (m + 1)) f) (scZ (-cf f (n + 1)) (mulZ (mono t) g)))
              = polyR.add (polyR.mul (cst (cf g (m + 1))) (nz f))
                  (polyR.mul (polyR.neg (cst (cf f (n + 1)))) (polyR.mul (Frobenius.pw polyR Y t) (nz g))) := by
            rw [nz_add, nz_sc, nz_sc, nz_mul, nz_mono, cst_neg]
          by
          rw [hnz] at he
          exact ⟨k + 1, polyR.add q' (polyR.mul (polyR.mul (cst (ipw (cf g (m + 1)) k)) (cst (cf f (n + 1))))
              (Frobenius.pw polyR Y t)), r, by
            show polyR.mul (cst (ipw (cf g (m + 1)) k * cf g (m + 1))) (nz f) = _
            rw [cst_mul]
            calc polyR.mul (polyR.mul (cst (ipw (cf g (m + 1)) k)) (cst (cf g (m + 1)))) (nz f)
                = polyR.add (polyR.mul (cst (ipw (cf g (m + 1)) k))
                    (polyR.add (polyR.mul (cst (cf g (m + 1))) (nz f))
                      (polyR.mul (polyR.neg (cst (cf f (n + 1)))) (polyR.mul (Frobenius.pw polyR Y t) (nz g)))))
                    (polyR.mul (polyR.mul (cst (ipw (cf g (m + 1)) k)) (cst (cf f (n + 1))))
                      (polyR.mul (Frobenius.pw polyR Y t) (nz g))) := by lib_ring
              _ = polyR.add (polyR.add (polyR.mul q' (nz g)) r)
                    (polyR.mul (polyR.mul (cst (ipw (cf g (m + 1)) k)) (cst (cf f (n + 1))))
                      (polyR.mul (Frobenius.pw polyR Y t) (nz g))) := by rw [he]
              _ = _ := by lib_ring, hr⟩

end PDiv

#print axioms PDiv.ipw
#print axioms PDiv.cst
#print axioms PDiv.nz_sc
#print axioms PDiv.cst_mul
#print axioms PDiv.cst_neg
#print axioms PDiv.cf_monoMul
#print axioms PDiv.pdiv
