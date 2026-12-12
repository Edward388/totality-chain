/-
  ym/LoopDot — T27, cycle 62 (general R×T certificates, step 7): the dense loop pairs oddly with every certificate.
  Box n^(k+2), directions < d (d ≥ 2), Ltot = d·n^(k+2) link indices; the R×T loop with corner 0 :: 0 :: r (R, T < n,
  r a valid coordinate list of length k):
      Wv = indV 0 Ltot (indices of the loop links),  fv i j = fvV 0 Ltot (memB · (indices of certList n i j k))
    loop_valid    the loop links are valid links of the box
    dot_loop      parity (dot Wv (fv i j)) = false for i < R, j < T
  Lean 4 core only, proofs by hand, no axioms.
-/
import ym.CertIdx

namespace LoopDot

open YMChain StrongZ2 LatEnc LatList PlaqCert LoopCert CertIdx SparseDot S2cFinal AnimalSum AnimalDeg MinArea

def Lt (n d k : Nat) : Nat := d * n ^ (k + 2)

def Wv (n d k R T : Nat) (r : List Nat) : List Nat := indV 0 (Lt n d k) ((loopL R T r).map (enc n d))

def fv (n d k i j : Nat) : List Nat := fvV 0 (Lt n d k) (fun s => memB s ((certList n i j k).map (enc n d)))

theorem cntP_map {A : Type} (q : Nat → Bool) (e : A → Nat) : ∀ l : List A, cntP q (l.map e) = cntL (fun a => q (e a)) l
  | [] => rfl
  | a :: l => by
    show (if q (e a) = true then 1 else 0) + cntP q (l.map e) = (if q (e a) = true then 1 else 0) + cntL (fun a => q (e a)) l
    rw [cntP_map q e l]

theorem cntL_ext_mem {A : Type} (p q : A → Bool) : ∀ l : List A, (∀ a, memL a l → p a = q a) → cntL p l = cntL q l
  | [], _ => rfl
  | a :: l, h => by
    show (if p a = true then 1 else 0) + cntL p l = (if q a = true then 1 else 0) + cntL q l
    rw [h a (Or.inl rfl), cntL_ext_mem p q l (fun b hb => h b (Or.inr hb))]

theorem loop_valid (n d k R T : Nat) (r : List Nat) (hR : R + 1 ≤ n) (hT : T + 1 ≤ n) (hr : r.length = k) (hrv : allLt n r)
    (hd : 2 ≤ d) : ∀ ℓ, memL ℓ (loopL R T r) → validL n d (k + 2) ℓ := by
  have h0 : 0 + 1 ≤ n := Nat.le_trans (Nat.succ_le_succ (Nat.zero_le R)) hR
  have hl : ∀ a b : Nat, (a :: b :: r).length = k + 2 := fun a b => by rw [← hr]; rfl
  have d0 : 0 + 1 ≤ d := Nat.le_trans (Nat.le_succ 1) hd
  intro ℓ hℓ
  rcases mem_append_inv _ _ _ hℓ with h | h
  · rcases mem_append_inv _ _ _ h with h | h
    · obtain ⟨x, hx, e⟩ := mem_map_inv _ _ _ h
      rw [← e]; exact ⟨hl _ _, ⟨Nat.le_trans (upto_lt R x hx) (Nat.le_of_succ_le hR), h0, hrv⟩, d0⟩
    · obtain ⟨x, hx, e⟩ := mem_map_inv _ _ _ h
      rw [← e]; exact ⟨hl _ _, ⟨Nat.le_trans (upto_lt R x hx) (Nat.le_of_succ_le hR), hT, hrv⟩, d0⟩
  · rcases mem_append_inv _ _ _ h with h | h
    · obtain ⟨y, hy, e⟩ := mem_map_inv _ _ _ h
      rw [← e]; exact ⟨hl _ _, ⟨h0, Nat.le_trans (upto_lt T y hy) (Nat.le_of_succ_le hT), hrv⟩, hd⟩
    · obtain ⟨y, hy, e⟩ := mem_map_inv _ _ _ h
      rw [← e]; exact ⟨hl _ _, ⟨hR, Nat.le_trans (upto_lt T y hy) (Nat.le_of_succ_le hT), hrv⟩, hd⟩

theorem memR_enc (n d k : Nat) (ℓ : List Nat × Nat) (h : validL n d (k + 2) ℓ) : memR 0 (Lt n d k) (enc n d ℓ) = true := by
  apply memR_of _ 0 _ (Nat.zero_le _)
  rw [Nat.zero_add]
  have := encL_lt n d ℓ.1 ℓ.2 h.2.1 h.2.2
  rw [h.1] at this
  exact this

/-- **The dense R×T loop pairs oddly with every certificate (i, j), i < R, j < T.** -/
theorem dot_loop (n d k R T i j : Nat) (r : List Nat) (hR : R + 1 ≤ n) (hT : T + 1 ≤ n) (hr : r.length = k)
    (hrv : allLt n r) (hd : 2 ≤ d) (hi : i + 1 ≤ R) (hj : j + 1 ≤ T) :
    parity (dot (Wv n d k R T r) (fv n d k i j)) = false := by
  show parity (dot (indV 0 (Lt n d k) ((loopL R T r).map (enc n d)))
    (fvV 0 (Lt n d k) (fun s => memB s ((certList n i j k).map (enc n d))))) = false
  rw [dot_sparse, cntP_map]
  have hv := loop_valid n d k R T r hR hT hr hrv hd
  have hi' : i + 1 ≤ n := Nat.le_trans hi (Nat.le_of_succ_le hR)
  have hj' : j + 1 ≤ n := Nat.le_trans hj (Nat.le_of_succ_le hT)
  rw [cntL_ext_mem _ (fun l => certP i j l.1 l.2) _ (fun ℓ hℓ => by
    show (memR 0 (Lt n d k) (enc n d ℓ) && memB (enc n d ℓ) ((certList n i j k).map (enc n d))) = certP i j ℓ.1 ℓ.2
    rw [memR_enc n d k ℓ (hv ℓ hℓ), memB_cert n d i j k hi' hj' hd ℓ (hv ℓ hℓ)]; rfl),
    loop_cert R T i j r hi hj]
  rfl

end LoopDot

#print axioms LoopDot.Lt
#print axioms LoopDot.Wv
#print axioms LoopDot.fv
#print axioms LoopDot.cntP_map
#print axioms LoopDot.cntL_ext_mem
#print axioms LoopDot.loop_valid
#print axioms LoopDot.memR_enc
#print axioms LoopDot.dot_loop
