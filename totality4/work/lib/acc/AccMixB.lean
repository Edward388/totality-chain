/-
  lib/acc/AccMixB.lean — T46 shared library, P vs NP cell 5' (round 995, W66mixB).
  **B large gates plus gates that read one input each cannot separate AND by the count mod 6 on 6^(B+1) inputs.**
  In a depth-2 circuit of MOD_6 gates whose top reads the number of gates that are on mod 6 (Cnt), let gates with
  isBig i = true be among gl 0, ..., gl (B-1) and let every other gate read at most pos (π i) among the distinct
  inputs pos 0, ..., pos (M-1). If 6^(B+1) <= M, some input with a zero has the count mod 6 of the all-ones input
  (mixB_notSep). Proof: with every other input fixed to 1 the count is (large-gate part) + constant + per-input
  contributions f k (b k); base-6 codes of B+1 prefix sums (the large-gate weights and the change of the small count)
  collide (AccDavBound.code, AccPhpEq.php_eq); zeroing the run keeps every large-gate sum mod 6 (run_md) and the small
  count mod 6 (fsum_md). So such a circuit needs B >= log_6 n - 1 large gates. Lean 4 core only, proofs by hand, no
  axioms.
-/
import lib.acc.AccOwnZero
namespace LibAccMixB
set_option autoImplicit false
open LibMod (md)
open LibAccDep2Sep (gsum gsum_congr)
open LibAccHashCnt (ind)
open LibAccMod2Affine (sw)

open LibAccBlkSep (yb yb_true yb_congr yb_diff sw_agree upd1 Cnt Cnt_congr kron_in kron_out)
open LibAccOwnZero (yb_atM sw_yb gs_zero_of)
open LibAccFanin1 (inZ zsum blt_t blt_f md6_cancel)

/-- A run [m1, m2) whose weights vanish mod 6 can be zeroed without changing the weighted sum mod 6. -/
theorem run_md (w : Nat → Nat) (pos : Nat → Nat) (n M m1 m2 : Nat) (hpos : ∀ k, k < M → pos k < n)
    (hinj : ∀ k k', k < M → k' < M → pos k = pos k' → k = k') (h12 : m1 < m2) (hm2 : m2 ≤ M)
    (hP : md 6 (gsum (fun k => w (pos k)) m1) = md 6 (gsum (fun k => w (pos k)) m2)) :
    md 6 (sw w (yb pos (fun k => !inZ m1 m2 k) M) n) = md 6 (sw w (fun _ => true) n) := by
  have base := sw_yb w pos (fun k => !inZ m1 m2 k) n M hpos hinj M (Nat.le_refl M)
  have hR : gsum (fun k => cond (!inZ m1 m2 k) 0 (w (pos k))) M = gsum (fun k => cond (inZ m1 m2 k) (w (pos k)) 0) M :=
    LibAccW66Cube.gs_eq _ _ M (fun k _ => by cases inZ m1 m2 k <;> rfl)
  rw [hR] at base
  rw [← base]
  have zs := (zsum (fun k => w (pos k)) m1 m2 (Nat.le_of_lt h12) M).2.2 hm2
  have hdv : 6 ∣ gsum (fun k => cond (inZ m1 m2 k) (w (pos k)) 0) M := by
    apply LibAccDavBound.md_cancel 6 (by decide) (gsum (fun k => w (pos k)) m1)
    rw [Nat.add_comm, zs]; exact hP.symm
  obtain ⟨q, hq⟩ := hdv
  rw [hq, LibMod.md_add_mul (by decide)]

/-- Per-input contributions: a zero-sum run of the changes keeps the total mod 6. -/
theorem fsum_md (f : Nat → Bool → Nat) (M m1 m2 : Nat) (h12 : m1 < m2) (hm2 : m2 ≤ M)
    (he : md 6 (gsum (fun k => f k false + 5 * f k true) m1) = md 6 (gsum (fun k => f k false + 5 * f k true) m2)) :
    md 6 (gsum (fun k => f k (!inZ m1 m2 k)) M) = md 6 (gsum (fun k => f k true) M) := by
  let d : Nat → Nat := fun k => f k false + 5 * f k true
  have pt : ∀ k, f k (!inZ m1 m2 k) + 6 * cond (inZ m1 m2 k) (f k true) 0 = f k true + cond (inZ m1 m2 k) (d k) 0 := fun k => by
    show f k (!inZ m1 m2 k) + 6 * cond (inZ m1 m2 k) (f k true) 0 = f k true + cond (inZ m1 m2 k) (f k false + 5 * f k true) 0
    cases inZ m1 m2 k
    · show f k true + 6 * 0 = f k true + 0; rfl
    · show f k false + 6 * f k true = f k true + (f k false + 5 * f k true)
      generalize f k false = u; generalize f k true = v; lib_nat
  have tot : gsum (fun k => f k (!inZ m1 m2 k)) M + 6 * gsum (fun k => cond (inZ m1 m2 k) (f k true) 0) M
      = gsum (fun k => f k true) M + gsum (fun k => cond (inZ m1 m2 k) (d k) 0) M := by
    rw [← LibAccW65Sum.gs_mull, ← LibAccW66Cube.gs_add, ← LibAccW66Cube.gs_add]
    exact LibAccW66Cube.gs_eq _ _ M (fun k _ => pt k)
  have zs := (zsum d m1 m2 (Nat.le_of_lt h12) M).2.2 hm2
  apply md6_cancel _ _ (gsum d m1)
  have s1 := (LibMod.md_add_mul (n := 6) (by decide) (gsum (fun k => f k (!inZ m1 m2 k)) M + gsum d m1)
    (gsum (fun k => cond (inZ m1 m2 k) (f k true) 0) M)).symm
  have s2 : gsum (fun k => f k (!inZ m1 m2 k)) M + gsum d m1 + 6 * gsum (fun k => cond (inZ m1 m2 k) (f k true) 0) M
      = gsum (fun k => f k true) M + gsum d m2 := by
    rw [Nat.add_right_comm, tot, Nat.add_assoc, zs]
  have he' : md 6 (gsum d m1) = md 6 (gsum d m2) := he
  rw [s1, s2, ← LibMod.md_add_r (by decide), ← he', LibMod.md_add_r (by decide)]

/-- **B large gates plus gates that read at most one of M inputs cannot separate AND by the count mod 6 once
    6^(B+1) <= M.** Gates i < r with isBig i = true are among gl 0, ..., gl (B-1); every other gate reads at most
    pos (π i) among pos 0, ..., pos (M-1). Then some input with a zero has the count of gates on, mod 6, of the
    all-ones input. Pigeonhole on base-6 codes of B+1 prefix sums: the B large-gate weights and the change of the
    small-gate count. -/
theorem mixB_notSep (h : Nat → Nat → Bool) (a : Nat → Nat → Nat) (r n M B : Nat) (pos gl π : Nat → Nat)
    (isBig : Nat → Bool) (hpos : ∀ k, k < M → pos k < n) (hinj : ∀ k k', k < M → k' < M → pos k = pos k' → k = k')
    (hG : ∀ i, i < r → isBig i = true → ∃ j, j < B ∧ gl j = i)
    (hS : ∀ i, i < r → isBig i = false → ∀ k, k < M → k ≠ π i → a i (pos k) = 0) (hM : 6 ^ (B + 1) ≤ M) :
    ∃ y : Nat → Bool, (∃ x, x < n ∧ y x = false) ∧ md 6 (Cnt h a r n y) = md 6 (Cnt h a r n (fun _ => true)) := by
  let Y : (Nat → Bool) → Nat → Bool := fun b => yb pos b M
  let φ : Nat → Bool → Bool := fun i c => h i (md 6 (sw (a i) (Y (upd1 (π i) c)) n))
  have gate : ∀ b i, i < r → isBig i = false → h i (md 6 (sw (a i) (Y b) n)) = φ i (b (π i)) := fun b i hi hb => by
    show _ = h i (md 6 (sw (a i) (Y (upd1 (π i) (b (π i)))) n))
    rw [sw_agree (a i) (Y b) (Y (upd1 (π i) (b (π i)))) n (fun x _ hx => by
      obtain ⟨k, hk, hxk, hbk⟩ := yb_diff pos b _ M x hx
      cases e : Nat.beq k (π i)
      · have hne : k ≠ π i := fun q => by rw [q, LibMod.beq_self] at e; exact Bool.noConfusion e
        rw [hxk]; exact hS i hi hb k hk hne
      · exfalso; apply hbk
        show b k = cond (Nat.beq k (π i)) (b (π i)) true
        rw [e, Nat.eq_of_beq_eq_true e]; rfl)]
  have far : ∀ i c, M ≤ π i → φ i c = φ i true := fun i c hp => by
    show h i (md 6 (sw (a i) (Y (upd1 (π i) c)) n)) = h i (md 6 (sw (a i) (Y (upd1 (π i) true)) n))
    rw [LibAccMod2Affine.sw_congr (a i) _ (Y (upd1 (π i) true)) n (fun x _ => yb_congr pos _ _ M (fun k hk => by
      have hne : Nat.beq k (π i) = false := LibAccSig3NLogN.beq_false_of_ne _ _ (fun q => by
        rw [q] at hk; exact absurd hk (Nat.not_lt_of_ge hp))
      show cond (Nat.beq k (π i)) c true = cond (Nat.beq k (π i)) true true
      rw [hne]; rfl) x)]
  let f : Nat → Bool → Nat := fun k c => gsum (fun i => cond (isBig i) 0 (cond (Nat.beq k (π i)) (ind (φ i c)) 0)) r
  let C : Nat := gsum (fun i => cond (isBig i) 0 (cond (Nat.blt (π i) M) 0 (ind (φ i true)))) r
  let Fb : (Nat → Bool) → Nat := fun b => gsum (fun i => cond (isBig i) (ind (h i (md 6 (sw (a i) (Y b) n)))) 0) r
  have split : ∀ b, Cnt h a r n (Y b) = Fb b + (C + gsum (fun k => f k (b k)) M) := fun b => by
    have pt : ∀ i, i < r → ind (h i (md 6 (sw (a i) (Y b) n)))
        = cond (isBig i) (ind (h i (md 6 (sw (a i) (Y b) n)))) 0
          + (cond (isBig i) 0 (cond (Nat.blt (π i) M) 0 (ind (φ i true)))
            + gsum (fun k => cond (isBig i) 0 (cond (Nat.beq k (π i)) (ind (φ i (b k))) 0)) M) := fun i hi => by
      cases hb : isBig i
      · show ind (h i (md 6 (sw (a i) (Y b) n))) = 0 + (cond (Nat.blt (π i) M) 0 (ind (φ i true))
            + gsum (fun k => cond (Nat.beq k (π i)) (ind (φ i (b k))) 0) M)
        rw [Nat.zero_add, gate b i hi hb]
        match Nat.lt_or_ge (π i) M with
        | .inl hl =>
          rw [show Nat.blt (π i) M = true from Nat.ble_eq_true_of_le hl]
          exact (Eq.trans (Nat.zero_add _) (kron_in (fun k => ind (φ i (b k))) (π i) M hl)).symm
        | .inr hg =>
          rw [blt_f hg, far i (b (π i)) hg]
          exact (Eq.trans (congrArg (ind (φ i true) + ·) (kron_out (fun k => ind (φ i (b k))) (π i) M hg)) (Nat.add_zero _)).symm
      · show ind (h i (md 6 (sw (a i) (Y b) n))) = ind (h i (md 6 (sw (a i) (Y b) n))) + (0 + gsum (fun k => 0) M)
        rw [gs_zero_of (fun _ => 0) M (fun _ _ => rfl)]; rfl
    show gsum (fun i => ind (h i (md 6 (sw (a i) (Y b) n)))) r = Fb b + (C + gsum (fun k => f k (b k)) M)
    rw [LibAccW66Cube.gs_eq _ _ r pt, LibAccW66Cube.gs_add, LibAccW66Cube.gs_add]
    exact congrArg (Fb b + ·) (congrArg (C + ·)
      (LibAccW65Sum.gs_swap (fun k i => cond (isBig i) 0 (cond (Nat.beq k (π i)) (ind (φ i (b k))) 0)) r M).symm)
  -- pigeonhole on B + 1 coordinates
  let d : Nat → Nat := fun k => f k false + 5 * f k true
  let P : Nat → Nat → Nat := fun m j => cond (Nat.blt j B) (gsum (fun k => a (gl j) (pos k)) m) (gsum d m)
  obtain ⟨m1, m2, h12, h2, he⟩ := LibAccPhpEq.php_eq (6 ^ (B + 1)) (fun m => LibAccDavBound.code 6 (P m) (B + 1))
    (fun m _ => LibAccDavBound.code_lt 6 (by decide) (P m) (B + 1))
  have hm2 : m2 ≤ M := Nat.le_trans h2 hM
  have hres := LibAccDavBound.code_inj 6 (by decide) (P m1) (P m2) (B + 1) he
  let bs : Nat → Bool := fun k => !inZ m1 m2 k
  refine ⟨Y bs, ⟨pos m1, hpos m1 (Nat.lt_of_lt_of_le h12 hm2), ?_⟩, ?_⟩
  · show yb pos bs M (pos m1) = false
    rw [yb_atM pos bs M hinj M (Nat.le_refl M) m1 (Nat.lt_of_lt_of_le h12 hm2)]
    show (!(Nat.blt m1 m2 && !Nat.blt m1 m1)) = false
    rw [blt_t h12, blt_f (Nat.le_refl m1)]; rfl
  · have h1 : Cnt h a r n (fun _ => true) = Cnt h a r n (Y (fun _ => true)) :=
      Cnt_congr h a r n _ _ (fun x => (yb_true pos M x).symm)
    have hF : Fb bs = Fb (fun _ => true) := LibAccW66Cube.gs_eq _ _ r (fun i hi => by
      cases hb : isBig i
      · rfl
      · obtain ⟨j, hj, hgj⟩ := hG i hi hb
        have q := hres j (Nat.lt_succ_of_lt hj)
        have qj : md 6 (gsum (fun k => a (gl j) (pos k)) m1) = md 6 (gsum (fun k => a (gl j) (pos k)) m2) := by
          have e1 : P m1 j = gsum (fun k => a (gl j) (pos k)) m1 := by
            show cond (Nat.blt j B) _ _ = _; rw [blt_t hj]; rfl
          have e2 : P m2 j = gsum (fun k => a (gl j) (pos k)) m2 := by
            show cond (Nat.blt j B) _ _ = _; rw [blt_t hj]; rfl
          rw [← e1, ← e2]; exact q
        have rm := run_md (a (gl j)) pos n M m1 m2 hpos hinj h12 hm2 qj
        rw [hgj] at rm
        show ind (h i (md 6 (sw (a i) (Y bs) n))) = ind (h i (md 6 (sw (a i) (Y (fun _ => true)) n)))
        rw [rm, LibAccMod2Affine.sw_congr (a i) (Y (fun _ => true)) (fun _ => true) n (fun x _ => yb_true pos M x)])
    have hd : md 6 (gsum d m1) = md 6 (gsum d m2) := by
      have q := hres B (Nat.lt_succ_self B)
      have e1 : P m1 B = gsum d m1 := by show cond (Nat.blt B B) _ _ = _; rw [blt_f (Nat.le_refl B)]; rfl
      have e2 : P m2 B = gsum d m2 := by show cond (Nat.blt B B) _ _ = _; rw [blt_f (Nat.le_refl B)]; rfl
      rw [← e1, ← e2]; exact q
    have hf := fsum_md f M m1 m2 h12 hm2 hd
    rw [h1, split bs, split (fun _ => true), hF, ← Nat.add_assoc, ← Nat.add_assoc, ← LibMod.md_add_r (by decide), hf,
      LibMod.md_add_r (by decide)]

end LibAccMixB

#print axioms LibAccMixB.run_md
#print axioms LibAccMixB.fsum_md
#print axioms LibAccMixB.mixB_notSep
