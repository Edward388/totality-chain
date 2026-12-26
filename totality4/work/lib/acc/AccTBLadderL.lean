/-
  lib/acc/AccTBLadderL.lean — T46 shared library, P vs NP cell 5' (round 1013, W66mix step 1).
  **The Tardos-Barrington F_3 ladder with side conditions** (ladderL). As AccTBLadder.ladder, and moreover every chosen
  block subset qs j is a common zero of B extra polynomials L b j (degree <= s, zero at the origin), provided
  (2^k + B) (2s) < m. Intended use: L b j = the mod-3 part of the linear form of a large-fan-in MOD_6 gate b on block j,
  so that the large gates see a sum that is 0 mod 3 on every point ptB ε. Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccTBLadder
namespace LibAccTBLadderL
set_option autoImplicit false
open DetChain
open LibMod (ZN znR)
open LibAccSqZero (Sq sqR)
open LibAccCube1 (sq1R ev)
open LibAccTopDeg (degLe)

open LibAccWeakOr (allF allF_congr allF_spec)
open LibAccInterp (cntS ksum)
open LibAccInterpD (Eps Eps_onto Eps_high interpD interpD_ev interpD_deg)
open LibAccTBStep (K3 tb_step)
open LibAccFanin1 (blt_t blt_f)
open LibAccTBLadder (inBlk ptB inBlk_lo inBlk_hi inBlk_of sub_add_of off_lt ptB_out ptB_congr allF_wit pow_mono2 sumSq sumSq_deg sumSq_ev ksum_congr)

/-- **The ladder with extra side conditions.** As AccTBLadder.ladder, and moreover each chosen subset qs j is a common
    zero of the B side polynomials L b j (degree <= s, zero at the origin), provided (2^k + B) (2s) < m. -/
theorem ladderL (r m s k : Nat) (F : Nat → (Nat → Bool) → ZN 2) (S : Nat → Nat → Bool)
    (hF : ∀ i x y, (∀ z, S i z = true → x z = y z) → F i x = F i y)
    (hS : ∀ i j, j < k → cntS (fun l => S i (j * m + l)) m ≤ s) (B : Nat) (L : Nat → Nat → Sq (ZN 2) m)
    (hLd : ∀ b j, degLe K3 m (L b j) s) (hL0 : ∀ b j, ev K3 m (L b j) (fun _ => false) = K3.zero)
    (hm : (2 ^ k + B) * (s + s) < m) :
    ∀ j, j ≤ k → ∃ qs : Nat → Nat → Bool, (∀ i, i < j → allF (qs i) m = false) ∧
      (∀ i, i < j → ∀ b, b < B → ev K3 m (L b i) (qs i) = K3.zero) ∧ ∀ ε, ksum K3 F (ptB m qs ε j) r = ksum K3 F (fun _ => false) r
  | 0, _ => ⟨fun _ _ => false, fun i hi => absurd hi (Nat.not_lt_zero i), fun i hi => absurd hi (Nat.not_lt_zero i), fun ε => rfl⟩
  | j + 1, hj => by
    have hjk : j < k := Nat.lt_of_succ_le hj
    obtain ⟨qs, hne, hLz, hV⟩ := ladderL r m s k F S hF hS B L hLd hL0 hm j (Nat.le_of_lt hjk)
    let V0 := ksum K3 F (fun _ => false) r
    let emb : Nat → (Nat → Bool) → Nat → Bool := fun e q x => cond (inBlk m j x) (q (x - j * m)) (ptB m qs (Eps j e) j x)
    have embDep : ∀ e i q q', (∀ l, l < m → S i (j * m + l) = true → q l = q' l) → F i (emb e q) = F i (emb e q') :=
      fun e i q q' h => hF i _ _ (fun z hz => by
        show cond (inBlk m j z) (q (z - j * m)) _ = cond (inBlk m j z) (q' (z - j * m)) _
        cases hb : inBlk m j z
        · rfl
        · show q (z - j * m) = q' (z - j * m)
          apply h _ (off_lt m j z hb)
          rw [sub_add_of _ _ (inBlk_lo m j z hb)]; exact hz)
    let P : Nat → Sq (ZN 2) m := fun e =>
      (sqR K3 m).add (sumSq m (fun i => interpD K3 m (fun q => F i (emb e q))) r) (LibAccSqZero.cst K3 (K3.neg V0) m)
    have hdeg : ∀ e, degLe K3 m (P e) s := fun e =>
      LibAccTopDeg.degLe_add K3 m _ _ s
        (sumSq_deg m s _ (fun i => interpD_deg K3 (fun l => S i (j * m + l)) m s _ (hS i j hjk)
          (fun q q' h => embDep e i q q' h)) r)
        (LibAccTopDeg.degLe_mono K3 m _ 0 s (LibAccALMTop.degLe_cst K3 _ m) (Nat.zero_le s))
    have evP : ∀ e q, ev K3 m (P e) q = K3.add (ksum K3 F (emb e q) r) (K3.neg V0) := fun e q => by
      show ev K3 m ((sqR K3 m).add (sumSq m (fun i => interpD K3 m (fun q => F i (emb e q))) r) (LibAccSqZero.cst K3 (K3.neg V0) m)) q = _
      rw [← LibAccTopDeg.add_eq, LibAccCube1.ev_add, sumSq_ev, LibAccALMSol.ev_cst]
      have kc := ksum_congr (fun i q => ev K3 m (interpD K3 m (fun q => F i (emb e q))) q) F q (emb e q) r
        (fun i _ => interpD_ev K3 m _ (fun p p' hp => hF i _ _ (fun z _ => by
          show cond (inBlk m j z) (p (z - j * m)) _ = cond (inBlk m j z) (p' (z - j * m)) _
          cases hb : inBlk m j z
          · rfl
          · exact hp _ (off_lt m j z hb))) q)
      rw [kc]
    have h0 : ∀ e, e < 2 ^ j → ev K3 m (P e) (fun _ => false) = K3.zero := fun e _ => by
      rw [evP]
      have hk : ksum K3 F (emb e (fun _ => false)) r = V0 := by
        show ksum K3 F (emb e (fun _ => false)) r = ksum K3 F (fun _ => false) r
        rw [← hV (Eps j e)]
        exact ksum_congr _ _ _ _ r (fun i _ => hF i _ _ (fun z _ => by
          show cond (inBlk m j z) false (ptB m qs (Eps j e) j z) = ptB m qs (Eps j e) j z
          cases hb : inBlk m j z
          · rfl
          · rw [ptB_out m qs (Eps j e) j z (inBlk_lo m j z hb)]; rfl))
      rw [hk]; exact K3.add_neg V0
    have hT : (2 ^ j + B) * (s + s) < m :=
      Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.add_le_add_right (pow_mono2 j k (Nat.le_of_lt hjk)) B)) hm
    let P' : Nat → Sq (ZN 2) m := fun e => cond (Nat.blt e (2 ^ j)) (P e) (L (e - 2 ^ j) j)
    have hdeg' : ∀ e, degLe K3 m (P' e) s := fun e => by
      show degLe K3 m (cond (Nat.blt e (2 ^ j)) (P e) (L (e - 2 ^ j) j)) s
      cases Nat.blt e (2 ^ j)
      · exact hLd _ _
      · exact hdeg e
    have h0' : ∀ e, e < 2 ^ j + B → ev K3 m (P' e) (fun _ => false) = K3.zero := fun e he => by
      show ev K3 m (cond (Nat.blt e (2 ^ j)) (P e) (L (e - 2 ^ j) j)) (fun _ => false) = K3.zero
      cases eb : Nat.blt e (2 ^ j)
      · exact hL0 _ _
      · exact h0 e (Nat.le_of_ble_eq_true eb)
    match tb_step m s (2 ^ j + B) P' hdeg' h0' with
    | .inl hle => exact absurd (Nat.lt_of_le_of_lt hle hT) (Nat.lt_irrefl m)
    | .inr ⟨q, hq, hz'⟩ =>
      have hz : ∀ e, e < 2 ^ j → ev K3 m (P e) q = K3.zero := fun e he => by
        have := hz' e (Nat.lt_of_lt_of_le he (Nat.le_add_right _ _))
        rw [show P' e = P e from by show cond (Nat.blt e (2 ^ j)) (P e) (L (e - 2 ^ j) j) = P e; rw [blt_t he]; rfl] at this
        exact this
      have hzL : ∀ b, b < B → ev K3 m (L b j) q = K3.zero := fun b hb => by
        have := hz' (2 ^ j + b) (Nat.add_lt_add_left hb _)
        rw [show P' (2 ^ j + b) = L b j from by
          show cond (Nat.blt (2 ^ j + b) (2 ^ j)) (P (2 ^ j + b)) (L (2 ^ j + b - 2 ^ j) j) = L b j
          rw [blt_f (Nat.le_add_right _ _), LibAccW65Sum.add_sub_l]; rfl] at this
        exact this
      let qs' : Nat → Nat → Bool := fun i => cond (Nat.beq i j) q (qs i)
      refine ⟨qs', fun i hi => ?_, fun i hi b hb => ?_, fun ε => ?_⟩
      · show allF (cond (Nat.beq i j) q (qs i)) m = false
        cases e : Nat.beq i j
        · exact hne i (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hi) (fun q' => by rw [q', LibMod.beq_self] at e; exact Bool.noConfusion e))
        · exact hq
      · show ev K3 m (L b i) (cond (Nat.beq i j) q (qs i)) = K3.zero
        cases e : Nat.beq i j
        · exact hLz i (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hi) (fun q' => by rw [q', LibMod.beq_self] at e; exact Bool.noConfusion e)) b hb
        · rw [Nat.eq_of_beq_eq_true e]; exact hzL b hb
      · have hcongr : ∀ x, ptB m qs' ε j x = ptB m qs ε j x := ptB_congr m qs' qs ε ε j (fun _ _ => rfl)
          (fun i hi l => by
            show cond (Nat.beq i j) q (qs i) l = qs i l
            rw [LibAccSig3NLogN.beq_false_of_ne _ _ (fun q' => by rw [q'] at hi; exact Nat.lt_irrefl j hi)]; rfl)
        cases hε : ε j
        · rw [← hV ε]
          exact ksum_congr _ _ _ _ r (fun i _ => hF i _ _ (fun z _ => by
            show cond (inBlk m j z) (ε j && qs' j (z - j * m)) (ptB m qs' ε j z) = ptB m qs ε j z
            rw [hε, hcongr z]
            cases hb : inBlk m j z
            · rfl
            · rw [ptB_out m qs ε j z (inBlk_lo m j z hb)]; rfl))
        · obtain ⟨e, he, hEe⟩ := Eps_onto j ε
          have z0 := hz e he
          rw [evP] at z0
          have kv : ksum K3 F (emb e q) r = ksum K3 F (fun _ => false) r := LibAccALMSol.sub_zero_eq K3 _ _ z0
          rw [← kv]
          exact ksum_congr _ _ _ _ r (fun i _ => hF i _ _ (fun z _ => by
            show cond (inBlk m j z) (ε j && qs' j (z - j * m)) (ptB m qs' ε j z)
              = cond (inBlk m j z) (q (z - j * m)) (ptB m qs (Eps j e) j z)
            rw [hε, hcongr z, ptB_congr m qs qs ε (Eps j e) j (fun i hi => (hEe i hi).symm) (fun _ _ _ => rfl) z]
            show cond (inBlk m j z) (true && cond (Nat.beq j j) q (qs j) (z - j * m)) _ = _
            rw [LibMod.beq_self]; rfl))

end LibAccTBLadderL

#print axioms LibAccTBLadderL.ladderL
