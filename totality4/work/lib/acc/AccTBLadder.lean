/-
  lib/acc/AccTBLadder.lean — T46 shared library, P vs NP cell 5' (round 1010, W66small ladder TB5b).
  **Tardos-Barrington Lemma 3 over F_3, coarse sizes** (Comput. Complexity 7 (1998), original checked). Let
  V x = F 0 x + ... + F (r-1) x in F_3, where gate i reads only the positions with S i, at most s of them in each
  block of m consecutive positions (blocks j < k, inBlk). If 2^k (2s) < m, there are nonempty subsets qs j of the
  blocks j < k (allF (qs j) m = false) such that for every sign pattern ε the point ptB (the union of the qs j with
  ε j = true) has V equal to V at the origin (ladder). Each step applies AccTBStep.tb_step to the 2^j polynomials
  P_e = sum_i interpD (F i on block j over the pattern Eps j e) - V(0), of degree <= s (AccInterpD). Tools: ptB_out,
  ptB_congr, off_lt, sumSq, ksum_congr, allF_wit. Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccInterpD
namespace LibAccTBLadder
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

/-- Block j of size m: j*m <= x < j*m + m. -/
def inBlk (m j x : Nat) : Bool := Nat.ble (j * m) x && Nat.blt x (j * m + m)

/-- The point made of the chosen subsets qs i of the blocks i < j with ε i = true. -/
def ptB (m : Nat) (qs : Nat → Nat → Bool) (ε : Nat → Bool) : Nat → Nat → Bool
  | 0 => fun _ => false
  | j + 1 => fun x => cond (inBlk m j x) (ε j && qs j (x - j * m)) (ptB m qs ε j x)

theorem inBlk_lo (m j x : Nat) (h : inBlk m j x = true) : j * m ≤ x := by
  have h' : (Nat.ble (j * m) x && Nat.blt x (j * m + m)) = true := h
  cases e : Nat.ble (j * m) x
  · rw [e] at h'; exact absurd h' (fun q => Bool.noConfusion q)
  · exact Nat.le_of_ble_eq_true e

theorem inBlk_hi (m j x : Nat) (h : inBlk m j x = true) : x < j * m + m := by
  have h' : (Nat.ble (j * m) x && Nat.blt x (j * m + m)) = true := h
  cases e : Nat.blt x (j * m + m)
  · rw [e, Bool.and_false] at h'; exact absurd h' (fun q => Bool.noConfusion q)
  · exact Nat.le_of_ble_eq_true e

theorem inBlk_of (m j x : Nat) (h1 : j * m ≤ x) (h2 : x < j * m + m) : inBlk m j x = true := by
  show (Nat.ble (j * m) x && Nat.blt x (j * m + m)) = true
  rw [Nat.ble_eq_true_of_le h1, blt_t h2]; rfl

theorem sub_add_of (a z : Nat) (h : a ≤ z) : a + (z - a) = z := by
  obtain ⟨d, hd⟩ := Nat.le.dest h
  rw [← hd, LibAccW65Sum.add_sub_l]

theorem off_lt (m j x : Nat) (h : inBlk m j x = true) : x - j * m < m := by
  have h1 := inBlk_lo m j x h
  have h2 := inBlk_hi m j x h
  have e := sub_add_of (j * m) x h1
  rw [← e] at h2
  exact Nat.lt_of_add_lt_add_left h2

theorem mul_le_mul_r (a b m : Nat) (h : a ≤ b) : a * m ≤ b * m := Nat.mul_le_mul_right m h

/-- ptB is false from block j on. -/
theorem ptB_out (m : Nat) (qs : Nat → Nat → Bool) (ε : Nat → Bool) : ∀ j x, j * m ≤ x → ptB m qs ε j x = false
  | 0, _, _ => rfl
  | j + 1, x, h => by
    show cond (inBlk m j x) (ε j && qs j (x - j * m)) (ptB m qs ε j x) = false
    have hb : inBlk m j x = false := by
      cases e : inBlk m j x
      · rfl
      · have := inBlk_hi m j x e
        have h2 : (j + 1) * m = j * m + m := Nat.succ_mul j m
        rw [h2] at h; exact absurd (Nat.lt_of_lt_of_le this h) (Nat.lt_irrefl x)
    rw [hb]
    exact ptB_out m qs ε j x (Nat.le_trans (mul_le_mul_r j (j + 1) m (Nat.le_succ j)) h)

theorem ptB_congr (m : Nat) (qs qs' : Nat → Nat → Bool) (ε ε' : Nat → Bool) : ∀ j,
    (∀ i, i < j → ε i = ε' i) → (∀ i, i < j → ∀ l, qs i l = qs' i l) → ∀ x, ptB m qs ε j x = ptB m qs' ε' j x
  | 0, _, _, _ => rfl
  | j + 1, hε, hq, x => by
    show cond (inBlk m j x) (ε j && qs j (x - j * m)) (ptB m qs ε j x)
      = cond (inBlk m j x) (ε' j && qs' j (x - j * m)) (ptB m qs' ε' j x)
    rw [hε j (Nat.lt_succ_self j), hq j (Nat.lt_succ_self j),
      ptB_congr m qs qs' ε ε' j (fun i hi => hε i (Nat.lt_succ_of_lt hi)) (fun i hi => hq i (Nat.lt_succ_of_lt hi)) x]

/-- A nonempty chosen subset gives a nonzero point. -/
theorem allF_wit (q : Nat → Bool) : ∀ m, allF q m = false → ∃ l, l < m ∧ q l = true
  | 0, h => absurd h (fun q => Bool.noConfusion q)
  | m + 1, h => by
    have h' : (!q m && allF q m) = false := h
    cases e : q m
    · rw [e] at h'
      obtain ⟨l, hl, ql⟩ := allF_wit q m h'
      exact ⟨l, Nat.lt_succ_of_lt hl, ql⟩
    · exact ⟨m, Nat.lt_succ_self m, e⟩

theorem pow_mono2 (j k : Nat) (h : j ≤ k) : 2 ^ j ≤ 2 ^ k := by
  obtain ⟨d, hd⟩ := Nat.le.dest h
  rw [← hd]
  have : ∀ d, 2 ^ j ≤ 2 ^ (j + d) := fun d => by
    induction d with
    | zero => exact Nat.le_refl _
    | succ d ih =>
      show 2 ^ j ≤ 2 ^ (j + d) * 2
      exact Nat.le_trans ih (Nat.le_mul_of_pos_right _ (Nat.succ_pos 1))
  exact this d

/-- Sum of cube elements. -/
def sumSq (m : Nat) (G : Nat → Sq (ZN 2) m) : Nat → Sq (ZN 2) m
  | 0 => (sqR K3 m).zero
  | r + 1 => (sqR K3 m).add (sumSq m G r) (G r)

theorem sumSq_deg (m s : Nat) (G : Nat → Sq (ZN 2) m) (h : ∀ i, degLe K3 m (G i) s) : ∀ r, degLe K3 m (sumSq m G r) s
  | 0 => LibAccTopDeg.degLe_zero K3 m s
  | r + 1 => LibAccTopDeg.degLe_add K3 m _ _ s (sumSq_deg m s G h r) (h r)

theorem sumSq_ev (m : Nat) (G : Nat → Sq (ZN 2) m) (q : Nat → Bool) : ∀ r,
    ev K3 m (sumSq m G r) q = ksum K3 (fun i q => ev K3 m (G i) q) q r
  | 0 => by rw [sumSq, ← LibAccTopDeg.zero_eq, LibAccCube1.ev_zero]; rfl
  | r + 1 => by
    show ev K3 m ((sqR K3 m).add (sumSq m G r) (G r)) q = K3.add (ksum K3 (fun i q => ev K3 m (G i) q) q r) (ev K3 m (G r) q)
    rw [← LibAccTopDeg.add_eq, LibAccCube1.ev_add, sumSq_ev m G q r]

theorem ksum_congr (F G : Nat → (Nat → Bool) → ZN 2) (x y : Nat → Bool) : ∀ r, (∀ i, i < r → F i x = G i y) →
    ksum K3 F x r = ksum K3 G y r
  | 0, _ => rfl
  | r + 1, h => by
    show K3.add (ksum K3 F x r) (F r x) = K3.add (ksum K3 G y r) (G r y)
    rw [ksum_congr F G x y r (fun i hi => h i (Nat.lt_succ_of_lt hi)), h r (Nat.lt_succ_self r)]

/-- **Tardos-Barrington ladder over F_3 (coarse sizes).** Let V x = sum of r gate values F i x in F_3, gate i reading
    only the positions with S i, at most s of them inside each block of size m (blocks j < k). If 2^k (2s) < m, there
    are nonempty subsets qs j of the blocks j < k such that for every sign pattern ε the point ptB (the union of the
    qs j with ε j = true) has V equal to V at the origin. -/
theorem ladder (r m s k : Nat) (F : Nat → (Nat → Bool) → ZN 2) (S : Nat → Nat → Bool)
    (hF : ∀ i x y, (∀ z, S i z = true → x z = y z) → F i x = F i y)
    (hS : ∀ i j, j < k → cntS (fun l => S i (j * m + l)) m ≤ s) (hm : 2 ^ k * (s + s) < m) :
    ∀ j, j ≤ k → ∃ qs : Nat → Nat → Bool, (∀ i, i < j → allF (qs i) m = false) ∧
      ∀ ε, ksum K3 F (ptB m qs ε j) r = ksum K3 F (fun _ => false) r
  | 0, _ => ⟨fun _ _ => false, fun i hi => absurd hi (Nat.not_lt_zero i), fun ε => rfl⟩
  | j + 1, hj => by
    have hjk : j < k := Nat.lt_of_succ_le hj
    obtain ⟨qs, hne, hV⟩ := ladder r m s k F S hF hS hm j (Nat.le_of_lt hjk)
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
    have hT : 2 ^ j * (s + s) < m := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (pow_mono2 j k (Nat.le_of_lt hjk))) hm
    match tb_step m s (2 ^ j) P hdeg h0 with
    | .inl hle => exact absurd (Nat.lt_of_le_of_lt hle hT) (Nat.lt_irrefl m)
    | .inr ⟨q, hq, hz⟩ =>
      let qs' : Nat → Nat → Bool := fun i => cond (Nat.beq i j) q (qs i)
      refine ⟨qs', fun i hi => ?_, fun ε => ?_⟩
      · show allF (cond (Nat.beq i j) q (qs i)) m = false
        cases e : Nat.beq i j
        · exact hne i (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hi) (fun q' => by rw [q', LibMod.beq_self] at e; exact Bool.noConfusion e))
        · exact hq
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

end LibAccTBLadder

#print axioms LibAccTBLadder.inBlk
#print axioms LibAccTBLadder.ptB
#print axioms LibAccTBLadder.inBlk_lo
#print axioms LibAccTBLadder.inBlk_hi
#print axioms LibAccTBLadder.inBlk_of
#print axioms LibAccTBLadder.sub_add_of
#print axioms LibAccTBLadder.off_lt
#print axioms LibAccTBLadder.mul_le_mul_r
#print axioms LibAccTBLadder.ptB_out
#print axioms LibAccTBLadder.ptB_congr
#print axioms LibAccTBLadder.allF_wit
#print axioms LibAccTBLadder.pow_mono2
#print axioms LibAccTBLadder.sumSq
#print axioms LibAccTBLadder.sumSq_deg
#print axioms LibAccTBLadder.sumSq_ev
#print axioms LibAccTBLadder.ksum_congr
#print axioms LibAccTBLadder.ladder
