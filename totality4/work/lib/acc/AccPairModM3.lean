/-
  lib/acc/AccPairModM3.lean — T46 shared library, P vs NP cell 5' (round 490, depth 3 for every modulus m). AccPairTouch3
  and AccPairWire3 with 6 replaced by any m > 0: a depth-3 MOD_m circuit C3M computing the inner product of two blocks
  of m inputs has a middle gate reaching both blocks (pair_touch3M); for fkM, k*k <= k + sum_g R_g^2 (dep3_fkM), and
  with every middle gate reaching at most F blocks, k*k <= k + F*P, P = input-to-middle paths (dep3_fkPM).
    midM, C3M, nzM, reachM, sw_agree, emb_diffA, emb_diffB, botA, botB, gsum_md, term_zero, nz_false, midA, midB,
    pair_touch3M, dep3_fkM, reach_leM, dep3_fkPM
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccPairModM
import lib.acc.AccPairWire3
namespace LibAccPairModM3
set_option autoImplicit false
open LibMod
open LibAccMod2Affine (sw)
open LibAccDep2Sep (gsum gsum_congr)
open LibAccHashSum (gsum_add gsum_swap)
open LibAccHashCnt (ind)
open LibAccHashAvg (gsum_le gsum_mul)
open LibAccRowSig (cond_split)
open LibAccPairTouch (ipB uv anyT anyT_true anyT_false ip_ev ip_zero)
open LibAccPairCount (pair_count pair_countF)
open LibAccPairWire (ind_any)
open LibAccPairWire3 (ind_and2)
open LibAccPairModM (md0 embM blkM tchM zero_of_tchM fkM fk_embM faninM tch_le_faninM)

def midM (m n r : Nat) (a hb cw : Nat → Nat → Nat) (g : Nat) (x : Nat → Bool) : Nat :=
  gsum (fun j => cw g j * hb j (md m (sw (a j) x n))) r

/-- a depth-3 MOD_m circuit. -/
def C3M (m n r q : Nat) (a hb cw hm : Nat → Nat → Nat) (T : Nat → Bool) (x : Nat → Bool) : Bool :=
  T (md m (gsum (fun g => hm g (md m (midM m n r a hb cw g x))) q))

def nzM (m v : Nat) : Bool := !(Nat.beq (md m v) 0)

def reachM (m r : Nat) (a cw : Nat → Nat → Nat) (g b : Nat) : Bool := anyT (fun j => tchM m (a j) b && nzM m (cw g j)) r


theorem sw_agree (m : Nat) (hpos : 0 < m) (a : Nat → Nat) (x x' : Nat → Bool) : ∀ n, (∀ j, j < n → x j ≠ x' j → md m (a j) = 0) →
    md m (sw a x n) = md m (sw a x' n)
  | 0, _ => rfl
  | n + 1, h => by
    show md m (sw a x n + cond (x n) (a n) 0) = md m (sw a x' n + cond (x' n) (a n) 0)
    have e : md m (cond (x n) (a n) 0) = md m (cond (x' n) (a n) 0) := by
      cases hx : x n <;> cases hx' : x' n
      · rfl
      · have z := h n (Nat.lt_succ_self n) (by rw [hx, hx']; exact fun e => Bool.noConfusion e)
        show md m 0 = md m (a n); rw [z, md0 m hpos]
      · have z := h n (Nat.lt_succ_self n) (by rw [hx, hx']; exact fun e => Bool.noConfusion e)
        show md m (a n) = md m 0; rw [z, md0 m hpos]
      · rfl
    rw [md_add hpos, sw_agree m hpos a x x' n (fun j hj => h j (Nat.lt_succ_of_lt hj)), e,
      ← md_add hpos]

theorem emb_diffA (m b c : Nat) (w z z' : Nat → Bool) (j : Nat) (h : embM m b c w z j ≠ embM m b c w z' j) :
    blkM m c j = true := by
  have hv : ∀ t : Nat → Bool, embM m b c w t j = cond (blkM m b j) (w (md m j)) (blkM m c j && t (md m j)) := fun _ => rfl
  rw [hv, hv] at h
  cases hb : blkM m b j
  · cases hc : blkM m c j
    · rw [hb, hc] at h; exact absurd rfl h
    · rfl
  · rw [hb] at h; exact absurd rfl h

theorem emb_diffB (m b c : Nat) (w w' z : Nat → Bool) (j : Nat) (h : embM m b c w z j ≠ embM m b c w' z j) :
    blkM m b j = true := by
  have hv : ∀ t : Nat → Bool, embM m b c t z j = cond (blkM m b j) (t (md m j)) (blkM m c j && z (md m j)) := fun _ => rfl
  rw [hv, hv] at h
  cases hb : blkM m b j
  · rw [hb] at h; exact absurd rfl h
  · rfl

theorem botA (m : Nat) (hpos : 0 < m) (n b c : Nat) (a : Nat → Nat) (ht : tchM m a c = false) (w z z' : Nat → Bool) :
    md m (sw a (embM m b c w z) n) = md m (sw a (embM m b c w z') n) :=
  sw_agree m hpos a _ _ n (fun j _ hne => zero_of_tchM m hpos a c j ht (emb_diffA m b c w z z' j hne))

theorem botB (m : Nat) (hpos : 0 < m) (n b c : Nat) (a : Nat → Nat) (ht : tchM m a b = false) (w w' z : Nat → Bool) :
    md m (sw a (embM m b c w z) n) = md m (sw a (embM m b c w' z) n) :=
  sw_agree m hpos a _ _ n (fun j _ hne => zero_of_tchM m hpos a b j ht (emb_diffB m b c w w' z j hne))

theorem gsum_md (m : Nat) (hpos : 0 < m) (f f' : Nat → Nat) : ∀ r, (∀ j, j < r → md m (f j) = md m (f' j)) → md m (gsum f r) = md m (gsum f' r)
  | 0, _ => rfl
  | r + 1, h => by
    show md m (gsum f r + f r) = md m (gsum f' r + f' r)
    rw [md_add hpos, gsum_md m hpos f f' r (fun j hj => h j (Nat.lt_succ_of_lt hj)),
      h r (Nat.lt_succ_self r), ← md_add hpos]

theorem term_zero (m : Nat) (hpos : 0 < m) (cg v v' : Nat) (hz : md m cg = 0) : md m (cg * v) = md m (cg * v') := by
  rw [md_mul hpos, hz, Nat.zero_mul, md_mul hpos cg v', hz, Nat.zero_mul]

theorem nz_false (m : Nat) {v : Nat} (h : nzM m v = false) : md m v = 0 := by
  cases q : Nat.beq (md m v) 0
  · have w : (!Nat.beq (md m v) 0) = false := h
    rw [q] at w; exact Bool.noConfusion w
  · exact LibMod.beq_true q

theorem midA (m : Nat) (hpos : 0 < m) (n r b c : Nat) (a hb cw : Nat → Nat → Nat) (g : Nat) (hr : reachM m r a cw g c = false)
    (w z z' : Nat → Bool) : md m (midM m n r a hb cw g (embM m b c w z)) = md m (midM m n r a hb cw g (embM m b c w z')) :=
  gsum_md m hpos _ _ r (fun j hj => by
    have p := anyT_false _ r hr j hj
    cases ht : tchM m (a j) c
    · rw [botA m hpos n b c (a j) ht w z z']
    · rw [ht, Bool.true_and] at p
      exact term_zero m hpos _ _ _ (nz_false m p))

theorem midB (m : Nat) (hpos : 0 < m) (n r b c : Nat) (a hb cw : Nat → Nat → Nat) (g : Nat) (hr : reachM m r a cw g b = false)
    (w w' z : Nat → Bool) : md m (midM m n r a hb cw g (embM m b c w z)) = md m (midM m n r a hb cw g (embM m b c w' z)) :=
  gsum_md m hpos _ _ r (fun j hj => by
    have p := anyT_false _ r hr j hj
    cases ht : tchM m (a j) b
    · rw [botB m hpos n b c (a j) ht w w' z]
    · rw [ht, Bool.true_and] at p
      exact term_zero m hpos _ _ _ (nz_false m p))

/-- **At depth 3 every block pair needs a middle gate reaching both blocks.** -/
theorem pair_touch3M (m : Nat) (hpos : 0 < m) (n r q : Nat) (a hb cw hm : Nat → Nat → Nat) (T : Nat → Bool) (b c : Nat)
    (hc : ∀ y z : Nat → Bool, C3M m n r q a hb cw hm T (embM m b c y z) = ipB y z m) :
    ∃ g, g < q ∧ reachM m r a cw g b = true ∧ reachM m r a cw g c = true := by
  cases hk : anyT (fun g => reachM m r a cw g b && reachM m r a cw g c) q
  · exfalso
    have no2 := anyT_false _ q hk
    let Z0 : Nat → Bool := fun _ => false
    let As : (Nat → Bool) → Nat := fun w =>
      gsum (fun g => cond (!reachM m r a cw g c) (hm g (md m (midM m n r a hb cw g (embM m b c w Z0)))) 0) q
    let Rs : (Nat → Bool) → (Nat → Bool) → Nat := fun w z =>
      gsum (fun g => cond (!reachM m r a cw g c) 0 (hm g (md m (midM m n r a hb cw g (embM m b c w z))))) q
    have key : ∀ w z : Nat → Bool, gsum (fun g => hm g (md m (midM m n r a hb cw g (embM m b c w z)))) q = As w + Rs w z := by
      intro w z
      show _ = gsum _ q + gsum _ q
      rw [← gsum_add]
      apply gsum_congr
      intro g _
      rw [← cond_split]
      cases hr : reachM m r a cw g c
      · show hm g (md m (midM m n r a hb cw g (embM m b c w z))) = hm g (md m (midM m n r a hb cw g (embM m b c w Z0)))
        rw [midA m hpos n r b c a hb cw g hr w z Z0]
      · rfl
    have rest : ∀ y y' z : Nat → Bool, Rs y z = Rs y' z := by
      intro y y' z
      apply gsum_congr
      intro g hg
      cases hr : reachM m r a cw g c
      · rfl
      · show hm g (md m (midM m n r a hb cw g (embM m b c y z))) = hm g (md m (midM m n r a hb cw g (embM m b c y' z)))
        have w := no2 g hg
        rw [hr, Bool.and_true] at w
        rw [midB m hpos n r b c a hb cw g w y y' z]
    have rows : ∀ y y' z : Nat → Bool, md m (As y) = md m (As y') →
        C3M m n r q a hb cw hm T (embM m b c y z) = C3M m n r q a hb cw hm T (embM m b c y' z) := by
      intro y y' z he
      show T (md m (gsum (fun g => hm g (md m (midM m n r a hb cw g (embM m b c y z)))) q))
        = T (md m (gsum (fun g => hm g (md m (midM m n r a hb cw g (embM m b c y' z)))) q))
      rw [key y z, key y' z, rest y y' z, md_add hpos, he, ← md_add hpos]
    obtain ⟨i, j, hij, hj6, heq⟩ := LibAccPhpEq.php_eq m (fun i => md m (As (uv i)))
      (fun i _ => md_lt hpos _)
    match j, hij, hj6 with
    | 0, h0, _ => exact absurd h0 (Nat.not_lt_zero i)
    | j' + 1, hij', hj6' =>
      have r1 := rows (uv i) (uv (j' + 1)) (fun s => Nat.beq s j') heq
      rw [hc, hc] at r1
      have v2 : ipB (uv (j' + 1)) (fun s => Nat.beq s j') m = true := by
        show ipB (fun s => Nat.beq s j') (fun s => Nat.beq s j') m = true
        rw [ip_ev, LibAccSignQ.blt_lt (Nat.lt_of_succ_le hj6'), LibMod.beq_self]; rfl
      have v1 : ipB (uv i) (fun s => Nat.beq s j') m = false := by
        match i, hij' with
        | 0, _ => exact ip_zero _ m
        | i' + 1, hi =>
          show ipB (fun s => Nat.beq s i') (fun s => Nat.beq s j') m = false
          rw [ip_ev, LibAccMod2Affine.beq_ne (Nat.ne_of_lt (Nat.lt_of_succ_lt_succ hi)), Bool.and_false]
      rw [v1, v2] at r1
      exact Bool.noConfusion r1
  · obtain ⟨g, hg, hb2⟩ := anyT_true _ q hk
    refine ⟨g, hg, ?_, ?_⟩
    · cases e : reachM m r a cw g b
      · rw [e] at hb2; exact Bool.noConfusion hb2
      · rfl
    · cases e : reachM m r a cw g c
      · rw [e, Bool.and_false] at hb2; exact Bool.noConfusion hb2
      · rfl

/-- **Depth-3 MOD_6 circuits for fk.** -/
theorem dep3_fkM (m : Nat) (hpos : 0 < m) (n r q k : Nat) (a hb cw hm : Nat → Nat → Nat) (T : Nat → Bool)
    (hC : ∀ x, C3M m n r q a hb cw hm T x = fkM m x k) :
    k * k ≤ k + gsum (fun g => gsum (fun b => ind (reachM m r a cw g b)) k * gsum (fun b => ind (reachM m r a cw g b)) k) q := by
  apply pair_count k q (fun g b => reachM m r a cw g b)
  intro b c hbk hck hne
  match Nat.lt_or_ge b c with
  | .inl l => exact pair_touch3M m hpos n r q a hb cw hm T b c (fun y z => (hC _).trans (fk_embM m k b c l hck y z))
  | .inr g =>
    have l : c < b := Nat.lt_of_le_of_ne g (fun e => hne e.symm)
    obtain ⟨g0, hg, h1, h2⟩ := pair_touch3M m hpos n r q a hb cw hm T c b (fun y z => (hC _).trans (fk_embM m k c b l hbk y z))
    exact ⟨g0, hg, h2, h1⟩


theorem reach_leM (m r k : Nat) (a cw : Nat → Nat → Nat) (g : Nat) :
    gsum (fun b => ind (reachM m r a cw g b)) k ≤ gsum (fun j => ind (nzM m (cw g j)) * faninM m (a j) (m * k)) r := by
  have s1 : gsum (fun b => ind (reachM m r a cw g b)) k ≤
      gsum (fun b => gsum (fun j => ind (tchM m (a j) b && nzM m (cw g j))) r) k :=
    gsum_le _ _ k (fun b _ => ind_any _ r)
  rw [gsum_swap (fun b j => ind (tchM m (a j) b && nzM m (cw g j))) r k] at s1
  refine Nat.le_trans s1 (gsum_le _ _ r (fun j _ => ?_))
  have e : gsum (fun b => ind (tchM m (a j) b && nzM m (cw g j))) k = ind (nzM m (cw g j)) * gsum (fun b => ind (tchM m (a j) b)) k := by
    rw [← gsum_mul]
    apply gsum_congr
    intro b _
    exact ind_and2 _ _
  rw [e]
  exact Nat.mul_le_mul_left _ (tch_le_faninM m (a j) k)

/-- **Depth-3 MOD_6 circuits for fk, in input-to-middle paths.** -/
theorem dep3_fkPM (m : Nat) (hpos : 0 < m) (n r q k F : Nat) (a hb cw hm : Nat → Nat → Nat) (T : Nat → Bool)
    (hC : ∀ x, C3M m n r q a hb cw hm T x = fkM m x k)
    (hF : ∀ g, g < q → gsum (fun b => ind (reachM m r a cw g b)) k ≤ F) :
    k * k ≤ k + F * gsum (fun g => gsum (fun j => ind (nzM m (cw g j)) * faninM m (a j) (m * k)) r) q := by
  have p := pair_countF k q F (fun g b => reachM m r a cw g b) (fun b c hbk hck hne => by
    match Nat.lt_or_ge b c with
    | .inl l => exact pair_touch3M m hpos n r q a hb cw hm T b c (fun y z => (hC _).trans (fk_embM m k b c l hck y z))
    | .inr g =>
      have l : c < b := Nat.lt_of_le_of_ne g (fun e => hne e.symm)
      obtain ⟨g0, hg, h1, h2⟩ := pair_touch3M m hpos n r q a hb cw hm T c b
        (fun y z => (hC _).trans (fk_embM m k c b l hbk y z))
      exact ⟨g0, hg, h2, h1⟩) hF
  exact Nat.le_trans p (Nat.add_le_add_left (Nat.mul_le_mul_left F (gsum_le _ _ q (fun g _ => reach_leM m r k a cw g))) k)

end LibAccPairModM3

#print axioms LibAccPairModM3.sw_agree
#print axioms LibAccPairModM3.emb_diffA
#print axioms LibAccPairModM3.emb_diffB
#print axioms LibAccPairModM3.botA
#print axioms LibAccPairModM3.botB
#print axioms LibAccPairModM3.gsum_md
#print axioms LibAccPairModM3.term_zero
#print axioms LibAccPairModM3.nz_false
#print axioms LibAccPairModM3.midA
#print axioms LibAccPairModM3.midB
#print axioms LibAccPairModM3.pair_touch3M
#print axioms LibAccPairModM3.dep3_fkM
#print axioms LibAccPairModM3.reach_leM
#print axioms LibAccPairModM3.dep3_fkPM
