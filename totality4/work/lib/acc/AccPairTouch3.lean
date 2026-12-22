/-
  lib/acc/AccPairTouch3.lean — T46 shared library, P vs NP cell 5' (round 482, wall W63: the block-pair argument at
  depth 3). C3: bottom gates j read sw (a j) x mod 6 and emit hb j; middle gates g read the weighted sum
  mid g x = sum_j cw g j * (bottom j) mod 6 and emit hm g; the top reads the sum of the middle outputs mod 6 through
  any T. reach g b: some bottom with a nonzero weight mod 6 in block b feeds g with a nonzero weight mod 6. If C3
  computes the inner product of blocks b and c (others zero), some middle gate reaches both blocks (pair_touch3):
  a middle gate not reaching c does not see block c (midA, via sw_agree and botA), one not reaching b does not see
  block b (midB), so the row of y is fixed by one value mod 6 and php_eq gives two of the 7 rows 0, e_0..e_5 equal.
  With AccPairCount: k*k <= k + sum_g R_g^2 for every C3 computing AccPairFk.fk (dep3_fk), R_g = blocks reached by g.
    mid, C3, nz, reach, md_zero6, sw_agree, emb_diffA, emb_diffB, botA, botB, gsum_md, term_zero, nz_false, midA, midB,
    pair_touch3, dep3_fk
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccPairFk
namespace LibAccPairTouch3
set_option autoImplicit false
open LibMod
open LibAccMod2Affine (sw)
open LibAccDep2Sep (gsum gsum_congr)
open LibAccHashSum (gsum_add)
open LibAccHashCnt (ind)
open LibAccRowSig (cond_split)
open LibAccPairTouch (emb blk tch ipB uv anyT anyT_true anyT_false zero_of_tch ip_ev ip_zero)
open LibAccPairCount (pair_count)
open LibAccPairFk (fk fk_emb)

def mid (n r : Nat) (a hb cw : Nat → Nat → Nat) (g : Nat) (x : Nat → Bool) : Nat :=
  gsum (fun j => cw g j * hb j (md 6 (sw (a j) x n))) r

/-- a depth-3 MOD_6 circuit. -/
def C3 (n r q : Nat) (a hb cw hm : Nat → Nat → Nat) (T : Nat → Bool) (x : Nat → Bool) : Bool :=
  T (md 6 (gsum (fun g => hm g (md 6 (mid n r a hb cw g x))) q))

def nz (v : Nat) : Bool := !(Nat.beq (md 6 v) 0)

def reach (r : Nat) (a cw : Nat → Nat → Nat) (g b : Nat) : Bool := anyT (fun j => tch (a j) b && nz (cw g j)) r

theorem md_zero6 : md 6 0 = 0 := md_of_lt (by decide : 0 < 6) (by decide : 0 < 6)

theorem sw_agree (a : Nat → Nat) (x x' : Nat → Bool) : ∀ n, (∀ j, j < n → x j ≠ x' j → md 6 (a j) = 0) →
    md 6 (sw a x n) = md 6 (sw a x' n)
  | 0, _ => rfl
  | n + 1, h => by
    show md 6 (sw a x n + cond (x n) (a n) 0) = md 6 (sw a x' n + cond (x' n) (a n) 0)
    have e : md 6 (cond (x n) (a n) 0) = md 6 (cond (x' n) (a n) 0) := by
      cases hx : x n <;> cases hx' : x' n
      · rfl
      · have z := h n (Nat.lt_succ_self n) (by rw [hx, hx']; exact fun e => Bool.noConfusion e)
        show md 6 0 = md 6 (a n); rw [z, md_zero6]
      · have z := h n (Nat.lt_succ_self n) (by rw [hx, hx']; exact fun e => Bool.noConfusion e)
        show md 6 (a n) = md 6 0; rw [z, md_zero6]
      · rfl
    rw [md_add (by decide : 0 < 6), sw_agree a x x' n (fun j hj => h j (Nat.lt_succ_of_lt hj)), e,
      ← md_add (by decide : 0 < 6)]

theorem emb_diffA (b c : Nat) (w z z' : Nat → Bool) (j : Nat) (h : emb b c w z j ≠ emb b c w z' j) :
    blk c j = true := by
  have hv : ∀ t : Nat → Bool, emb b c w t j = cond (blk b j) (w (md 6 j)) (blk c j && t (md 6 j)) := fun _ => rfl
  rw [hv, hv] at h
  cases hb : blk b j
  · cases hc : blk c j
    · rw [hb, hc] at h; exact absurd rfl h
    · rfl
  · rw [hb] at h; exact absurd rfl h

theorem emb_diffB (b c : Nat) (w w' z : Nat → Bool) (j : Nat) (h : emb b c w z j ≠ emb b c w' z j) :
    blk b j = true := by
  have hv : ∀ t : Nat → Bool, emb b c t z j = cond (blk b j) (t (md 6 j)) (blk c j && z (md 6 j)) := fun _ => rfl
  rw [hv, hv] at h
  cases hb : blk b j
  · rw [hb] at h; exact absurd rfl h
  · rfl

theorem botA (n b c : Nat) (a : Nat → Nat) (ht : tch a c = false) (w z z' : Nat → Bool) :
    md 6 (sw a (emb b c w z) n) = md 6 (sw a (emb b c w z') n) :=
  sw_agree a _ _ n (fun j _ hne => zero_of_tch a c j ht (emb_diffA b c w z z' j hne))

theorem botB (n b c : Nat) (a : Nat → Nat) (ht : tch a b = false) (w w' z : Nat → Bool) :
    md 6 (sw a (emb b c w z) n) = md 6 (sw a (emb b c w' z) n) :=
  sw_agree a _ _ n (fun j _ hne => zero_of_tch a b j ht (emb_diffB b c w w' z j hne))

theorem gsum_md (f f' : Nat → Nat) : ∀ r, (∀ j, j < r → md 6 (f j) = md 6 (f' j)) → md 6 (gsum f r) = md 6 (gsum f' r)
  | 0, _ => rfl
  | r + 1, h => by
    show md 6 (gsum f r + f r) = md 6 (gsum f' r + f' r)
    rw [md_add (by decide : 0 < 6), gsum_md f f' r (fun j hj => h j (Nat.lt_succ_of_lt hj)),
      h r (Nat.lt_succ_self r), ← md_add (by decide : 0 < 6)]

theorem term_zero (cg v v' : Nat) (hz : md 6 cg = 0) : md 6 (cg * v) = md 6 (cg * v') := by
  rw [md_mul (by decide : 0 < 6), hz, Nat.zero_mul, md_mul (by decide : 0 < 6) cg v', hz, Nat.zero_mul]

theorem nz_false {v : Nat} (h : nz v = false) : md 6 v = 0 := by
  cases q : Nat.beq (md 6 v) 0
  · have w : (!Nat.beq (md 6 v) 0) = false := h
    rw [q] at w; exact Bool.noConfusion w
  · exact LibMod.beq_true q

theorem midA (n r b c : Nat) (a hb cw : Nat → Nat → Nat) (g : Nat) (hr : reach r a cw g c = false)
    (w z z' : Nat → Bool) : md 6 (mid n r a hb cw g (emb b c w z)) = md 6 (mid n r a hb cw g (emb b c w z')) :=
  gsum_md _ _ r (fun j hj => by
    have p := anyT_false _ r hr j hj
    cases ht : tch (a j) c
    · rw [botA n b c (a j) ht w z z']
    · rw [ht, Bool.true_and] at p
      exact term_zero _ _ _ (nz_false p))

theorem midB (n r b c : Nat) (a hb cw : Nat → Nat → Nat) (g : Nat) (hr : reach r a cw g b = false)
    (w w' z : Nat → Bool) : md 6 (mid n r a hb cw g (emb b c w z)) = md 6 (mid n r a hb cw g (emb b c w' z)) :=
  gsum_md _ _ r (fun j hj => by
    have p := anyT_false _ r hr j hj
    cases ht : tch (a j) b
    · rw [botB n b c (a j) ht w w' z]
    · rw [ht, Bool.true_and] at p
      exact term_zero _ _ _ (nz_false p))

/-- **At depth 3 every block pair needs a middle gate reaching both blocks.** -/
theorem pair_touch3 (n r q : Nat) (a hb cw hm : Nat → Nat → Nat) (T : Nat → Bool) (b c : Nat)
    (hc : ∀ y z : Nat → Bool, C3 n r q a hb cw hm T (emb b c y z) = ipB y z 6) :
    ∃ g, g < q ∧ reach r a cw g b = true ∧ reach r a cw g c = true := by
  cases hk : anyT (fun g => reach r a cw g b && reach r a cw g c) q
  · exfalso
    have no2 := anyT_false _ q hk
    let Z0 : Nat → Bool := fun _ => false
    let As : (Nat → Bool) → Nat := fun w =>
      gsum (fun g => cond (!reach r a cw g c) (hm g (md 6 (mid n r a hb cw g (emb b c w Z0)))) 0) q
    let Rs : (Nat → Bool) → (Nat → Bool) → Nat := fun w z =>
      gsum (fun g => cond (!reach r a cw g c) 0 (hm g (md 6 (mid n r a hb cw g (emb b c w z))))) q
    have key : ∀ w z : Nat → Bool, gsum (fun g => hm g (md 6 (mid n r a hb cw g (emb b c w z)))) q = As w + Rs w z := by
      intro w z
      show _ = gsum _ q + gsum _ q
      rw [← gsum_add]
      apply gsum_congr
      intro g _
      rw [← cond_split]
      cases hr : reach r a cw g c
      · show hm g (md 6 (mid n r a hb cw g (emb b c w z))) = hm g (md 6 (mid n r a hb cw g (emb b c w Z0)))
        rw [midA n r b c a hb cw g hr w z Z0]
      · rfl
    have rest : ∀ y y' z : Nat → Bool, Rs y z = Rs y' z := by
      intro y y' z
      apply gsum_congr
      intro g hg
      cases hr : reach r a cw g c
      · rfl
      · show hm g (md 6 (mid n r a hb cw g (emb b c y z))) = hm g (md 6 (mid n r a hb cw g (emb b c y' z)))
        have w := no2 g hg
        rw [hr, Bool.and_true] at w
        rw [midB n r b c a hb cw g w y y' z]
    have rows : ∀ y y' z : Nat → Bool, md 6 (As y) = md 6 (As y') →
        C3 n r q a hb cw hm T (emb b c y z) = C3 n r q a hb cw hm T (emb b c y' z) := by
      intro y y' z he
      show T (md 6 (gsum (fun g => hm g (md 6 (mid n r a hb cw g (emb b c y z)))) q))
        = T (md 6 (gsum (fun g => hm g (md 6 (mid n r a hb cw g (emb b c y' z)))) q))
      rw [key y z, key y' z, rest y y' z, md_add (by decide : 0 < 6), he, ← md_add (by decide : 0 < 6)]
    obtain ⟨i, j, hij, hj6, heq⟩ := LibAccPhpEq.php_eq 6 (fun i => md 6 (As (uv i)))
      (fun i _ => md_lt (by decide) _)
    match j, hij, hj6 with
    | 0, h0, _ => exact absurd h0 (Nat.not_lt_zero i)
    | j' + 1, hij', hj6' =>
      have r1 := rows (uv i) (uv (j' + 1)) (fun s => Nat.beq s j') heq
      rw [hc, hc] at r1
      have v2 : ipB (uv (j' + 1)) (fun s => Nat.beq s j') 6 = true := by
        show ipB (fun s => Nat.beq s j') (fun s => Nat.beq s j') 6 = true
        rw [ip_ev, LibAccSignQ.blt_lt (Nat.lt_of_succ_le hj6'), LibMod.beq_self]; rfl
      have v1 : ipB (uv i) (fun s => Nat.beq s j') 6 = false := by
        match i, hij' with
        | 0, _ => exact ip_zero _ 6
        | i' + 1, hi =>
          show ipB (fun s => Nat.beq s i') (fun s => Nat.beq s j') 6 = false
          rw [ip_ev, LibAccMod2Affine.beq_ne (Nat.ne_of_lt (Nat.lt_of_succ_lt_succ hi)), Bool.and_false]
      rw [v1, v2] at r1
      exact Bool.noConfusion r1
  · obtain ⟨g, hg, hb2⟩ := anyT_true _ q hk
    refine ⟨g, hg, ?_, ?_⟩
    · cases e : reach r a cw g b
      · rw [e] at hb2; exact Bool.noConfusion hb2
      · rfl
    · cases e : reach r a cw g c
      · rw [e, Bool.and_false] at hb2; exact Bool.noConfusion hb2
      · rfl

/-- **Depth-3 MOD_6 circuits for fk.** -/
theorem dep3_fk (n r q k : Nat) (a hb cw hm : Nat → Nat → Nat) (T : Nat → Bool)
    (hC : ∀ x, C3 n r q a hb cw hm T x = fk x k) :
    k * k ≤ k + gsum (fun g => gsum (fun b => ind (reach r a cw g b)) k * gsum (fun b => ind (reach r a cw g b)) k) q := by
  apply pair_count k q (fun g b => reach r a cw g b)
  intro b c hbk hck hne
  match Nat.lt_or_ge b c with
  | .inl l => exact pair_touch3 n r q a hb cw hm T b c (fun y z => (hC _).trans (fk_emb k b c l hck y z))
  | .inr g =>
    have l : c < b := Nat.lt_of_le_of_ne g (fun e => hne e.symm)
    obtain ⟨g0, hg, h1, h2⟩ := pair_touch3 n r q a hb cw hm T c b (fun y z => (hC _).trans (fk_emb k c b l hbk y z))
    exact ⟨g0, hg, h2, h1⟩

end LibAccPairTouch3

#print axioms LibAccPairTouch3.md_zero6
#print axioms LibAccPairTouch3.sw_agree
#print axioms LibAccPairTouch3.emb_diffA
#print axioms LibAccPairTouch3.emb_diffB
#print axioms LibAccPairTouch3.botA
#print axioms LibAccPairTouch3.botB
#print axioms LibAccPairTouch3.gsum_md
#print axioms LibAccPairTouch3.term_zero
#print axioms LibAccPairTouch3.nz_false
#print axioms LibAccPairTouch3.midA
#print axioms LibAccPairTouch3.midB
#print axioms LibAccPairTouch3.pair_touch3
#print axioms LibAccPairTouch3.dep3_fk
