/-
  lib/acc/AccGTSigma.lean — T46 shared library, P vs NP cell 5' (round 1640, MixLB route (1), step 5): the class map
  of the deterministic Grolmusz–Tardos clustering. The variables 0, ..., B L - 1 are cut into L blocks of B places;
  block r contributes the places of its mask ch r to class r, every other variable goes to the dummy class L
  (sg, sg_blk). Then the class-r coefficient of a linear form is the masked block sum (clS_blocks), the class has
  cntPre (ch r) B elements (clN_blocks), and a term is killed by a mask (killB) when every one of its t forms has
  masked block sum 0 modulo m. A mask whose true places carry one key enc m (t coefficients) and which has m >= 1
  trues kills the term (kill_of_mono, via AccGTForms.enc_inj and msum_mono). SIAM J. Comput. 29 (2000), p. 1214.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccGTMask
import lib.acc.AccGTGlue

namespace LibAccGTSigma
open LibMod LibAccGTClust LibAccGTForms LibAccGTAvg LibAccGTMask

/-- the masked block sum Σ_{u < B, w u} f u. -/
def mS (f : Nat → Nat) (w : List Bool) : Nat → Nat
  | 0 => 0
  | u + 1 => mS f w u + cond (maskAt w u) (f u) 0

theorem clS_add (a σ : Nat → Nat) (c n : Nat) : ∀ B,
    clS a σ c (n + B) = clS a σ c n + clS (fun u => a (n + u)) (fun u => σ (n + u)) c B
  | 0 => rfl
  | B + 1 => by
    show clS a σ c (n + B) + cond (Nat.beq (σ (n + B)) c) (a (n + B)) 0 =
      clS a σ c n + (clS (fun u => a (n + u)) (fun u => σ (n + u)) c B + cond (Nat.beq (σ (n + B)) c) (a (n + B)) 0)
    rw [clS_add a σ c n B, Nat.add_assoc]

/-- the class map: place u of block r goes to class r when the mask of block r is true there, else to class L. -/
def sg (B L : Nat) (ch : Nat → List Bool) (n : Nat) : Nat := cond (maskAt (ch (dv B n)) (md B n)) (dv B n) L

theorem sg_blk (B L : Nat) (ch : Nat → List Bool) (r u : Nat) (hu : u < B) :
    sg B L ch (B * r + u) = cond (maskAt (ch r) u) r L := by
  obtain ⟨h1, h2⟩ := md_unique hu (rfl : B * r + u = B * r + u)
  unfold sg
  rw [h1, h2]

/-- the inner sum of the block r' ≠ r is 0. -/
theorem blk_other (a : Nat → Nat) (w : List Bool) (r r' L : Nat) (h1 : r' ≠ r) (h2 : L ≠ r) : ∀ B,
    clS a (fun u => cond (maskAt w u) r' L) r B = 0
  | 0 => rfl
  | B + 1 => by
    show clS a (fun u => cond (maskAt w u) r' L) r B + cond (Nat.beq (cond (maskAt w B) r' L) r) (a B) 0 = 0
    rw [blk_other a w r r' L h1 h2 B]
    cases maskAt w B
    · show 0 + cond (Nat.beq L r) (a B) 0 = 0; rw [LibAccGTBlock.beq_ne h2]; rfl
    · show 0 + cond (Nat.beq r' r) (a B) 0 = 0; rw [LibAccGTBlock.beq_ne h1]; rfl

/-- the inner sum of block r is the masked sum. -/
theorem blk_self (a : Nat → Nat) (w : List Bool) (r L : Nat) (h2 : L ≠ r) : ∀ B,
    clS a (fun u => cond (maskAt w u) r L) r B = mS a w B
  | 0 => rfl
  | B + 1 => by
    show clS a (fun u => cond (maskAt w u) r L) r B + cond (Nat.beq (cond (maskAt w B) r L) r) (a B) 0 =
      mS a w B + cond (maskAt w B) (a B) 0
    rw [blk_self a w r L h2 B]
    cases maskAt w B
    · show mS a w B + cond (Nat.beq L r) (a B) 0 = mS a w B + 0; rw [LibAccGTBlock.beq_ne h2]; rfl
    · show mS a w B + cond (Nat.beq r r) (a B) 0 = mS a w B + a B; rw [LibMod.beq_self]; rfl

theorem clS_congr (a a' σ σ' : Nat → Nat) (c : Nat) : ∀ n, (∀ i, i < n → a i = a' i ∧ σ i = σ' i) →
    clS a σ c n = clS a' σ' c n
  | 0, _ => rfl
  | n + 1, h => by
    show clS a σ c n + cond (Nat.beq (σ n) c) (a n) 0 = clS a' σ' c n + cond (Nat.beq (σ' n) c) (a' n) 0
    rw [clS_congr a a' σ σ' c n (fun i hi => h i (Nat.lt_succ_of_lt hi)), (h n (Nat.lt_succ_self n)).1,
      (h n (Nat.lt_succ_self n)).2]

theorem blk_sum (a : Nat → Nat) (B L : Nat) (ch : Nat → List Bool) (r r' : Nat) :
    clS (fun u => a (B * r' + u)) (fun u => sg B L ch (B * r' + u)) r B =
      clS (fun u => a (B * r' + u)) (fun u => cond (maskAt (ch r') u) r' L) r B :=
  clS_congr _ _ _ _ r B (fun u hu => ⟨rfl, sg_blk B L ch r' u hu⟩)

/-- **the class-r coefficient sum over the first L' blocks.** -/
theorem clS_upto (a : Nat → Nat) (B L : Nat) (ch : Nat → List Bool) (r : Nat) (hr : r < L) : ∀ L',
    clS a (sg B L ch) r (B * L') = cond (LibAccGTIter.ltB r L') (mS (fun u => a (B * r + u)) (ch r) B) 0
  | 0 => rfl
  | L' + 1 => by
    have hL : L ≠ r := fun e => Nat.lt_irrefl r (e ▸ hr)
    show clS a (sg B L ch) r (B * L' + B) = cond (Nat.beq r L' || LibAccGTIter.ltB r L') _ 0
    rw [clS_add, clS_upto a B L ch r hr L', blk_sum]
    cases hb : Nat.beq r L' with
    | true =>
      have e : r = L' := Nat.eq_of_beq_eq_true hb
      rw [← e, LibAccGTIter.ltB_false r r (Nat.le_refl r), blk_self _ _ r L hL B]
      exact Nat.zero_add _
    | false =>
      have hne : L' ≠ r := fun e => by rw [e, LibMod.beq_self] at hb; exact Bool.noConfusion hb
      rw [blk_other _ _ r L' L hne hL B]
      exact Nat.add_zero _

/-- **the class-r coefficient sum is the masked block sum.** -/
theorem clS_blocks (a : Nat → Nat) (B L : Nat) (ch : Nat → List Bool) (r : Nat) (hr : r < L) :
    clS a (sg B L ch) r (B * L) = mS (fun u => a (B * r + u)) (ch r) B := by
  rw [clS_upto a B L ch r hr L, LibAccGTIter.ltB_true r L hr]; rfl

theorem clN_clS (σ : Nat → Nat) (c : Nat) : ∀ n, clN σ c n = clS (fun _ => 1) σ c n
  | 0 => rfl
  | n + 1 => by
    show clN σ c n + cond (Nat.beq (σ n) c) 1 0 = clS (fun _ => 1) σ c n + cond (Nat.beq (σ n) c) 1 0
    rw [clN_clS σ c n]

theorem mS_one (w : List Bool) : ∀ B, mS (fun _ => 1) w B = cntPre w B
  | 0 => rfl
  | B + 1 => by
    show mS (fun _ => 1) w B + cond (maskAt w B) 1 0 = cntPre w B + ib (maskAt w B)
    rw [mS_one w B]; rfl

/-- **the class r has as many elements as its mask has trues.** -/
theorem clN_blocks (B L : Nat) (ch : Nat → List Bool) (r : Nat) (hr : r < L) :
    clN (sg B L ch) r (B * L) = cntPre (ch r) B := by
  rw [clN_clS, clS_blocks (fun _ => 1) B L ch r hr, mS_one]

/-- masked sums of terms with one residue c. -/
theorem msum_mono (m : Nat) (hm : 0 < m) (f : Nat → Nat) (w : List Bool) (c : Nat) : ∀ B,
    (∀ u, u < B → maskAt w u = true → md m (f u) = c) → md m (mS f w B) = md m (c * cntPre w B)
  | 0, _ => by show md m 0 = md m (c * 0); rw [Nat.mul_zero]
  | B + 1, h => by
    show md m (mS f w B + cond (maskAt w B) (f B) 0) = md m (c * (cntPre w B + ib (maskAt w B)))
    have ih := msum_mono m hm f w c B (fun u hu => h u (Nat.lt_succ_of_lt hu))
    cases hb : maskAt w B with
    | false =>
      show md m (mS f w B + 0) = md m (c * (cntPre w B + 0))
      rw [Nat.add_zero, Nat.add_zero]; exact ih
    | true =>
      show md m (mS f w B + f B) = md m (c * (cntPre w B + 1))
      have hf := h B (Nat.lt_succ_self B) hb
      rw [md_add hm, ih, hf, Nat.mul_succ, md_add_l hm]

theorem exists_true (w : List Bool) : ∀ B, 0 < cntPre w B → ∃ u, u < B ∧ maskAt w u = true
  | 0, h => absurd h (Nat.lt_irrefl 0)
  | B + 1, h => by
    cases hb : maskAt w B with
    | true => exact ⟨B, Nat.lt_succ_self B, hb⟩
    | false =>
      have h' : 0 < cntPre w B := by
        have e : cntPre w (B + 1) = cntPre w B + ib (maskAt w B) := rfl
        rw [e, hb] at h; exact h
      obtain ⟨u, hu, hw⟩ := exists_true w B h'
      exact ⟨u, Nat.lt_succ_of_lt hu, hw⟩

/-- all q < t. -/
def allQ (p : Nat → Bool) : Nat → Bool
  | 0 => true
  | q + 1 => p q && allQ p q

theorem allQ_spec (p : Nat → Bool) : ∀ t, allQ p t = true → ∀ q, q < t → p q = true
  | 0, _, q, hq => absurd hq (Nat.not_lt_zero q)
  | t + 1, h, q, hq => by
    have h' : (p t && allQ p t) = true := h
    cases hp : p t with
    | false => rw [hp] at h'; exact Bool.noConfusion h'
    | true =>
      rw [hp] at h'
      cases LibAccGTIter.lt_succ_cases hq with
      | inl e => rw [e]; exact hp
      | inr h2 => exact allQ_spec p t h' q h2

theorem allQ_of (p : Nat → Bool) : ∀ t, (∀ q, q < t → p q = true) → allQ p t = true
  | 0, _ => rfl
  | t + 1, h => by
    show (p t && allQ p t) = true
    rw [h t (Nat.lt_succ_self t), allQ_of p t (fun q hq => h q (Nat.lt_succ_of_lt hq))]; rfl

/-- the term i is killed by mask w in block r: all its t forms have masked block sum 0 modulo m. -/
def killB (m t B : Nat) (a : Nat → Nat → Nat) (r : Nat) (w : List Bool) (i : Nat) : Bool :=
  allQ (fun q => Nat.beq (md m (mS (fun u => a (i * t + q) (B * r + u)) w B)) 0) t

theorem kill_spec (m t B : Nat) (a : Nat → Nat → Nat) (r : Nat) (w : List Bool) (i : Nat)
    (h : killB m t B a r w i = true) : ∀ q, q < t → md m (mS (fun u => a (i * t + q) (B * r + u)) w B) = 0 :=
  fun q hq => Nat.eq_of_beq_eq_true (allQ_spec _ t h q hq)

/-- the key of place u of block r for term i. -/
def keyT (m t B : Nat) (a : Nat → Nat → Nat) (r i : Nat) (u : Nat) : Nat :=
  enc m (fun q u => a (i * t + q) (B * r + u)) t u

/-- **a mask with m trues all carrying one key kills the term.** -/
theorem kill_of_mono (m t B : Nat) (hm : 0 < m) (a : Nat → Nat → Nat) (r i : Nat) (w : List Bool) (v : Nat)
    (hc : cntPre w B = m) (hv : ∀ u, maskAt w u = true → keyT m t B a r i u = v) : killB m t B a r w i = true := by
  obtain ⟨u0, _, hu0⟩ := exists_true w B (by rw [hc]; exact hm)
  refine allQ_of _ t (fun q hq => ?_)
  have hres : ∀ u, u < B → maskAt w u = true →
      md m (a (i * t + q) (B * r + u)) = md m (a (i * t + q) (B * r + u0)) := fun u _ hu =>
    enc_inj m hm (fun q u => a (i * t + q) (B * r + u)) u u0 t ((hv u hu).trans (hv u0 hu0).symm) q hq
  show Nat.beq (md m (mS (fun u => a (i * t + q) (B * r + u)) w B)) 0 = true
  rw [msum_mono m hm _ w _ B hres, hc, Nat.mul_comm, md_zero_of_dvd hm ⟨_, rfl⟩]; rfl

end LibAccGTSigma

#print axioms LibAccGTSigma.clS_add
#print axioms LibAccGTSigma.sg_blk
#print axioms LibAccGTSigma.blk_other
#print axioms LibAccGTSigma.blk_self
#print axioms LibAccGTSigma.clS_congr
#print axioms LibAccGTSigma.blk_sum
#print axioms LibAccGTSigma.clS_upto
#print axioms LibAccGTSigma.clS_blocks
#print axioms LibAccGTSigma.clN_clS
#print axioms LibAccGTSigma.mS_one
#print axioms LibAccGTSigma.clN_blocks
#print axioms LibAccGTSigma.msum_mono
#print axioms LibAccGTSigma.exists_true
#print axioms LibAccGTSigma.allQ_spec
#print axioms LibAccGTSigma.allQ_of
#print axioms LibAccGTSigma.kill_spec
#print axioms LibAccGTSigma.kill_of_mono
