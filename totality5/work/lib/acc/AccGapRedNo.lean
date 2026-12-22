/-
  lib/acc/AccGapRedNo.lean — T46 shared library, P vs NP cell 5' ((n1)(ii) of work/PNP_MAG.md): no short local reduction
  from element distinctness to a language with a local oracle formula (the gap_local form: an AND of T oracle gates, each
  reading ℓ input positions). If each output bit σ j of the reduction is an ACC0 formula with at most c leaves and d
  nodes and the target formula composed with σ computes ED on K+1 blocks of w+u bits, then
      w·K·(K+1) ≤ (K+1) + T·(ℓ·(c·(ℓ + 2d))).
  With gap_local (T ≈ N, ℓ ≈ N^(1/c')·polylog), N = m^(1+o(1)) and c, d polylog, the right side is m^(1+2/c'+o(1)) while
  the left side is m^(2-o(1)): impossible for c' > 2.
    blocks_of     a formula with b leaves depends on at most b of the blocks
    blk_cost      per block: lenD ≤ 1 + Σ_a Σ_t [child (a,t) touches the block]·(ℓ + 2·nodes)
    gap_red_no    the inequality above (AccW5.w5_block + the ED subfunction family per block, summed)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccCoEdNd

namespace LibAccGapRedNo
open Found.Pnp815 LibAccNechAF LibAccMagLocal LibAccMagNechOracle LibAccNechCount LibAccNechED LibAccNechSep LibAccCompNo LibAccW5Sum

def gate (σ : Nat → AF) (idx : Nat → Nat → Nat) (ℓ a : Nat) : OF := .orc (mkL (fun t => toOF (σ (idx a t))) ℓ)
def tgt (idx : Nat → Nat → Nat) (ℓ a : Nat) : OF := .orc (mkL (fun t => .var (idx a t)) ℓ)

theorem sH_add (f g : Nat → Nat) : ∀ n, sH (fun t => f t + g t) n = sH f n + sH g n
  | 0 => rfl
  | n + 1 => by
    show f 0 + g 0 + sH (fun t => f (t + 1) + g (t + 1)) n = (f 0 + sH (fun t => f (t + 1)) n) + (g 0 + sH (fun t => g (t + 1)) n)
    rw [sH_add (fun t => f (t + 1)) (fun t => g (t + 1)) n]
    generalize f 0 = a; generalize g 0 = b; generalize sH (fun t => f (t + 1)) n = c; generalize sH (fun t => g (t + 1)) n = d
    lib_nat

theorem sH_mono (f g : Nat → Nat) (h : ∀ t, f t ≤ g t) : ∀ n, sH f n ≤ sH g n
  | 0 => Nat.le_refl 0
  | n + 1 => Nat.add_le_add (h 0) (sH_mono (fun t => f (t + 1)) (fun t => g (t + 1)) (fun t => h (t + 1)) n)

theorem sH_mul (c : Nat) (f : Nat → Nat) : ∀ n, sH (fun t => c * f t) n = c * sH f n
  | 0 => by show 0 = c * 0; rw [Nat.mul_zero]
  | n + 1 => by
    show c * f 0 + sH (fun t => c * f (t + 1)) n = c * (f 0 + sH (fun t => f (t + 1)) n)
    rw [sH_mul c (fun t => f (t + 1)) n, Nat.left_distrib]

theorem sH_const (c : Nat) : ∀ n, sH (fun _ => c) n = n * c
  | 0 => by show 0 = 0 * c; rw [Nat.zero_mul]
  | n + 1 => by show c + sH (fun _ => c) n = (n + 1) * c; rw [sH_const c n, Nat.succ_mul, Nat.add_comm]

theorem swapIH (g : Nat → Nat → Nat) (m : Nat) : ∀ n,
    sI (fun i => sH (fun a => g i a) n) m = sH (fun a => sI (fun i => g i a) m) n
  | 0 => LibAccW5Sum.sI_zero m
  | n + 1 => by
    show sI (fun i => g i 0 + sH (fun a => g i (a + 1)) n) m = sI (fun i => g i 0) m + sH (fun a => sI (fun i => g i (a + 1)) m) n
    rw [sI_add, swapIH (fun i a => g i (a + 1)) m n]

theorem depL_mk (inB : Nat → Bool) : ∀ n (f : Nat → OF), ind (depL inB (mkL f n)) ≤ sH (fun t => ind (dep inB (f t))) n
  | 0, _ => Nat.le_refl 0
  | n + 1, f => Nat.le_trans (ind_or _ _) (Nat.add_le_add_left (depL_mk inB n (fun t => f (t + 1))) _)

theorem lenDL_mkG (inB : Nat → Bool) : ∀ n (h : Nat → OF),
    lenDL inB (mkL h n) ≤ sH (fun a => cond (dep inB (h a)) (lenD inB (h a)) 0) n
  | 0, _ => Nat.le_refl 0
  | n + 1, h => by
    have ih := lenDL_mkG inB n (fun a => h (a + 1))
    show (match dep inB (h 0) with | true => lenD inB (h 0) + lenDL inB (mkL (fun a => h (a + 1)) n) | false => lenDL inB (mkL (fun a => h (a + 1)) n)) ≤
      cond (dep inB (h 0)) (lenD inB (h 0)) 0 + sH (fun a => cond (dep inB (h (a + 1))) (lenD inB (h (a + 1))) 0) n
    cases dep inB (h 0) with
    | true => exact Nat.add_le_add_left ih _
    | false => show _ ≤ 0 + _; rw [Nat.zero_add]; exact ih

theorem cond_ind (b : Bool) (v : Nat) : cond b v 0 = ind b * v := by
  cases b
  · show 0 = 0 * v; rw [Nat.zero_mul]
  · show v = 1 * v; rw [Nat.one_mul]

theorem sH_congr (f g : Nat → Nat) (h : ∀ t, f t = g t) : ∀ n, sH f n = sH g n
  | 0 => rfl
  | n + 1 => by
    show f 0 + sH (fun t => f (t + 1)) n = g 0 + sH (fun t => g (t + 1)) n
    rw [h 0, sH_congr (fun t => f (t + 1)) (fun t => g (t + 1)) (fun t => h (t + 1)) n]

/-- one gate: its block cost is at most Σ_t [child touches]·(ℓ + 2·nodes). -/
theorem gate_cost (inB : Nat → Bool) (σ : Nat → AF) (idx : Nat → Nat → Nat) (ℓ a : Nat) :
    cond (dep inB (gate σ idx ℓ a)) (lenD inB (gate σ idx ℓ a)) 0 ≤
      sH (fun t => ind (dep inB (toOF (σ (idx a t)))) * (ℓ + 2 * ndA (σ (idx a t)))) ℓ := by
  have hsplit : sH (fun t => ind (dep inB (toOF (σ (idx a t)))) * (ℓ + 2 * ndA (σ (idx a t)))) ℓ =
      ℓ * sH (fun t => ind (dep inB (toOF (σ (idx a t))))) ℓ + sH (fun t => cond (dep inB (toOF (σ (idx a t)))) (2 * ndA (σ (idx a t))) 0) ℓ := by
    rw [← sH_mul, ← sH_add]
    exact sH_congr _ _ (fun t => by
      rw [cond_ind, Nat.left_distrib, Nat.mul_comm ℓ]) ℓ
  rw [hsplit]
  cases hd : dep inB (gate σ idx ℓ a) with
  | false => exact Nat.zero_le _
  | true =>
    show nFree inB (mkL (fun t => toOF (σ (idx a t))) ℓ) + lenDL inB (mkL (fun t => toOF (σ (idx a t))) ℓ) ≤ _
    refine Nat.le_trans (lenD_mk inB ℓ (fun t => σ (idx a t))) (Nat.add_le_add_right ?_ _)
    have h1 : ind (depL inB (mkL (fun t => toOF (σ (idx a t))) ℓ)) = 1 := by
      have : depL inB (mkL (fun t => toOF (σ (idx a t))) ℓ) = true := hd
      rw [this]; rfl
    have h2 := depL_mk inB ℓ (fun t => toOF (σ (idx a t)))
    rw [h1] at h2
    have h3 := Nat.mul_le_mul_left ℓ h2
    rw [Nat.mul_one] at h3
    exact h3

mutual
/-- **A formula with b leaves touches at most b blocks.** -/
theorem blocks_of (r m : Nat) : ∀ f : AF, sI (fun i => ind (dep (inBi r i) (toOF f))) m ≤ blA (fun _ => true) f
  | .var p => (one_blk (LibMod.dv r p) m).1
  | .neg f => blocks_of r m f
  | .andG l => blocksL_of r m l
  | .orG l => blocksL_of r m l
  | .modG _ l => blocksL_of r m l
theorem blocksL_of (r m : Nat) : ∀ l : AFL, sI (fun i => ind (depL (inBi r i) (toL l))) m ≤ blL (fun _ => true) l
  | .nil => by show sI (fun _ => 0) m ≤ 0; rw [LibAccW5Sum.sI_zero]; exact Nat.le_refl 0
  | .cons f l => by
    show sI (fun i => ind (dep (inBi r i) (toOF f) || depL (inBi r i) (toL l))) m ≤ blA (fun _ => true) f + blL (fun _ => true) l
    refine Nat.le_trans (sI_mono _ _ (fun i => ind_or _ _) m) ?_
    rw [sI_add]
    exact Nat.add_le_add (blocks_of r m f) (blocksL_of r m l)
end

theorem sI_le_lt (f g : Nat → Nat) : ∀ m, (∀ i, i < m → f i ≤ g i) → sI f m ≤ sI g m
  | 0, _ => Nat.le_refl 0
  | m + 1, h => Nat.add_le_add (sI_le_lt f g m (fun i hi => h i (Nat.lt_succ_of_lt hi))) (h m (Nat.lt_succ_self m))

/-- **Per-block cost of the composed formula.** -/
theorem blk_cost (inB : Nat → Bool) (σ : Nat → AF) (idx : Nat → Nat → Nat) (ℓ T : Nat) :
    lenD inB (.andG (mkL (gate σ idx ℓ) T)) ≤
      1 + sH (fun a => sH (fun t => ind (dep inB (toOF (σ (idx a t)))) * (ℓ + 2 * ndA (σ (idx a t)))) ℓ) T := by
  show lenDL inB (mkL (gate σ idx ℓ) T) + 1 ≤ _
  rw [Nat.add_comm]
  exact Nat.add_le_add_left (Nat.le_trans (lenDL_mkG inB T _) (sH_mono _ _ (fun a => gate_cost inB σ idx ℓ a) T)) 1

theorem all_eq (O : List Bool → Bool) (x y : Nat → Bool) : ∀ T (h h' : Nat → OF),
    (∀ a, evO O x (h a) = evO O y (h' a)) → allO O x (mkL h T) = allO O y (mkL h' T)
  | 0, _, _, _ => rfl
  | T + 1, h, h', he => by
    show (evO O x (h 0) && allO O x (mkL (fun a => h (a + 1)) T)) = (evO O y (h' 0) && allO O y (mkL (fun a => h' (a + 1)) T))
    rw [he 0, all_eq O x y T (fun a => h (a + 1)) (fun a => h' (a + 1)) (fun a => he (a + 1))]

theorem ev_comp (O : List Bool → Bool) (σ : Nat → AF) (idx : Nat → Nat → Nat) (ℓ T : Nat) (x : Nat → Bool) :
    evO O x (.andG (mkL (gate σ idx ℓ) T)) = evO O (fun j => evA x (σ j)) (.andG (mkL (tgt idx ℓ) T)) :=
  all_eq O x _ T _ _ (fun a => by
    show O (valO O x (mkL (fun t => toOF (σ (idx a t))) ℓ)) = O (valO O (fun j => evA x (σ j)) (mkL (fun t => .var (idx a t)) ℓ))
    rw [val_mk, val_mk]
    exact congrArg O (rdF_congr ℓ _ _ (fun t _ => ev_to O x (σ (idx a t)))))

theorem blks_congr (x x' : Nat → Bool) (h : ∀ p, x p = x' p) (r : Nat) : ∀ k, blks x r k = blks x' r k
  | 0 => rfl
  | k + 1 => by
    show LibAccNechED.blk x r k :: blks x r k = LibAccNechED.blk x' r k :: blks x' r k
    rw [show LibAccNechED.blk x r k = LibAccNechED.blk x' r k from rdF_congr r _ _ (fun t _ => h (r * k + t)), blks_congr x x' h r k]

theorem ed_congr (K r : Nat) (x x' : Nat → Bool) (h : ∀ p, x p = x' p) : edB K r x = edB K r x' := by
  show (!dupB (blks x r (K + 1))) = !dupB (blks x' r (K + 1))
  rw [blks_congr x x' h r (K + 1)]

/-- per block: the ED subfunction family forces w·K ≤ lenD. -/
theorem blk_lb (K w u i : Nat) (hw : 0 < w) (hu : K + 1 ≤ 2 ^ u) (hi : i < K + 1) (O : List Bool → Bool) (g : OF)
    (hg : ∀ x, evO O x g = edB K (w + u) x) : w * K ≤ lenD (inBi (w + u) i) g := by
  let inB := inBi (w + u) i
  have hmix : ∀ y z, evO O (LibAccMagNechOracle.mix inB y z) g = edB K (w + u) (LibAccNechAF.mix inB y z) := fun y z => by
    rw [hg]
    exact ed_congr K (w + u) _ _ (fun j => by
      show (match inB j with | true => y j | false => z j) = cond (inB j) (y j) (z j)
      cases inB j <;> rfl)
  have hp := pw_map (fun a b : List Bool => a ≠ b ∧ a.length = w * K ∧ b.length = w * K)
    (LibAccW5.SubO inB (fun x => evO O x g))
    (zOf w u i) (fun a b h => match sub_diff K w u i hw hu hi a b h.2.1 h.2.2 h.1 with
      | ⟨y, hy⟩ => ⟨y, by show evO O _ g ≠ evO O _ g; rw [hmix, hmix]; exact hy⟩) (allB (w * K))
    (pw_imp _ _ _ (fun a b ha hb h => ⟨h, allB_len _ a ha, allB_len _ b hb⟩) (pw_allB (w * K)))
  have hc := LibAccW5.w5_block inB O g (fun x => evO O x g) (fun _ => rfl) _ hp
  rw [len_map, len_allB] at hc
  exact exp_le _ _ hc

/-- **No short local reduction from ED to a local-oracle-formula target.** -/
theorem gap_red_no (K w u : Nat) (hw : 0 < w) (hu : K + 1 ≤ 2 ^ u)
    (σ : Nat → AF) (c d : Nat) (hσb : ∀ j, blA (fun _ => true) (σ j) ≤ c) (hσn : ∀ j, ndA (σ j) ≤ d)
    (idx : Nat → Nat → Nat) (ℓ T : Nat) (O : List Bool → Bool)
    (hF : ∀ x, evO O (fun j => evA x (σ j)) (.andG (mkL (tgt idx ℓ) T)) = edB K (w + u) x) :
    w * K * (K + 1) ≤ (K + 1) + T * (ℓ * (c * (ℓ + 2 * d))) := by
  let g : OF := .andG (mkL (gate σ idx ℓ) T)
  have hg : ∀ x, evO O x g = edB K (w + u) x := fun x => by rw [← hF]; exact ev_comp O σ idx ℓ T x
  -- lower: per block
  have hlow : sI (fun _ => w * K) (K + 1) ≤ sI (fun i => lenD (inBi (w + u) i) g) (K + 1) :=
    sI_le_lt _ _ (K + 1) (fun i hi => blk_lb K w u i hw hu hi O g hg)
  rw [LibAccW4Sum.sI_const] at hlow
  refine Nat.le_trans hlow ?_
  -- upper: per block cost, summed
  refine Nat.le_trans (sI_mono _ _ (fun i => blk_cost (inBi (w + u) i) σ idx ℓ T) (K + 1)) ?_
  rw [sI_add, LibAccW4Sum.sI_const, Nat.one_mul]
  refine Nat.add_le_add_left ?_ _
  rw [swapIH (fun i a => sH (fun t => ind (dep (inBi (w + u) i) (toOF (σ (idx a t)))) * (ℓ + 2 * ndA (σ (idx a t)))) ℓ) (K + 1) T]
  rw [← sH_const (ℓ * (c * (ℓ + 2 * d))) T]
  refine sH_mono _ _ (fun a => ?_) T
  rw [swapIH (fun i t => ind (dep (inBi (w + u) i) (toOF (σ (idx a t)))) * (ℓ + 2 * ndA (σ (idx a t)))) (K + 1) ℓ]
  rw [← sH_const (c * (ℓ + 2 * d)) ℓ]
  refine sH_mono _ _ (fun t => ?_) ℓ
  have e : sI (fun i => ind (dep (inBi (w + u) i) (toOF (σ (idx a t)))) * (ℓ + 2 * ndA (σ (idx a t)))) (K + 1) =
      (ℓ + 2 * ndA (σ (idx a t))) * sI (fun i => ind (dep (inBi (w + u) i) (toOF (σ (idx a t))))) (K + 1) := by
    rw [← sI_mul]; exact sI_congr _ _ (fun i => Nat.mul_comm _ _) (K + 1)
  rw [e, Nat.mul_comm (c)]
  exact Nat.mul_le_mul (Nat.add_le_add_left (Nat.mul_le_mul_left 2 (hσn _)) ℓ)
    (Nat.le_trans (blocks_of (w + u) (K + 1) (σ (idx a t))) (hσb _))

end LibAccGapRedNo

#print axioms LibAccGapRedNo.sH_add
#print axioms LibAccGapRedNo.sH_mono
#print axioms LibAccGapRedNo.sH_mul
#print axioms LibAccGapRedNo.sH_const
#print axioms LibAccGapRedNo.swapIH
#print axioms LibAccGapRedNo.depL_mk
#print axioms LibAccGapRedNo.lenDL_mkG
#print axioms LibAccGapRedNo.cond_ind
#print axioms LibAccGapRedNo.sH_congr
#print axioms LibAccGapRedNo.gate_cost
#print axioms LibAccGapRedNo.blocks_of
#print axioms LibAccGapRedNo.blocksL_of
#print axioms LibAccGapRedNo.sI_le_lt
#print axioms LibAccGapRedNo.blk_cost
#print axioms LibAccGapRedNo.all_eq
#print axioms LibAccGapRedNo.ev_comp
#print axioms LibAccGapRedNo.blks_congr
#print axioms LibAccGapRedNo.ed_congr
#print axioms LibAccGapRedNo.blk_lb
#print axioms LibAccGapRedNo.gap_red_no
