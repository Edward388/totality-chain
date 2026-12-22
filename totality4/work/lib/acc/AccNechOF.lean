/-
  lib/acc/AccNechOF.lean — T46 shared library, P vs NP cell 5' (round 26 of work/PNP_MAG.md): the Nechiporuk transfer of
  AccGapRedNo.gap_red_no for an arbitrary oracle formula (any depth, any shape), not only an AND of oracle gates.
    cB, cBL      per-block charge: every gate that depends on the block pays (fan-in + 1)
    lenD_le      lenD (block description length) ≤ cB + top g    (top g: block-independent cost of the root)
    TW, TWL      Σ over gates of (fan-in + 1)·(leaves below)
    blocksO      a formula with b leaves depends on at most b blocks
    sum_cB       Σ over blocks of cB ≤ TW
    nech_of      any oracle formula h computing ED: w·K·(K+1) ≤ TW h + (K+1)·top h
    okO, tw_depth fan-in ≤ W and depth ≤ D give TW ≤ (W+1)·D·leaves
    nech_depth   w·K·(K+1) ≤ (W+1)·D·leaves(h) + (K+1)·top h
    w16          exponent form: through a skeleton of cost N^(1+4/c) the window of the amplification bound is empty for k ≥ 1
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccConstLocNo

namespace LibAccNechOF
open Found.Pnp815 LibAccMagLocal LibAccMagNechOracle LibAccNechED LibAccW5Sum

section
variable (inB : Nat → Bool)

mutual
/-- Per-block charge. -/
def cB : OF → Nat
  | .var _ => 0
  | .neg f => cB f
  | .andG l => cond (depL inB l) (lenOL l + 1) 0 + cBL l
  | .orG l => cond (depL inB l) (lenOL l + 1) 0 + cBL l
  | .modG _ l => cond (depL inB l) (lenOL l + 1) 0 + cBL l
  | .orc l => cond (depL inB l) (lenOL l + 1) 0 + cBL l
def cBL : OFL → Nat
  | .nil => 0
  | .cons f l => cB f + cBL l
end

/-- Number of block-dependent children. -/
def ndep : OFL → Nat
  | .nil => 0
  | .cons f l => match dep inB f with
    | true => ndep l + 1
    | false => ndep l

theorem free_dep : ∀ l : OFL, nFree inB l + ndep inB l = lenOL l
  | .nil => rfl
  | .cons f l => by
    show (match dep inB f with | true => nFree inB l | false => nFree inB l + 1) +
      (match dep inB f with | true => ndep inB l + 1 | false => ndep inB l) = lenOL l + 1
    cases dep inB f with
    | true => show nFree inB l + (ndep inB l + 1) = lenOL l + 1; rw [← free_dep l, Nat.add_assoc]
    | false => show nFree inB l + 1 + ndep inB l = lenOL l + 1; rw [← free_dep l, Nat.add_right_comm]

theorem ndep_le (l : OFL) : ndep inB l ≤ lenOL l := by
  rw [← free_dep inB l]; exact Nat.le_add_left _ _

theorem nodep_L : ∀ l : OFL, depL inB l = false → lenDL inB l = 0 ∧ ndep inB l = 0
  | .nil, _ => ⟨rfl, rfl⟩
  | .cons f l, h => by
    have h' : (dep inB f || depL inB l) = false := h
    cases hf : dep inB f with
    | true => rw [hf] at h'; exact Bool.noConfusion h'
    | false =>
      rw [hf] at h'
      have ih := nodep_L l h'
      refine ⟨?_, ?_⟩
      · show (match dep inB f with | true => lenD inB f + lenDL inB l | false => lenDL inB l) = 0
        rw [hf]; exact ih.1
      · show (match dep inB f with | true => ndep inB l + 1 | false => ndep inB l) = 0
        rw [hf]; exact ih.2

theorem gate1 (l : OFL) (h : depL inB l = true) (a : lenDL inB l ≤ cBL inB l + ndep inB l) : lenDL inB l + 1 ≤ cond (depL inB l) (lenOL l + 1) 0 + cBL inB l := by
  rw [h]
  have b := ndep_le inB l
  generalize lenDL inB l = y at a
  generalize cBL inB l = q at a
  generalize ndep inB l = r at a b
  generalize lenOL l = s at b
  show y + 1 ≤ s + 1 + q
  have e2 : s + 1 + q = q + s + 1 := by lib_nat
  rw [e2]
  exact Nat.succ_le_succ (Nat.le_trans a (Nat.add_le_add_left b q))
theorem gateF (l : OFL) (h : depL inB l = true) (a : lenDL inB l ≤ cBL inB l + ndep inB l) : nFree inB l + lenDL inB l ≤ cond (depL inB l) (lenOL l + 1) 0 + cBL inB l := by
  rw [h]
  have e := free_dep inB l
  generalize lenDL inB l = y at a
  generalize cBL inB l = q at a
  generalize nFree inB l = p at e
  generalize ndep inB l = r at a e
  generalize lenOL l = s at e
  show p + y ≤ s + 1 + q
  rw [← e]
  have e2 : p + r + 1 + q = p + (q + r) + 1 := by lib_nat
  rw [e2]
  exact Nat.le_trans (Nat.add_le_add_left a p) (Nat.le_succ _)

mutual
/-- A block-dependent formula's description is paid by its charge. -/
theorem lenD_dep : ∀ g : OF, dep inB g = true → lenD inB g ≤ cB inB g
  | .var i, h => by
    show (match inB i with | true => 0 | false => 1) ≤ 0
    have h' : inB i = true := h
    rw [h']; exact Nat.le_refl 0
  | .neg f, h => lenD_dep f h
  | .andG l, h => gate1 inB l h (lenDL_le l)
  | .orG l, h => gate1 inB l h (lenDL_le l)
  | .modG _ l, h => gateF inB l h (lenDL_le l)
  | .orc l, h => gateF inB l h (lenDL_le l)
theorem lenDL_le : ∀ l : OFL, lenDL inB l ≤ cBL inB l + ndep inB l
  | .nil => Nat.le_refl 0
  | .cons f l => by
    show (match dep inB f with | true => lenD inB f + lenDL inB l | false => lenDL inB l) ≤
      cB inB f + cBL inB l + (match dep inB f with | true => ndep inB l + 1 | false => ndep inB l)
    cases hf : dep inB f with
    | true =>
      have a := lenD_dep f hf
      have b := lenDL_le l
      generalize lenD inB f = x at a
      generalize lenDL inB l = y at b
      generalize cB inB f = p at a
      generalize cBL inB l = q at b
      generalize ndep inB l = r at b
      show x + y ≤ p + q + (r + 1)
      exact Nat.le_trans (Nat.add_le_add a b) (by
        show p + (q + r) ≤ p + q + (r + 1)
        rw [← Nat.add_assoc]; exact Nat.le_succ _)
    | false =>
      have b := lenDL_le l
      generalize lenDL inB l = y at b
      generalize cBL inB l = q at b
      generalize ndep inB l = r at b
      generalize cB inB f = p
      show y ≤ p + q + r
      exact Nat.le_trans b (by rw [Nat.add_assoc]; exact Nat.le_add_left _ _)
end
end

/-- Block-independent cost of the root (paid when the root does not depend on the block). -/
def top : OF → Nat
  | .var _ => 1
  | .neg f => top f
  | .andG _ => 1
  | .orG _ => 1
  | .modG _ l => lenOL l
  | .orc l => lenOL l

theorem lenD_nodep (inB : Nat → Bool) : ∀ g : OF, dep inB g = false → lenD inB g ≤ top g
  | .var i, _ => by
    show (match inB i with | true => 0 | false => 1) ≤ 1
    cases inB i
    · exact Nat.le_refl 1
    · exact Nat.zero_le 1
  | .neg f, hd => lenD_nodep inB f hd
  | .andG l, hd => by show lenDL inB l + 1 ≤ 1; rw [(nodep_L inB l hd).1]; exact Nat.le_refl 1
  | .orG l, hd => by show lenDL inB l + 1 ≤ 1; rw [(nodep_L inB l hd).1]; exact Nat.le_refl 1
  | .modG _ l, hd => by
    show nFree inB l + lenDL inB l ≤ lenOL l
    rw [(nodep_L inB l hd).1]; exact nFree_le inB l
  | .orc l, hd => by
    show nFree inB l + lenDL inB l ≤ lenOL l
    rw [(nodep_L inB l hd).1]; exact nFree_le inB l

theorem lenD_le (inB : Nat → Bool) (g : OF) : lenD inB g ≤ cB inB g + top g := by
  cases hd : dep inB g with
  | true => exact Nat.le_trans (lenD_dep inB g hd) (Nat.le_add_right _ _)
  | false => exact Nat.le_trans (lenD_nodep inB g hd) (Nat.le_add_left _ _)

mutual
/-- Σ over gates of (fan-in + 1)·(leaves below). -/
def TW : OF → Nat
  | .var _ => 0
  | .neg f => TW f
  | .andG l => (lenOL l + 1) * LibAccMagDnf2.lvOL l + TWL l
  | .orG l => (lenOL l + 1) * LibAccMagDnf2.lvOL l + TWL l
  | .modG _ l => (lenOL l + 1) * LibAccMagDnf2.lvOL l + TWL l
  | .orc l => (lenOL l + 1) * LibAccMagDnf2.lvOL l + TWL l
def TWL : OFL → Nat
  | .nil => 0
  | .cons f l => TW f + TWL l
end

mutual
/-- **A formula with b leaves depends on at most b blocks.** -/
theorem blocksO (r m : Nat) : ∀ f : OF, sI (fun i => ind (dep (inBi r i) f)) m ≤ LibAccMagDnf2.lvO f
  | .var p => (one_blk (LibMod.dv r p) m).1
  | .neg f => blocksO r m f
  | .andG l => blocksOL r m l
  | .orG l => blocksOL r m l
  | .modG _ l => blocksOL r m l
  | .orc l => blocksOL r m l
theorem blocksOL (r m : Nat) : ∀ l : OFL, sI (fun i => ind (depL (inBi r i) l)) m ≤ LibAccMagDnf2.lvOL l
  | .nil => by show sI (fun _ => 0) m ≤ 0; rw [LibAccW5Sum.sI_zero]; exact Nat.le_refl 0
  | .cons f l => by
    show sI (fun i => ind (dep (inBi r i) f || depL (inBi r i) l)) m ≤ LibAccMagDnf2.lvO f + LibAccMagDnf2.lvOL l
    refine Nat.le_trans (sI_mono _ _ (fun i => ind_or _ _) m) ?_
    rw [sI_add]
    exact Nat.add_le_add (blocksO r m f) (blocksOL r m l)
end

/-- the gate term summed over blocks. -/
theorem gate_sum (r m : Nat) (l : OFL) :
    sI (fun i => cond (depL (inBi r i) l) (lenOL l + 1) 0) m ≤ (lenOL l + 1) * LibAccMagDnf2.lvOL l := by
  have e : sI (fun i => cond (depL (inBi r i) l) (lenOL l + 1) 0) m = (lenOL l + 1) * sI (fun i => ind (depL (inBi r i) l)) m := by
    rw [← sI_mul]
    exact sI_congr _ _ (fun i => by rw [LibAccGapRedNo.cond_ind, Nat.mul_comm]) m
  rw [e]; exact Nat.mul_le_mul_left _ (blocksOL r m l)

theorem gsum (r m : Nat) (l : OFL) (ih : sI (fun i => cBL (inBi r i) l) m ≤ TWL l) :
    sI (fun i => cond (depL (inBi r i) l) (lenOL l + 1) 0 + cBL (inBi r i) l) m ≤ (lenOL l + 1) * LibAccMagDnf2.lvOL l + TWL l := by
  rw [sI_add]; exact Nat.add_le_add (gate_sum r m l) ih

mutual
/-- **Σ over blocks of the charge ≤ TW.** -/
theorem sum_cB (r m : Nat) : ∀ g : OF, sI (fun i => cB (inBi r i) g) m ≤ TW g
  | .var _ => by show sI (fun _ => 0) m ≤ 0; rw [LibAccW5Sum.sI_zero]; exact Nat.le_refl 0
  | .neg f => sum_cB r m f
  | .andG l => gsum r m l (sum_cBL r m l)
  | .orG l => gsum r m l (sum_cBL r m l)
  | .modG _ l => gsum r m l (sum_cBL r m l)
  | .orc l => gsum r m l (sum_cBL r m l)
theorem sum_cBL (r m : Nat) : ∀ l : OFL, sI (fun i => cBL (inBi r i) l) m ≤ TWL l
  | .nil => by show sI (fun _ => 0) m ≤ 0; rw [LibAccW5Sum.sI_zero]; exact Nat.le_refl 0
  | .cons f l => by
    show sI (fun i => cB (inBi r i) f + cBL (inBi r i) l) m ≤ TW f + TWL l
    rw [sI_add]; exact Nat.add_le_add (sum_cB r m f) (sum_cBL r m l)
end

/-- **Nechiporuk transfer through any oracle formula.** If an oracle formula h (any oracle O, any shape) computes
    element distinctness on K+1 blocks of w+u bits, then w·K·(K+1) ≤ TW h + top h·(K+1). -/
theorem nech_of (K w u : Nat) (hw : 0 < w) (hu : K + 1 ≤ 2 ^ u) (O : List Bool → Bool) (h : OF)
    (hg : ∀ x, evO O x h = edB K (w + u) x) : w * K * (K + 1) ≤ TW h + top h * (K + 1) := by
  have hlow : sI (fun _ => w * K) (K + 1) ≤ sI (fun i => lenD (inBi (w + u) i) h) (K + 1) :=
    LibAccGapRedNo.sI_le_lt _ _ (K + 1) (fun i hi => LibAccGapRedNo.blk_lb K w u i hw hu hi O h hg)
  rw [LibAccW4Sum.sI_const] at hlow
  refine Nat.le_trans hlow (Nat.le_trans (sI_mono _ _ (fun i => lenD_le (inBi (w + u) i) h) (K + 1)) ?_)
  rw [sI_add, LibAccW4Sum.sI_const]
  exact Nat.add_le_add_right (sum_cB (w + u) (K + 1) h) _

mutual
/-- fan-in ≤ W and depth ≤ D. -/
def okO (W : Nat) (D : Nat) : OF → Prop
  | .var _ => True
  | .neg f => okO W D f
  | .andG l => match D with | 0 => False | D' + 1 => lenOL l ≤ W ∧ okL W D' l
  | .orG l => match D with | 0 => False | D' + 1 => lenOL l ≤ W ∧ okL W D' l
  | .modG _ l => match D with | 0 => False | D' + 1 => lenOL l ≤ W ∧ okL W D' l
  | .orc l => match D with | 0 => False | D' + 1 => lenOL l ≤ W ∧ okL W D' l
def okL (W : Nat) (D : Nat) : OFL → Prop
  | .nil => True
  | .cons f l => okO W D f ∧ okL W D l
end

theorem tw_gate (W D' : Nat) (l : OFL) (hW : lenOL l ≤ W) (ih : TWL l ≤ (W + 1) * D' * LibAccMagDnf2.lvOL l) :
    (lenOL l + 1) * LibAccMagDnf2.lvOL l + TWL l ≤ (W + 1) * (D' + 1) * LibAccMagDnf2.lvOL l := by
  have a : (lenOL l + 1) * LibAccMagDnf2.lvOL l ≤ (W + 1) * LibAccMagDnf2.lvOL l := Nat.mul_le_mul_right _ (Nat.succ_le_succ hW)
  generalize LibAccMagDnf2.lvOL l = L at a ih
  generalize (lenOL l + 1) * L = p at a
  generalize TWL l = q at ih
  have e : (W + 1) * (D' + 1) * L = (W + 1) * L + (W + 1) * D' * L := by lib_nat
  rw [e]; exact Nat.add_le_add a ih

mutual
/-- **TW ≤ (W+1)·D·leaves.** -/
theorem tw_depth (W D : Nat) : ∀ g : OF, okO W D g → TW g ≤ (W + 1) * D * LibAccMagDnf2.lvO g
  | .var _, _ => Nat.zero_le _
  | .neg f, h => tw_depth W D f h
  | .andG l, h => by
    cases D with
    | zero => exact False.elim h
    | succ D' => exact tw_gate W D' l h.1 (twL_depth W D' l h.2)
  | .orG l, h => by
    cases D with
    | zero => exact False.elim h
    | succ D' => exact tw_gate W D' l h.1 (twL_depth W D' l h.2)
  | .modG _ l, h => by
    cases D with
    | zero => exact False.elim h
    | succ D' => exact tw_gate W D' l h.1 (twL_depth W D' l h.2)
  | .orc l, h => by
    cases D with
    | zero => exact False.elim h
    | succ D' => exact tw_gate W D' l h.1 (twL_depth W D' l h.2)
theorem twL_depth (W D : Nat) : ∀ l : OFL, okL W D l → TWL l ≤ (W + 1) * D * LibAccMagDnf2.lvOL l
  | .nil, _ => Nat.zero_le _
  | .cons f l, h => by
    show TW f + TWL l ≤ (W + 1) * D * (LibAccMagDnf2.lvO f + LibAccMagDnf2.lvOL l)
    have a := tw_depth W D f h.1
    have b := twL_depth W D l h.2
    generalize TW f = x at a
    generalize TWL l = y at b
    generalize LibAccMagDnf2.lvO f = p at a
    generalize LibAccMagDnf2.lvOL l = q at b
    generalize (W + 1) * D = c at a b
    have e : c * (p + q) = c * p + c * q := by lib_nat
    rw [e]; exact Nat.add_le_add a b
end

/-- **Nechiporuk transfer, depth form.** An oracle formula of fan-in ≤ W and depth ≤ D computing ED satisfies
    w·K·(K+1) ≤ (W+1)·D·leaves + top·(K+1). -/
theorem nech_depth (K w u : Nat) (hw : 0 < w) (hu : K + 1 ≤ 2 ^ u) (O : List Bool → Bool) (h : OF) (W D : Nat)
    (hok : okO W D h) (hg : ∀ x, evO O x h = edB K (w + u) x) :
    w * K * (K + 1) ≤ (W + 1) * D * LibAccMagDnf2.lvO h + top h * (K + 1) :=
  Nat.le_trans (nech_of K w u hw hu O h hg) (Nat.add_le_add_right (tw_depth W D h hok) _)

/-- **W16 in exponent form.** Scaled exponents (m = base, everything ×E): the transfer through a skeleton of cost
    N^(1+4/c) forces t + A·(c+4) ≥ 2cE (t: output-bit size exponent, A: length exponent); refuting a formula of size
    N^(1+ε), ε = (2+2k)/c, needs t + A·(c+2+2k) < 2cE. For k ≥ 1 these contradict. -/
theorem w16 (A t c k E : Nat) (hk : 1 ≤ k) (hlo : 2 * c * E ≤ t + A * (c + 4)) (hwin : t + A * (c + 2 + 2 * k) < 2 * c * E) :
    False := by
  have h1 : c + 4 ≤ c + 2 + 2 * k := by
    have : 2 ≤ 2 * k := Nat.mul_le_mul_left 2 hk
    have e : c + 4 = c + 2 + 2 := by lib_nat
    rw [e]; exact Nat.add_le_add_left this _
  have h2 : t + A * (c + 4) ≤ t + A * (c + 2 + 2 * k) := Nat.add_le_add_left (Nat.mul_le_mul_left A h1) t
  exact Nat.lt_irrefl _ (Nat.lt_of_le_of_lt (Nat.le_trans hlo h2) hwin)

end LibAccNechOF

#print axioms LibAccNechOF.free_dep
#print axioms LibAccNechOF.ndep_le
#print axioms LibAccNechOF.nodep_L
#print axioms LibAccNechOF.gate1
#print axioms LibAccNechOF.gateF
#print axioms LibAccNechOF.lenD_dep
#print axioms LibAccNechOF.lenDL_le
#print axioms LibAccNechOF.lenD_nodep
#print axioms LibAccNechOF.lenD_le
#print axioms LibAccNechOF.blocksO
#print axioms LibAccNechOF.blocksOL
#print axioms LibAccNechOF.gate_sum
#print axioms LibAccNechOF.gsum
#print axioms LibAccNechOF.sum_cB
#print axioms LibAccNechOF.sum_cBL
#print axioms LibAccNechOF.nech_of
#print axioms LibAccNechOF.tw_gate
#print axioms LibAccNechOF.tw_depth
#print axioms LibAccNechOF.twL_depth
#print axioms LibAccNechOF.nech_depth
#print axioms LibAccNechOF.w16
