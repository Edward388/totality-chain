/-
  lib/acc/AccNechMerge.lean — T46 shared library, P vs NP cell 5' (round 27 of work/PNP_MAG.md): the Nechiporuk transfer
  for the actual shape of the McKay–Murray–Williams skeleton (MMW19 Lemma 3.1): a tree of multi-output merge gates M
  (each node reads the concatenated outputs of its children and outputs r bits), leaves are oracle formulas (the bits of
  the truth table produced by a reduction), and the decision is the AND of the first output bit of every node.
    evT, okF          outputs and the decision
    dT, descR         per-block description; det, root_det: equal descriptions give equal subfunctions
    merge_block       per block, the number of pairwise-distinguishable subfunctions is ≤ 2^lenR
    merge_cost        lenR ≤ cT + 1, cT charges every block-dependent node (children)·(r+1)
    sum_cT            Σ over blocks of cT ≤ TT (Σ over nodes (children)·(r+1)·(formula leaves below) + Σ leaf TW)
    nech_merge        computing element distinctness forces w·K·(K+1) ≤ TT + (K+1)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccNechOF

set_option linter.unusedSectionVars false

namespace LibAccNechMerge
open Found.Pnp815 LibAccMagLocal LibAccMagNechOracle LibAccNechSep

mutual
inductive MT where
  | leaf : OF → MT
  | node : MTL → MT
inductive MTL where
  | nil : MTL
  | cons : MT → MTL → MTL
end

section
variable (O : List Bool → Bool) (M : List Bool → List Bool)

mutual
def evT (x : Nat → Bool) : MT → List Bool
  | .leaf f => [evO O x f]
  | .node l => M (evTL x l)
def evTL (x : Nat → Bool) : MTL → List Bool
  | .nil => []
  | .cons t l => evT x t ++ evTL x l
end

mutual
/-- AND of the first output bit of every node. -/
def okF (x : Nat → Bool) : MT → Bool
  | .leaf _ => true
  | .node l => (M (evTL O M x l)).headD false && okFL x l
def okFL (x : Nat → Bool) : MTL → Bool
  | .nil => true
  | .cons t l => okF x t && okFL x l
end
end

section
variable (inB : Nat → Bool)

mutual
def depT : MT → Bool
  | .leaf f => dep inB f
  | .node l => depTL l
def depTL : MTL → Bool
  | .nil => false
  | .cons t l => depT t || depTL l
end

variable (O : List Bool → Bool) (M : List Bool → List Bool)

mutual
theorem free_T (y z : Nat → Bool) : ∀ t, depT inB t = false →
    evT O M (mix inB y z) t = evT O M z t ∧ okF O M (mix inB y z) t = okF O M z t
  | .leaf f, h => ⟨by show [evO O (mix inB y z) f] = [evO O z f]; rw [ev_free inB O y z f h], rfl⟩
  | .node l, h => by
    have ih := free_TL y z l h
    refine ⟨?_, ?_⟩
    · show M (evTL O M (mix inB y z) l) = M (evTL O M z l); rw [ih.1]
    · show ((M (evTL O M (mix inB y z) l)).headD false && okFL O M (mix inB y z) l) = ((M (evTL O M z l)).headD false && okFL O M z l)
      rw [ih.1, ih.2]
theorem free_TL (y z : Nat → Bool) : ∀ l, depTL inB l = false →
    evTL O M (mix inB y z) l = evTL O M z l ∧ okFL O M (mix inB y z) l = okFL O M z l
  | .nil, _ => ⟨rfl, rfl⟩
  | .cons t l, h => by
    have h' : (depT inB t || depTL inB l) = false := h
    cases ht : depT inB t with
    | true => rw [ht] at h'; exact Bool.noConfusion h'
    | false =>
      rw [ht] at h'
      have a := free_T y z t ht
      have b := free_TL y z l h'
      refine ⟨?_, ?_⟩
      · show evT O M (mix inB y z) t ++ evTL O M (mix inB y z) l = evT O M z t ++ evTL O M z l; rw [a.1, b.1]
      · show (okF O M (mix inB y z) t && okFL O M (mix inB y z) l) = (okF O M z t && okFL O M z l); rw [a.2, b.2]
end

mutual
/-- per-block description. -/
def dT (z : Nat → Bool) : MT → List Bool
  | .leaf f => desc inB O z f
  | .node l => dTL z l
def dTL (z : Nat → Bool) : MTL → List Bool
  | .nil => []
  | .cons t l => (match depT inB t with
      | true => dT z t
      | false => evT O M z t ++ [okF O M z t]) ++ dTL z l
end

def descR (z : Nat → Bool) (t : MT) : List Bool := match depT inB t with
  | true => dT inB O M z t
  | false => [okF O M z t]

variable (r : Nat) (hM : ∀ v, (M v).length = r)
include hM

def oL : MT → Nat
  | .leaf _ => 1
  | .node _ => r

theorem len_evT (z : Nat → Bool) : ∀ t, (evT O M z t).length = oL r t
  | .leaf _ => rfl
  | .node _ => hM _

mutual
def lenT : MT → Nat
  | .leaf f => lenD inB f
  | .node l => lenTL l
def lenTL : MTL → Nat
  | .nil => 0
  | .cons t l => (match depT inB t with
      | true => lenT t
      | false => oL r t + 1) + lenTL l
end

mutual
theorem len_dT (z : Nat → Bool) : ∀ t, (dT inB O M z t).length = lenT inB r t
  | .leaf f => len_desc inB O z f
  | .node l => len_dTL z l
theorem len_dTL (z : Nat → Bool) : ∀ l, (dTL inB O M z l).length = lenTL inB r l
  | .nil => rfl
  | .cons t l => by
    show ((match depT inB t with | true => dT inB O M z t | false => evT O M z t ++ [okF O M z t]) ++ dTL inB O M z l).length =
      (match depT inB t with | true => lenT inB r t | false => oL r t + 1) + lenTL inB r l
    rw [len_app, len_dTL z l]
    cases depT inB t with
    | true => show (dT inB O M z t).length + _ = lenT inB r t + _; rw [len_dT z t]
    | false => show (evT O M z t ++ [okF O M z t]).length + _ = oL r t + 1 + _; rw [len_app, len_evT O M r hM z t]; rfl
end

mutual
/-- **Equal descriptions give equal outputs and decisions.** -/
theorem det (z1 z2 : Nat → Bool) : ∀ t, depT inB t = true → dT inB O M z1 t = dT inB O M z2 t → ∀ y,
    evT O M (mix inB y z1) t = evT O M (mix inB y z2) t ∧ okF O M (mix inB y z1) t = okF O M (mix inB y z2) t
  | .leaf f, _, e, y => ⟨by show [evO O (mix inB y z1) f] = [evO O (mix inB y z2) f]; rw [desc_det inB O z1 z2 f e y], rfl⟩
  | .node l, _, e, y => by
    have ih := detL z1 z2 l e y
    refine ⟨?_, ?_⟩
    · show M (evTL O M (mix inB y z1) l) = M (evTL O M (mix inB y z2) l); rw [ih.1]
    · show ((M (evTL O M (mix inB y z1) l)).headD false && okFL O M (mix inB y z1) l) =
        ((M (evTL O M (mix inB y z2) l)).headD false && okFL O M (mix inB y z2) l)
      rw [ih.1, ih.2]
theorem detL (z1 z2 : Nat → Bool) : ∀ l, dTL inB O M z1 l = dTL inB O M z2 l → ∀ y,
    evTL O M (mix inB y z1) l = evTL O M (mix inB y z2) l ∧ okFL O M (mix inB y z1) l = okFL O M (mix inB y z2) l
  | .nil, _, _ => ⟨rfl, rfl⟩
  | .cons t l, e, y => by
    have e' : (match depT inB t with | true => dT inB O M z1 t | false => evT O M z1 t ++ [okF O M z1 t]) ++ dTL inB O M z1 l =
        (match depT inB t with | true => dT inB O M z2 t | false => evT O M z2 t ++ [okF O M z2 t]) ++ dTL inB O M z2 l := e
    cases ht : depT inB t with
    | true =>
      rw [ht] at e'
      have sp := app_split _ _ _ _ (by show (dT inB O M z1 t).length = (dT inB O M z2 t).length; rw [len_dT inB O M r hM z1 t, len_dT inB O M r hM z2 t]) e'
      have a := det z1 z2 t ht sp.1 y
      have b := detL z1 z2 l sp.2 y
      refine ⟨?_, ?_⟩
      · show evT O M (mix inB y z1) t ++ evTL O M (mix inB y z1) l = evT O M (mix inB y z2) t ++ evTL O M (mix inB y z2) l
        rw [a.1, b.1]
      · show (okF O M (mix inB y z1) t && okFL O M (mix inB y z1) l) = (okF O M (mix inB y z2) t && okFL O M (mix inB y z2) l)
        rw [a.2, b.2]
    | false =>
      rw [ht] at e'
      have sp := app_split _ _ _ _ (by
        show (evT O M z1 t ++ [okF O M z1 t]).length = (evT O M z2 t ++ [okF O M z2 t]).length
        rw [len_app, len_app, len_evT O M r hM z1 t, len_evT O M r hM z2 t]; rfl) e'
      have sp2 := app_split _ _ _ _ (by rw [len_evT O M r hM z1 t, len_evT O M r hM z2 t]) sp.1
      have hk : okF O M z1 t = okF O M z2 t := by
        have := sp2.2
        injection this
      have f1 := free_T inB O M y z1 t ht
      have f2 := free_T inB O M y z2 t ht
      have b := detL z1 z2 l sp.2 y
      refine ⟨?_, ?_⟩
      · show evT O M (mix inB y z1) t ++ evTL O M (mix inB y z1) l = evT O M (mix inB y z2) t ++ evTL O M (mix inB y z2) l
        rw [f1.1, f2.1, sp2.1, b.1]
      · show (okF O M (mix inB y z1) t && okFL O M (mix inB y z1) l) = (okF O M (mix inB y z2) t && okFL O M (mix inB y z2) l)
        rw [f1.2, f2.2, hk, b.2]
end

def lenR (t : MT) : Nat := match depT inB t with
  | true => lenT inB r t
  | false => 1

theorem len_descR (z : Nat → Bool) (t : MT) : (descR inB O M z t).length = lenR inB r t := by
  unfold descR lenR
  cases depT inB t with
  | true => exact len_dT inB O M r hM z t
  | false => rfl

theorem root_det (z1 z2 : Nat → Bool) (t : MT) (e : descR inB O M z1 t = descR inB O M z2 t) (y : Nat → Bool) :
    okF O M (mix inB y z1) t = okF O M (mix inB y z2) t := by
  unfold descR at e
  cases ht : depT inB t with
  | true => rw [ht] at e; exact (det inB O M r hM z1 z2 t ht e y).2
  | false =>
    rw [ht] at e
    have hk : okF O M z1 t = okF O M z2 t := by injection e
    rw [(free_T inB O M y z1 t ht).2, (free_T inB O M y z2 t ht).2, hk]

/-- **Per block, for a merge tree.** -/
theorem merge_block (t : MT) (F : (Nat → Bool) → Bool) (hF : ∀ x, okF O M x t = F x) (Zs : List (Nat → Bool))
    (hp : PW (LibAccW5.SubO inB F) Zs) : Zs.length ≤ 2 ^ lenR inB r t :=
  LibAccNechCeil.key_pigeon (LibAccW5.SubO inB F) (fun z => descR inB O M z t) (lenR inB r t) (fun z => len_descR inB O M r hM z t)
    (fun a b ⟨y, hy⟩ e => hy (by rw [← hF, ← hF]; exact root_det inB O M r hM a b t e y)) Zs hp
end

section
variable (inB : Nat → Bool)

def cntL : MTL → Nat
  | .nil => 0
  | .cons _ l => cntL l + 1

variable (r : Nat)

mutual
/-- per-block charge: every block-dependent node pays (children)·(r+1); leaves pay their formula charge. -/
def cT : MT → Nat
  | .leaf f => LibAccNechOF.cB inB f
  | .node l => cond (depTL inB l) (cntL l * (r + 1)) 0 + cTL l
def cTL : MTL → Nat
  | .nil => 0
  | .cons t l => cT t + cTL l
end

theorem oL_le (hr : 1 ≤ r) : ∀ t, oL r t ≤ r
  | .leaf _ => hr
  | .node _ => Nat.le_refl r

mutual
theorem lenT_dep (hr : 1 ≤ r) : ∀ t, depT inB t = true → lenT inB r t ≤ cT inB r t
  | .leaf f, h => LibAccNechOF.lenD_dep inB f h
  | .node l, h => by
    have h' : depTL inB l = true := h
    show lenTL inB r l ≤ cond (depTL inB l) (cntL l * (r + 1)) 0 + cTL inB r l
    rw [h']
    have a := lenTL_le hr l
    generalize lenTL inB r l = x at a
    generalize cTL inB r l = q at a
    generalize cntL l * (r + 1) = p at a
    show x ≤ p + q
    rw [Nat.add_comm p q]; exact a
theorem lenTL_le (hr : 1 ≤ r) : ∀ l, lenTL inB r l ≤ cTL inB r l + cntL l * (r + 1)
  | .nil => by show 0 ≤ 0 + 0 * (r + 1); rw [Nat.zero_mul]; exact Nat.le_refl 0
  | .cons t l => by
    show (match depT inB t with | true => lenT inB r t | false => oL r t + 1) + lenTL inB r l ≤
      cT inB r t + cTL inB r l + (cntL l + 1) * (r + 1)
    have hfirst : (match depT inB t with | true => lenT inB r t | false => oL r t + 1) ≤ cT inB r t + (r + 1) := by
      cases ht : depT inB t with
      | true => exact Nat.le_trans (lenT_dep hr t ht) (Nat.le_add_right _ _)
      | false => exact Nat.le_trans (Nat.succ_le_succ (oL_le r hr t)) (Nat.le_add_left _ _)
    have b := lenTL_le hr l
    generalize (match depT inB t with | true => lenT inB r t | false => oL r t + 1) = a at hfirst
    generalize lenTL inB r l = x at b
    generalize cT inB r t = p at hfirst
    generalize cTL inB r l = q at b
    generalize cntL l = c at b
    have e : p + q + (c + 1) * (r + 1) = (p + (r + 1)) + (q + c * (r + 1)) := by lib_nat
    rw [e]; exact Nat.add_le_add hfirst b
end

theorem lenR_le (hr : 1 ≤ r) (t : MT) : lenR inB r t ≤ cT inB r t + 1 := by
  unfold lenR
  cases ht : depT inB t with
  | true => exact Nat.le_trans (lenT_dep inB r hr t ht) (Nat.le_succ _)
  | false => exact Nat.le_add_left 1 _
end

mutual
def lvT : MT → Nat
  | .leaf f => LibAccMagDnf2.lvO f
  | .node l => lvTL l
def lvTL : MTL → Nat
  | .nil => 0
  | .cons t l => lvT t + lvTL l
end

mutual
/-- Σ over nodes of (children)·(r+1)·(formula leaves below), plus the leaves' own TW. -/
def TT (r : Nat) : MT → Nat
  | .leaf f => LibAccNechOF.TW f
  | .node l => cntL l * (r + 1) * lvTL l + TTL r l
def TTL (r : Nat) : MTL → Nat
  | .nil => 0
  | .cons t l => TT r t + TTL r l
end

open LibAccNechED LibAccW5Sum in
mutual
theorem blocksT (q m : Nat) : ∀ t : MT, sI (fun i => ind (depT (inBi q i) t)) m ≤ lvT t
  | .leaf f => LibAccNechOF.blocksO q m f
  | .node l => blocksTL q m l
theorem blocksTL (q m : Nat) : ∀ l : MTL, sI (fun i => ind (depTL (inBi q i) l)) m ≤ lvTL l
  | .nil => by show sI (fun _ => 0) m ≤ 0; rw [LibAccW5Sum.sI_zero]; exact Nat.le_refl 0
  | .cons t l => by
    show sI (fun i => ind (depT (inBi q i) t || depTL (inBi q i) l)) m ≤ lvT t + lvTL l
    refine Nat.le_trans (sI_mono _ _ (fun i => ind_or _ _) m) ?_
    rw [sI_add]
    exact Nat.add_le_add (blocksT q m t) (blocksTL q m l)
end

open LibAccNechED LibAccW5Sum in
theorem node_sum (q m r : Nat) (l : MTL) (ih : sI (fun i => cTL (inBi q i) r l) m ≤ TTL r l) :
    sI (fun i => cond (depTL (inBi q i) l) (cntL l * (r + 1)) 0 + cTL (inBi q i) r l) m ≤ cntL l * (r + 1) * lvTL l + TTL r l := by
  rw [sI_add]
  refine Nat.add_le_add ?_ ih
  have e : sI (fun i => cond (depTL (inBi q i) l) (cntL l * (r + 1)) 0) m = cntL l * (r + 1) * sI (fun i => ind (depTL (inBi q i) l)) m := by
    rw [← sI_mul]
    exact sI_congr _ _ (fun i => by rw [LibAccGapRedNo.cond_ind, Nat.mul_comm]) m
  rw [e]; exact Nat.mul_le_mul_left _ (blocksTL q m l)

open LibAccNechED LibAccW5Sum in
mutual
/-- **Σ over blocks of the charge ≤ TT.** -/
theorem sum_cT (q m r : Nat) : ∀ t : MT, sI (fun i => cT (inBi q i) r t) m ≤ TT r t
  | .leaf f => LibAccNechOF.sum_cB q m f
  | .node l => node_sum q m r l (sum_cTL q m r l)
theorem sum_cTL (q m r : Nat) : ∀ l : MTL, sI (fun i => cTL (inBi q i) r l) m ≤ TTL r l
  | .nil => by show sI (fun _ => 0) m ≤ 0; rw [LibAccW5Sum.sI_zero]; exact Nat.le_refl 0
  | .cons t l => by
    show sI (fun i => cT (inBi q i) r t + cTL (inBi q i) r l) m ≤ TT r t + TTL r l
    rw [sI_add]; exact Nat.add_le_add (sum_cT q m r t) (sum_cTL q m r l)
end

open LibAccNechAF LibAccNechED LibAccNechSep LibAccCompNo LibAccNechCount LibAccGapRedNo in
/-- per block: the ED subfunction family forces w·K ≤ lenR (merge-tree version of AccGapRedNo.blk_lb). -/
theorem lb_block (K w u i : Nat) (hw : 0 < w) (hu : K + 1 ≤ 2 ^ u) (hi : i < K + 1) (O : List Bool → Bool)
    (M : List Bool → List Bool) (r : Nat) (hM : ∀ v, (M v).length = r) (t : MT)
    (hg : ∀ x, okF O M x t = edB K (w + u) x) : w * K ≤ lenR (inBi (w + u) i) r t := by
  let inB := inBi (w + u) i
  have hmix : ∀ y z, okF O M (LibAccMagNechOracle.mix inB y z) t = edB K (w + u) (LibAccNechAF.mix inB y z) := fun y z => by
    rw [hg]
    exact ed_congr K (w + u) _ _ (fun j => by
      show (match inB j with | true => y j | false => z j) = cond (inB j) (y j) (z j)
      cases inB j <;> rfl)
  have hp := pw_map (fun a b : List Bool => a ≠ b ∧ a.length = w * K ∧ b.length = w * K)
    (LibAccW5.SubO inB (fun x => okF O M x t))
    (zOf w u i) (fun a b h => match sub_diff K w u i hw hu hi a b h.2.1 h.2.2 h.1 with
      | ⟨y, hy⟩ => ⟨y, by show okF O M _ t ≠ okF O M _ t; rw [hmix, hmix]; exact hy⟩) (allB (w * K))
    (pw_imp _ _ _ (fun a b ha hb h => ⟨h, allB_len _ a ha, allB_len _ b hb⟩) (pw_allB (w * K)))
  have hc := merge_block inB O M r hM t (fun x => okF O M x t) (fun _ => rfl) _ hp
  rw [len_map, len_allB] at hc
  exact exp_le _ _ hc

open LibAccNechED LibAccW5Sum in
/-- **Nechiporuk transfer through a merge tree (the MMW19 skeleton shape).** If the AND of first output bits of a merge
    tree (merge gates M with r output bits, leaves = oracle formulas) computes element distinctness on K+1 blocks of w+u
    bits, then w·K·(K+1) ≤ TT + (K+1). -/
theorem nech_merge (K w u : Nat) (hw : 0 < w) (hu : K + 1 ≤ 2 ^ u) (O : List Bool → Bool) (M : List Bool → List Bool)
    (r : Nat) (hr : 1 ≤ r) (hM : ∀ v, (M v).length = r) (t : MT) (hg : ∀ x, okF O M x t = edB K (w + u) x) :
    w * K * (K + 1) ≤ TT r t + 1 * (K + 1) := by
  have hlow : sI (fun _ => w * K) (K + 1) ≤ sI (fun i => lenR (inBi (w + u) i) r t) (K + 1) :=
    LibAccGapRedNo.sI_le_lt _ _ (K + 1) (fun i hi => lb_block K w u i hw hu hi O M r hM t hg)
  rw [LibAccW4Sum.sI_const] at hlow
  refine Nat.le_trans hlow (Nat.le_trans (sI_mono _ _ (fun i => lenR_le (inBi (w + u) i) r hr t) (K + 1)) ?_)
  rw [sI_add, LibAccW4Sum.sI_const]
  exact Nat.add_le_add_right (sum_cT (w + u) (K + 1) r t) _

end LibAccNechMerge

#print axioms LibAccNechMerge.free_T
#print axioms LibAccNechMerge.free_TL
#print axioms LibAccNechMerge.len_evT
#print axioms LibAccNechMerge.len_dT
#print axioms LibAccNechMerge.len_dTL
#print axioms LibAccNechMerge.det
#print axioms LibAccNechMerge.detL
#print axioms LibAccNechMerge.len_descR
#print axioms LibAccNechMerge.root_det
#print axioms LibAccNechMerge.merge_block
#print axioms LibAccNechMerge.oL_le
#print axioms LibAccNechMerge.lenT_dep
#print axioms LibAccNechMerge.lenTL_le
#print axioms LibAccNechMerge.lenR_le
#print axioms LibAccNechMerge.blocksT
#print axioms LibAccNechMerge.blocksTL
#print axioms LibAccNechMerge.node_sum
#print axioms LibAccNechMerge.sum_cT
#print axioms LibAccNechMerge.sum_cTL
#print axioms LibAccNechMerge.lb_block
#print axioms LibAccNechMerge.nech_merge
