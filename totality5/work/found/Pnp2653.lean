/-
  T330 piece 2653. found/Pnp2653 -- W53s attack (l), step l4c: the hybrid lower bound.
  A depth-2 circuit with top MOD_6 accepting {0} and period-6 bottom gates on N = W B inputs, W = 10 (t_L + 1),
  whose gates are either among t_L listed large-support gates (as) or have support at most d, does not compute AND_N
  when the parameters of w53a_main hold for B = m + k + T blocks (w53_hybrid). Proof: the zero-sum blocks of
  Pnp2645 (window b at offset W b), the block substitution (Pnp2647, 2649, 2651) turns the circuit into one on B
  inputs computing AND_B in which every gate has support at most d (large gates get support 0); then w53a_main.
  So small-support attack (a) extends to circuits with t_L arbitrary large gates at the cost N -> N / (10 (t_L + 1)).
    * ss_sumF, mem_getI, bsum_large, len_mapT, mem_mapT, w53_hybrid.
  CIC dependence: none.
-/
import found.Pnp2652
namespace Found.Pnp2653
set_option autoImplicit false
open LibMod (md)
open Found.Pnp2579 (Gate)
open Found.Pnp2558 (ss)
open Found.Pnp2560 (getI)
open Found.Pnp2639 (supp)
open Found.Pnp2647 (sumF bsum xs)
open Found.Pnp2645 (blk blk_ok colW)
open Found.Pnp2651 (tg)

theorem ss_sumF (g : Nat -> Nat -> Nat) (s : Nat -> Bool) (i : Nat) : forall n,
    ss g s n i = sumF (fun j => cond (s j) (g j i) 0) n
  | 0 => rfl
  | n + 1 => by
    show ss g s n i + cond (s n) (g n i) 0 = sumF _ n + cond (s n) (g n i) 0
    rw [ss_sumF g s i n]

theorem mem_getI (a : Nat -> Nat) : forall as : List (Nat -> Nat), List.Mem a as ->
    Exists fun i => i < as.length /\ getI as i = a
  | _ :: _, .head _ => ⟨0, Nat.succ_pos _, rfl⟩
  | _ :: as, .tail _ h => by
    obtain ⟨i, hi, e⟩ := mem_getI a as h
    exact ⟨i + 1, Nat.succ_lt_succ hi, e⟩

/-- **The block sums of a listed large gate vanish mod 6.** -/
theorem bsum_large (as : List (Nat -> Nat)) (W' : Nat) (hW : 10 * (as.length + 1) = W' + 1) (a : Nat -> Nat)
    (ha : List.Mem a as) (b : Nat) :
    md 6 (bsum (fun b r => blk as ((W' + 1) * b) r) (W' + 1) a b) = 0 := by
  obtain ⟨i, hi, e⟩ := mem_getI a as ha
  have h := (blk_ok as ((W' + 1) * b)).1 i (Nat.lt_succ_of_lt hi)
  rw [ss_sumF, hW] at h
  rw [<- e]
  exact h

theorem len_mapT (f : Gate -> Gate) : forall gs : List Gate, (gs.map f).length = gs.length
  | [] => rfl
  | _ :: gs => congrArg (fun q => q + 1) (len_mapT f gs)

theorem mem_mapT (f : Gate -> Gate) (g' : Gate) (gs : List Gate) (h : List.Mem g' (gs.map f)) :
    Exists fun g => List.Mem g gs /\ f g = g' :=
  Found.Pnp2643.mem_map_inv f g' gs h

/-- **The hybrid lower bound: t_L large gates cost a factor 10 (t_L + 1) in the input length.** -/
theorem w53_hybrid (m k T d s c : Nat) (as : List (Nat -> Nat)) (gs : List Gate)
    (hp : forall g, List.Mem g gs -> forall v, g.2 (v + 6) = g.2 v)
    (hC : forall x, Nat.beq (md 6 (c + Found.Pnp2589.cnt (10 * (as.length + 1) * (m + k + T)) x gs)) 0 =
      LibAccDagAnd.andB x (10 * (as.length + 1) * (m + k + T)))
    (hcls : forall g, List.Mem g gs -> List.Mem g.1 as \/ supp g.1 (10 * (as.length + 1) * (m + k + T)) ≤ d)
    (hT : gs.length * Found.Pnp2625.cN d (k + 1) * Found.Pnp2631.prodA m T < Found.Pnp2631.prodA (m + k + 1) T)
    (hs : ((5 * k + 2) + (5 * k + 2)) * 2 ^ (5 * k + 1) < s) (hn : (5 * k + 1) * s ≤ m + k) : False := by
  have hW : 10 * (as.length + 1) = (10 * as.length + 9) + 1 := by lib_nat
  generalize 10 * as.length + 9 = W' at hW
  rw [hW] at hC hcls
  let sel : Nat -> Nat -> Bool := fun b r => blk as ((W' + 1) * b) r
  let B := m + k + T
  have hne : forall b, b < B -> Found.Pnp2643.anyB (sel b) (W' + 1) = true := fun b _ => by
    obtain ⟨j, hj, hs'⟩ := (blk_ok as ((W' + 1) * b)).2
    rw [hW] at hj
    exact Found.Pnp2643.anyB_true _ _ j hj hs'
  apply Found.Pnp2639.w53a_main m k T d s c (gs.map (tg sel (W' + 1) B))
  · intro g' hg'
    obtain ⟨g, hg, e⟩ := mem_mapT _ g' gs hg'
    rw [<- e]
    exact Found.Pnp2651.tg_per sel (W' + 1) B g (hp g hg)
  · intro y
    rw [Found.Pnp2651.cnt_tg sel W' B y gs, hC (xs sel B (W' + 1) y)]
    exact Found.Pnp2649.and_xs sel W' y B hne B (Nat.le_refl B)
  · intro g' hg'
    obtain ⟨g, hg, e⟩ := mem_mapT _ g' gs hg'
    rw [<- e]
    show Found.Pnp2625.cntF (Found.Pnp2633.mem6 (bsum sel (W' + 1) g.1)) B ≤ d
    cases hcls g hg with
    | inl hl =>
      rw [Found.Pnp2651.supp_zero _ B (fun b _ => bsum_large as W' hW g.1 hl b)]
      exact Nat.zero_le d
    | inr hr => exact Nat.le_trans (Found.Pnp2651.supp_bsum sel (W' + 1) g.1 B) hr
  · rw [len_mapT]; exact hT
  · exact hs
  · exact hn

end Found.Pnp2653

#print axioms Found.Pnp2653.ss_sumF
#print axioms Found.Pnp2653.mem_getI
#print axioms Found.Pnp2653.bsum_large
#print axioms Found.Pnp2653.len_mapT
#print axioms Found.Pnp2653.mem_mapT
#print axioms Found.Pnp2653.w53_hybrid
