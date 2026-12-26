/-
  T330 piece 2778. found/Pnp2778 -- W53s attack (b2), step b2-4b: freeing any block of inputs.
  perm s m composes the swaps k <-> s + k for k < m; when m <= s it sends k < m to s + k (perm_lt) and fixes the
  places outside both blocks (perm_fix). permI composes the same swaps in reverse order and undoes perm (permI_perm).
  Both keep every sum over n places when s + m <= n (sp_perm). Renaming a period-6 gate list by perm keeps the gate
  counts (cnt_ren). A gate of the renamed list touches the first m inputs exactly when the original gate touches the
  block s, ..., s + m - 1 (live_ren). With cntW_block of Pnp2774 this frees any block (cntW_any): if CntW m B and at
  most B gates touch the block s, ..., s + m - 1 (m <= s, s + m <= m + j), the list on m + j inputs has a
  count-keeping input with a zero.
    * sw_sw, perm, permI, permI_perm, lt_ne', perm_fix, perm_lt, SP, sp_perm, ren, cnt_ren, per_ren,
      shG, dead_congr, live_ren, len_map2, cntW_block', cntW_any.
  CIC dependence: none.
-/
import found.Pnp2776
namespace Found.Pnp2778
set_option autoImplicit false
open LibMod (md)
open Found.Pnp2579 (Gate gval)
open Found.Pnp2578 (lsum)
open Found.Pnp2589 (cnt)
open Found.Pnp2678 (Per)
open Found.Pnp2770 (CntW)
open Found.Pnp2772 (deadB liveL)
open Found.Pnp2776 (sumF sw sw_i sw_j sw_o)

theorem sw_sw (i j k : Nat) : sw i j (sw i j k) = k := by
  cases Nat.decEq k i with
  | isTrue e => rw [e, sw_i, sw_j]
  | isFalse ni =>
    cases Nat.decEq k j with
    | isTrue e => rw [e, sw_j, sw_i]
    | isFalse nj => rw [sw_o i j k ni nj, sw_o i j k ni nj]

def perm (s : Nat) : Nat -> Nat -> Nat
  | 0, k => k
  | m + 1, k => perm s m (sw m (s + m) k)

def permI (s : Nat) : Nat -> Nat -> Nat
  | 0, k => k
  | m + 1, k => sw m (s + m) (permI s m k)

theorem permI_perm (s : Nat) : forall m k, permI s m (perm s m k) = k
  | 0, _ => rfl
  | m + 1, k => by
    show sw m (s + m) (permI s m (perm s m (sw m (s + m) k))) = k
    rw [permI_perm s m, sw_sw]

theorem lt_ne' (a b : Nat) (h : a < b) : a ≠ b := fun e => Nat.lt_irrefl b (e ▸ h)

theorem perm_fix (s : Nat) : forall m j, m ≤ j -> (j < s \/ s + m ≤ j) -> perm s m j = j
  | 0, _, _, _ => rfl
  | m + 1, j, hm, hj => by
    show perm s m (sw m (s + m) j) = j
    have h1 : j ≠ m := fun e => Nat.lt_irrefl m (Nat.lt_of_lt_of_le (Nat.lt_succ_self m) (e ▸ hm))
    have h2 : j ≠ s + m := fun e => by
      cases hj with
      | inl h =>
        rw [e] at h
        exact Nat.lt_irrefl s (Nat.lt_of_le_of_lt (Nat.le_add_right s m) h)
      | inr h =>
        rw [e] at h
        exact Nat.lt_irrefl (s + m) (Nat.lt_of_lt_of_le (Nat.lt_succ_self (s + m)) h)
    rw [sw_o m (s + m) j h1 h2]
    exact perm_fix s m j (Nat.le_of_succ_le hm) (by
      cases hj with
      | inl h => exact .inl h
      | inr h => exact .inr (Nat.le_of_succ_le h))

theorem perm_lt (s : Nat) : forall m k, m ≤ s -> k < m -> perm s m k = s + k
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | m + 1, k, hs, hk => by
    show perm s m (sw m (s + m) k) = s + k
    cases Nat.lt_or_ge k m with
    | inl hl =>
      have hs' : m ≤ s := Nat.le_of_succ_le hs
      have n2 : k ≠ s + m := fun e => Nat.lt_irrefl k (Nat.lt_of_lt_of_le hl (Nat.le_trans hs' (e ▸ Nat.le_add_right s m)))
      rw [sw_o m (s + m) k (lt_ne' k m hl) n2]
      exact perm_lt s m k hs' hl
    | inr hg =>
      have e : k = m := Nat.le_antisymm (Nat.le_of_lt_succ hk) hg
      rw [e, sw_i]
      exact perm_fix s m (s + m) (Nat.le_trans (Nat.le_of_succ_le hs) (Nat.le_add_right s m)) (.inr (Nat.le_refl _))

/-- A renaming that keeps every sum over n places. -/
def SP (p : Nat -> Nat) (n : Nat) : Prop := forall t : Nat -> Nat, sumF (fun k => t (p k)) n = sumF t n

theorem sp_perm (s n : Nat) : forall m, s + m ≤ n -> SP (perm s m) n
  | 0, _ => fun _ => rfl
  | m + 1, h => fun t => by
    have hm : m < n := Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_succ_self m) (Nat.le_add_left (m + 1) s)) h
    have hsm : s + m < n := Nat.lt_of_lt_of_le (Nat.lt_succ_self (s + m)) h
    show sumF (fun k => t (perm s m (sw m (s + m) k))) n = sumF t n
    rw [Found.Pnp2776.sum_swap (fun k => t (perm s m k)) n m (s + m) hm hsm]
    exact sp_perm s n m (Nat.le_trans (Nat.le_succ _) h) t

/-- Renaming a gate. -/
def ren (p : Nat -> Nat) (g : Gate) : Gate := (fun k => g.1 (p k), g.2)

theorem cnt_ren (p : Nat -> Nat) (n : Nat) (hp : SP p n) (x : Nat -> Bool) :
    forall gs : List Gate, cnt n (fun k => x (p k)) (gs.map (ren p)) = cnt n x gs
  | [] => rfl
  | g :: gs => by
    show cond (g.2 (lsum (fun k => g.1 (p k)) (fun k => x (p k)) n)) 1 0 + cnt n (fun k => x (p k)) (gs.map (ren p)) =
      cond (g.2 (lsum g.1 x n)) 1 0 + cnt n x gs
    rw [Found.Pnp2776.lsum_sumF, Found.Pnp2776.lsum_sumF g.1 x n, hp (fun k => cond (x k) (g.1 k) 0), cnt_ren p n hp x gs]

theorem per_ren (p : Nat -> Nat) : forall gs : List Gate, Per gs -> Per (gs.map (ren p))
  | [], _ => fun _ h => nomatch h
  | g :: gs, hpg => fun g' hg' => by
    cases hg' with
    | head => exact hpg g (.head _)
    | tail _ h => exact per_ren p gs (fun g'' h'' => hpg g'' (.tail _ h'')) g' h

/-- The gate seen on the block starting at s. -/
def shG (s : Nat) (g : Gate) : Gate := (fun k => g.1 (s + k), g.2)

theorem dead_congr (a b : Nat -> Nat) : forall m, (forall k, k < m -> a k = b k) -> deadB a m = deadB b m
  | 0, _ => rfl
  | m + 1, h => by
    show (deadB a m && Nat.beq (a m) 0) = (deadB b m && Nat.beq (b m) 0)
    rw [dead_congr a b m (fun k hk => h k (Nat.lt_succ_of_lt hk)), h m (Nat.lt_succ_self m)]

theorem live_ren (s m : Nat) (hs : m ≤ s) : forall gs : List Gate,
    (liveL m (gs.map (ren (perm s m)))).length = (liveL m (gs.map (shG s))).length
  | [] => rfl
  | g :: gs => by
    have hd : deadB (fun k => g.1 (perm s m k)) m = deadB (fun k => g.1 (s + k)) m :=
      dead_congr _ _ m (fun k hk => by show g.1 (perm s m k) = g.1 (s + k); rw [perm_lt s m k hs hk])
    show (cond (deadB (fun k => g.1 (perm s m k)) m) (liveL m (gs.map (ren (perm s m)))) (ren (perm s m) g :: liveL m (gs.map (ren (perm s m))))).length =
      (cond (deadB (fun k => g.1 (s + k)) m) (liveL m (gs.map (shG s))) (shG s g :: liveL m (gs.map (shG s)))).length
    rw [hd]
    cases deadB (fun k => g.1 (s + k)) m with
    | true => exact live_ren s m hs gs
    | false => exact congrArg (· + 1) (live_ren s m hs gs)

theorem len_map2 {A B : Type} (f : A -> B) : forall l : List A, (l.map f).length = l.length
  | [] => rfl
  | _ :: l => congrArg (· + 1) (len_map2 f l)

/-- cntW_block of Pnp2774 with the zero place below m. -/
theorem cntW_block' (m j B : Nat) (h : CntW m B) (gs : List Gate) (hp : Per gs) (hl : (liveL m gs).length ≤ B) :
    Exists fun x : Nat -> Bool => Exists fun i => i < m /\ x i = false /\
      md 2 (cnt (m + j) x gs) = md 2 (cnt (m + j) (fun _ => true) gs) /\
      md 3 (cnt (m + j) x gs) = md 3 (cnt (m + j) (fun _ => true) gs) := by
  obtain ⟨x, i, hi, h0, h2, h3⟩ := Found.Pnp2774.cntW_live m B h (gs.map (Found.Pnp2770.rG m j)) (Found.Pnp2770.per_map m j gs hp)
    (by rw [Found.Pnp2774.live_map]; exact hl)
  have hone : cnt m (fun _ => true) (gs.map (Found.Pnp2770.rG m j)) = cnt (m + j) (fun _ => true) gs := by
    rw [Found.Pnp2770.cnt_rG]
    exact Found.Pnp2770.cnt_congr _ _ _ (fun k => by
      show cond (Nat.blt k m) true true = true
      cases Nat.blt k m <;> rfl) gs
  refine ⟨Found.Pnp2770.ext m x, i, hi, by rw [Found.Pnp2770.ext_lt m x i hi]; exact h0, ?_, ?_⟩
  · rw [<- Found.Pnp2770.cnt_rG, <- hone]; exact h2
  · rw [<- Found.Pnp2770.cnt_rG, <- hone]; exact h3

/-- **Any block of inputs can be the free block.** -/
theorem cntW_any (m j B s : Nat) (h : CntW m B) (hs : m ≤ s) (hn : s + m ≤ m + j) (gs : List Gate) (hp : Per gs)
    (hl : (liveL m (gs.map (shG s))).length ≤ B) :
    Exists fun x : Nat -> Bool => Exists fun i => i < m + j /\ x i = false /\
      md 2 (cnt (m + j) x gs) = md 2 (cnt (m + j) (fun _ => true) gs) /\
      md 3 (cnt (m + j) x gs) = md 3 (cnt (m + j) (fun _ => true) gs) := by
  have hsp := sp_perm s (m + j) m hn
  obtain ⟨x', i, hi, h0, h2, h3⟩ := cntW_block' m j B h (gs.map (ren (perm s m))) (per_ren _ gs hp)
    (by rw [live_ren s m hs gs]; exact hl)
  have hx : forall k, (fun k => x' (permI s m k)) (perm s m k) = x' k := fun k => by
    show x' (permI s m (perm s m k)) = x' k
    rw [permI_perm]
  have hc : cnt (m + j) (fun k => x' (permI s m k)) gs = cnt (m + j) x' (gs.map (ren (perm s m))) := by
    rw [<- cnt_ren (perm s m) (m + j) hsp (fun k => x' (permI s m k)) gs]
    exact Found.Pnp2770.cnt_congr _ _ _ hx _
  have h1 : cnt (m + j) (fun _ => true) gs = cnt (m + j) (fun _ => true) (gs.map (ren (perm s m))) :=
    (cnt_ren (perm s m) (m + j) hsp (fun _ => true) gs).symm
  have hlt : perm s m i < m + j := by
    rw [perm_lt s m i hs hi]
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi s) hn
  exact ⟨fun k => x' (permI s m k), perm s m i, hlt, by show x' (permI s m (perm s m i)) = false; rw [permI_perm]; exact h0,
    by rw [hc, h1]; exact h2, by rw [hc, h1]; exact h3⟩

end Found.Pnp2778

#print axioms Found.Pnp2778.sw_sw
#print axioms Found.Pnp2778.permI_perm
#print axioms Found.Pnp2778.lt_ne'
#print axioms Found.Pnp2778.perm_fix
#print axioms Found.Pnp2778.perm_lt
#print axioms Found.Pnp2778.sp_perm
#print axioms Found.Pnp2778.cnt_ren
#print axioms Found.Pnp2778.per_ren
#print axioms Found.Pnp2778.dead_congr
#print axioms Found.Pnp2778.live_ren
#print axioms Found.Pnp2778.len_map2
#print axioms Found.Pnp2778.cntW_block'
#print axioms Found.Pnp2778.cntW_any
