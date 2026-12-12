/-
  ym/FlatCnt — T27, cycle 75 (two-sided area law, step 1): the vertices of the flat R×T surface.
    isF R T r u     u = x :: y :: r with x < R, y < T
    FV              filt isF (inV n k 0 1): the lower-left corners of the flat plaquettes, as a filter of the (0,1)-block of PB
    cnt_FV          #{v ∈ FV : v = u} = [isF u]       (R, T < n, r valid of length k)
  Lean 4 core only, proofs by hand, no axioms.
-/
import ym.PermTools

namespace FlatCnt

open YMChain LatEnc LatList PlaqCert LoopCert BoxPlaq BoxDeg VertCnt PairSum PlaqDot S2cFinal AnimalSum

def isF (R T : Nat) (r : List Nat) : List Nat → Bool
  | [] => false
  | [_] => false
  | x :: y :: w => Nat.ble (x + 1) R && (Nat.ble (y + 1) T && lbeq w r)

def FV (n k R T : Nat) (r : List Nat) : List (List Nat) := filt (isF R T r) (inV n k 0 1)

theorem isF_form (R T : Nat) (r : List Nat) : ∀ u, isF R T r u = true → ∃ x y, u = x :: y :: r ∧ x + 1 ≤ R ∧ y + 1 ≤ T
  | [], h => absurd h (fun c => Bool.noConfusion c)
  | [_], h => absurd h (fun c => Bool.noConfusion c)
  | x :: y :: w, h => ⟨x, y, by rw [lbeq_eq w r (AnimalTouch.and_r _ _ (AnimalTouch.and_r _ _ h))],
      Box3Area.ble_le _ _ (AnimalTouch.and_l _ _ h), Box3Area.ble_le _ _ (AnimalTouch.and_l _ _ (AnimalTouch.and_r _ _ h))⟩

theorem allLtB_of : ∀ (n : Nat) (v : List Nat), allLt n v → allLtB n v = true
  | _, [], _ => rfl
  | n, x :: v, h => by
    show (Nat.ble (x + 1) n && allLtB n v) = true
    rw [ble_of_le _ _ h.1, allLtB_of n v h.2]; rfl

theorem mem_FV (n k R T : Nat) (r : List Nat) (hR : R + 1 ≤ n) (hT : T + 1 ≤ n) (hr : r.length = k) (hrv : allLt n r)
    (x y : Nat) (hx : x + 1 ≤ R) (hy : y + 1 ≤ T) : memL (x :: y :: r) (FV n k R T r) := by
  have hfx : isF R T r (x :: y :: r) = true := by
    show (Nat.ble (x + 1) R && (Nat.ble (y + 1) T && lbeq r r)) = true
    rw [ble_of_le _ _ hx, ble_of_le _ _ hy, lbeq_refl]; rfl
  apply mem_filt _ _ hfx
  apply mem_filt
  · show (allLtB n ((x + 1) :: y :: r) && allLtB n (x :: (y + 1) :: r)) = true
    have a1 : allLt n ((x + 1) :: y :: r) := ⟨Nat.le_trans (Nat.succ_le_succ hx) hR, Nat.le_trans (Nat.le_succ_of_le hy) hT, hrv⟩
    have a2 : allLt n (x :: (y + 1) :: r) := ⟨Nat.le_trans (Nat.le_succ_of_le hx) hR, Nat.le_trans (Nat.succ_le_succ hy) hT, hrv⟩
    rw [allLtB_of n _ a1, allLtB_of n _ a2]; rfl
  · apply mem_verts n (k + 2)
    · show r.length + 2 = k + 2; rw [hr]
    · exact ⟨Nat.le_trans (Nat.le_succ_of_le hx) hR, Nat.le_trans (Nat.le_succ_of_le hy) hT, hrv⟩

theorem cnt_pos_of_mem {A : Type} (p : A → Bool) (a : A) (hp : p a = true) : ∀ l : List A, memL a l → 1 ≤ cntL p l
  | [], h => absurd h id
  | x :: l, h => by
    show 1 ≤ (if p x = true then 1 else 0) + cntL p l
    rcases h with e | e
    · rw [← e, FiniteRecChain.ite_pos' _ _ hp]; exact Nat.le_add_right 1 _
    · exact Nat.le_trans (cnt_pos_of_mem p a hp l e) (Nat.le_add_left _ _)

/-- **#{v ∈ FV : v = u} = [isF u].** -/
theorem cnt_FV (n k R T : Nat) (r : List Nat) (hR : R + 1 ≤ n) (hT : T + 1 ≤ n) (hr : r.length = k) (hrv : allLt n r)
    (u : List Nat) : cntL (fun v => lbeq v u) (FV n k R T r) = ib (isF R T r u) := by
  have hle : cntL (fun v => lbeq v u) (FV n k R T r) ≤ 1 :=
    Nat.le_trans (cntL_filt _ _ _) (Nat.le_trans (cntL_filt _ _ _) (cnt_verts n (k + 2) u))
  cases hf : isF R T r u
  · show cntL (fun v => lbeq v u) (FV n k R T r) = 0
    have z := cntL_mono_mem (fun v => lbeq v u) (fun _ => false) (FV n k R T r) (fun v hv hl => by
      have hv' := (mem_filt_inv _ v _ hv).2
      rw [lbeq_eq v u hl, hf] at hv'
      exact hv')
    rw [cntL_false _ (fun _ => rfl)] at z
    exact Nat.le_antisymm z (Nat.zero_le _)
  · show cntL (fun v => lbeq v u) (FV n k R T r) = 1
    obtain ⟨x, y, e, hx, hy⟩ := isF_form R T r u hf
    have hm := mem_FV n k R T r hR hT hr hrv x y hx hy
    rw [← e] at hm
    exact Nat.le_antisymm hle (cnt_pos_of_mem (fun v => lbeq v u) u (lbeq_refl u) _ hm)

end FlatCnt

#print axioms FlatCnt.isF
#print axioms FlatCnt.FV
#print axioms FlatCnt.isF_form
#print axioms FlatCnt.allLtB_of
#print axioms FlatCnt.mem_FV
#print axioms FlatCnt.cnt_pos_of_mem
#print axioms FlatCnt.cnt_FV
