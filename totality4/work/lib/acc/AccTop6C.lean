/-
  lib/acc/AccTop6C.lean — T46 shared library, P vs NP cell 5' (round 659). **Depth-2 MOD_6 circuits for the second
  count bit: a free set seen at most once per gate has fewer than ten inputs.** A circuit on inputs x (a 0/1 list of
  length n) is a list of bottom gates (support list of (position, weight), table phi) under a MOD_6 top table h.
  A mask m marks free positions; the others are set to 0 (fill). If every bottom gate has at most one support
  entry at a free position and the circuit computes bit 1 of the input count, then the mask has fewer than ten free
  positions (circ_ten). Reduction to AccTop6G.top6_gates.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccTop6G
namespace LibAccTop6C
set_option autoImplicit false
open LibAccB2Forms (bit1)
open LibAccEisRun (cnt)
open LibAccTop6G (getB gval tsum top6_gates)
open LibMod (md)

/-- Put the bits of z at the free positions of m, zeros elsewhere. -/
def fill : List Bool → List Bool → List Bool
  | [], _ => []
  | false :: m, z => false :: fill m z
  | true :: m, [] => false :: fill m []
  | true :: m, b :: z => b :: fill m z

theorem fill_len : ∀ (m z : List Bool), (fill m z).length = m.length
  | [], _ => rfl
  | false :: m, z => by show (fill m z).length + 1 = m.length + 1; rw [fill_len m z]
  | true :: m, [] => by show (fill m []).length + 1 = m.length + 1; rw [fill_len m []]
  | true :: m, _ :: z => by show (fill m z).length + 1 = m.length + 1; rw [fill_len m z]

theorem cnt_fill : ∀ (m z : List Bool), z.length = cnt m → cnt (fill m z) = cnt z
  | [], [], _ => rfl
  | [], _ :: _, h => Nat.noConfusion h
  | false :: m, z, h => by
    show 0 + cnt (fill m z) = cnt z
    rw [Nat.zero_add]; exact cnt_fill m z (by rw [h]; show 0 + cnt m = cnt m; rw [Nat.zero_add])
  | true :: m, [], h => by
    have : (0 : Nat) = 1 + cnt m := h
    rw [Nat.add_comm] at this; exact Nat.noConfusion this
  | true :: m, b :: z, h => by
    show cond b 1 0 + cnt (fill m z) = cond b 1 0 + cnt z
    have h2 : z.length + 1 = cnt m + 1 := by
      have : z.length + 1 = 1 + cnt m := h
      rw [this, Nat.add_comm]
    rw [cnt_fill m z (Nat.succ.inj h2)]

def rank : List Bool → Nat → Nat
  | [], _ => 0
  | _ :: _, 0 => 0
  | b :: m, p + 1 => cond b 1 0 + rank m p

theorem getB_fill_t : ∀ (m z : List Bool) (p : Nat), getB m p = true → z.length = cnt m →
    getB (fill m z) p = getB z (rank m p)
  | [], _, _, h, _ => Bool.noConfusion h
  | false :: _, _, 0, h, _ => Bool.noConfusion h
  | true :: _, [], 0, _, h => by
    have : (0 : Nat) = 1 + _ := h
    rw [Nat.add_comm] at this; exact Nat.noConfusion this
  | true :: _, _ :: _, 0, _, _ => rfl
  | false :: m, z, p + 1, h, hz => by
    show getB (fill m z) p = getB z (0 + rank m p)
    rw [Nat.zero_add]
    exact getB_fill_t m z p h (by rw [hz]; show 0 + cnt m = cnt m; rw [Nat.zero_add])
  | true :: m, [], p + 1, _, h => by
    have : (0 : Nat) = 1 + _ := h
    rw [Nat.add_comm] at this; exact Nat.noConfusion this
  | true :: m, b :: z, p + 1, h, hz => by
    show getB (fill m z) p = getB (b :: z) (1 + rank m p)
    rw [Nat.add_comm]
    show getB (fill m z) p = getB z (rank m p)
    have h2 : z.length + 1 = cnt m + 1 := by
      have : z.length + 1 = 1 + cnt m := hz
      rw [this, Nat.add_comm]
    exact getB_fill_t m z p h (Nat.succ.inj h2)

theorem getB_fill_f : ∀ (m z : List Bool) (p : Nat), getB m p = false → getB (fill m z) p = false
  | [], _, _, _ => rfl
  | false :: _, _, 0, _ => rfl
  | true :: _, _, 0, h => Bool.noConfusion h
  | false :: m, z, p + 1, h => getB_fill_f m z p h
  | true :: m, [], p + 1, h => getB_fill_f m [] p h
  | true :: m, _ :: z, p + 1, h => getB_fill_f m z p h

theorem getB_len : ∀ (z : List Bool) (p : Nat), z.length ≤ p → getB z p = false
  | [], _, _ => rfl
  | _ :: _, 0, h => absurd h (Nat.not_succ_le_zero _)
  | _ :: z, p + 1, h => getB_len z p (Nat.le_of_succ_le_succ h)

/-- Form of a gate: sum of the weights at the switched-on support positions. -/
def fm (x : List Bool) : List (Nat × Nat) → Nat
  | [] => 0
  | e :: S => cond (getB x e.1) e.2 0 + fm x S

/-- Support entries at free positions. -/
def ce (m : List Bool) : List (Nat × Nat) → Nat
  | [] => 0
  | e :: S => cond (getB m e.1) 1 0 + ce m S

theorem fm_zero (m : List Bool) : ∀ (S : List (Nat × Nat)) (z : List Bool), ce m S = 0 → fm (fill m z) S = 0
  | [], _, _ => rfl
  | e :: S, z, h => by
    cases hm : getB m e.1 with
    | true =>
      have : cond (getB m e.1) 1 0 + ce m S = 0 := h
      rw [hm] at this
      have : 1 + ce m S = 0 := this
      rw [Nat.add_comm] at this; exact Nat.noConfusion this
    | false =>
      have h2 : ce m S = 0 := by
        have : cond (getB m e.1) 1 0 + ce m S = 0 := h
        rw [hm] at this; have : 0 + ce m S = 0 := this; rw [Nat.zero_add] at this; exact this
      show cond (getB (fill m z) e.1) e.2 0 + fm (fill m z) S = 0
      rw [getB_fill_f m z e.1 hm, fm_zero m S z h2]; rfl

theorem fm_one (m : List Bool) : ∀ (S : List (Nat × Nat)), ce m S = 1 →
    ∃ p w, getB m p = true ∧ ∀ z : List Bool, fm (fill m z) S = cond (getB (fill m z) p) w 0
  | [], h => Nat.noConfusion h
  | e :: S, h => by
    cases hm : getB m e.1 with
    | true =>
      have h0 : ce m S = 0 := by
        have : cond (getB m e.1) 1 0 + ce m S = 1 := h
        rw [hm] at this; have : 1 + ce m S = 1 := this
        rw [Nat.add_comm] at this; exact Nat.succ.inj this
      refine ⟨e.1, e.2, hm, fun z => ?_⟩
      show cond (getB (fill m z) e.1) e.2 0 + fm (fill m z) S = _
      rw [fm_zero m S z h0, Nat.add_zero]
    | false =>
      have h1 : ce m S = 1 := by
        have : cond (getB m e.1) 1 0 + ce m S = 1 := h
        rw [hm] at this; have : 0 + ce m S = 1 := this; rw [Nat.zero_add] at this; exact this
      obtain ⟨p, w, hp, hf⟩ := fm_one m S h1
      refine ⟨p, w, hp, fun z => ?_⟩
      show cond (getB (fill m z) e.1) e.2 0 + fm (fill m z) S = _
      rw [getB_fill_f m z e.1 hm, hf z]; exact Nat.zero_add _

/-- A bottom gate: support list and table. -/
abbrev Gate := List (Nat × Nat) × (Nat → Nat)

def topsum (x : List Bool) : List Gate → Nat
  | [] => 0
  | g :: C => g.2 (md 6 (fm x g.1)) + topsum x C

theorem ce_le1 (n : Nat) (h : n ≤ 1) : n = 0 ∨ n = 1 := by
  cases n with
  | zero => exact Or.inl rfl
  | succ k =>
    cases k with
    | zero => exact Or.inr rfl
    | succ j => exact absurd (Nat.le_of_succ_le_succ h) (Nat.not_succ_le_zero j)

/-- Each gate, restricted, becomes a pinned gate (pin, value at 0, value at 1). -/
theorem restrict (m : List Bool) (t : Nat) (ht : cnt m = t) : ∀ (C : List Gate), (∀ g, g ∈ C → ce m g.1 ≤ 1) →
    ∃ G : List (Nat × Nat × Nat), ∀ z : List Bool, z.length = t → topsum (fill m z) C = tsum z G
  | [], _ => ⟨[], fun _ _ => rfl⟩
  | g :: C, hC => by
    obtain ⟨G, hG⟩ := restrict m t ht C (fun g' hg' => hC g' (List.Mem.tail _ hg'))
    cases ce_le1 _ (hC g (List.Mem.head _)) with
    | inl h0 =>
      refine ⟨(t, g.2 0, g.2 0) :: G, fun z hz => ?_⟩
      show g.2 (md 6 (fm (fill m z) g.1)) + topsum (fill m z) C = gval z (t, g.2 0, g.2 0) + tsum z G
      rw [fm_zero m g.1 z h0, hG z hz]
      show g.2 0 + tsum z G = cond (getB z t) (g.2 0) (g.2 0) + tsum z G
      rw [getB_len z t (by rw [hz]; exact Nat.le_refl t)]; rfl
    | inr h1 =>
      obtain ⟨p, w, hp, hf⟩ := fm_one m g.1 h1
      refine ⟨(rank m p, g.2 0, g.2 (md 6 w)) :: G, fun z hz => ?_⟩
      show g.2 (md 6 (fm (fill m z) g.1)) + topsum (fill m z) C = gval z (rank m p, g.2 0, g.2 (md 6 w)) + tsum z G
      rw [hf z, hG z hz, getB_fill_t m z p hp (by rw [hz, ht])]
      show g.2 (md 6 (cond (getB z (rank m p)) w 0)) + tsum z G
        = cond (getB z (rank m p)) (g.2 (md 6 w)) (g.2 0) + tsum z G
      cases getB z (rank m p) <;> rfl

/-- **A depth-2 MOD_6 circuit computing the second count bit: a free mask seen at most once by every bottom gate
    has fewer than ten free positions.** -/
theorem circ_ten (n : Nat) (C : List Gate) (h : Nat → Bool)
    (hC : ∀ x : List Bool, x.length = n → h (md 6 (topsum x C)) = bit1 (cnt x))
    (m : List Bool) (hm : m.length = n) (hce : ∀ g, g ∈ C → ce m g.1 ≤ 1) : cnt m < 10 := by
  obtain ⟨G, hG⟩ := restrict m (cnt m) rfl C hce
  apply top6_gates (cnt m) 0 G h
  intro z hz
  rw [← hG z hz, Nat.zero_add, ← cnt_fill m z hz]
  exact hC (fill m z) (by rw [fill_len, hm])

end LibAccTop6C

#print axioms LibAccTop6C.fill
#print axioms LibAccTop6C.fill_len
#print axioms LibAccTop6C.cnt_fill
#print axioms LibAccTop6C.rank
#print axioms LibAccTop6C.getB_fill_t
#print axioms LibAccTop6C.getB_fill_f
#print axioms LibAccTop6C.getB_len
#print axioms LibAccTop6C.fm
#print axioms LibAccTop6C.ce
#print axioms LibAccTop6C.fm_zero
#print axioms LibAccTop6C.fm_one
#print axioms LibAccTop6C.topsum
#print axioms LibAccTop6C.ce_le1
#print axioms LibAccTop6C.restrict
#print axioms LibAccTop6C.circ_ten
