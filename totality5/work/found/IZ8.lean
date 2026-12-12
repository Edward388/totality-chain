/-
  Shared tool R5, part 3. found/IZ8 — bounds for a finite list of formulas
  inside a model of ZF:
  * Bnd k only depends on the positions k (the level) and k+1 (the bound);
  * WBv ψ Y w: "parameters from Y with a witness for ψ have one in V_w",
    definable in Y and w; monotone in w; for every Y some ordinal w works;
  * for a finite list of L0 formulas and an ordinal u, an ordinal y ⊇ u
    works for all of them at the level V_u (WBL), and WBL is monotone.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.IZ7

namespace Found

namespace IZ

open FO FOCT NBGc RF

variable (M : ZM)

section B

variable (ψ : Fm) (k : Nat)

theorem bnd_agree (hf : FV (k + 1) ψ) : (j : Nat) → j ≤ k → ∀ v v' : Nat → M.D,
    (∀ i, j ≤ i → i ≤ k + 1 → v i = v' i) → Bnd M ψ k j v → Bnd M ψ k j v'
  | 0, _, v, v', h, hb => fun hex =>
    have e : ∀ d, Sat M.R ψ (ext v d) ↔ Sat M.R ψ (ext v' d) :=
      psi_agree M ψ k hf (fun i hi => h i (Nat.zero_le i) (Nat.le_succ_of_le (Nat.le_of_lt hi)))
    match hb (match hex with | ⟨d, hd⟩ => ⟨d, (e d).2 hd⟩) with
    | ⟨d, ⟨yw, hyw, hd⟩, hs⟩ => ⟨d, ⟨yw, by rw [← h (k + 1) (Nat.zero_le _) (Nat.le_refl _)]; exact hyw, hd⟩, (e d).1 hs⟩
  | j + 1, hj, v, v', h, hb => fun s hs =>
    have hjk : j < k := Nat.lt_of_succ_le hj
    have hk : v k = v' k := h k hj (Nat.le_succ k)
    bnd_agree hf j (Nat.le_of_lt hjk) (upd M v j s) (upd M v' j s) (fun i hi hik =>
      (Nat.lt_or_ge j i).elim
        (fun hlt => by
          rw [upd_ne M v s (Nat.ne_of_gt hlt), upd_ne M v' s (Nat.ne_of_gt hlt)]
          exact h i hlt hik)
        (fun hge => by
          have e : i = j := Nat.le_antisymm hge hi
          rw [e, upd_eq, upd_eq]))
      (hb s (by rw [hk]; exact hs))

/-- parameters from Y with a witness have one in V_w -/
def WBv (Y w : M.D) : Prop := Bnd M ψ k k (upd M (fun _ => w) k Y)

def σkw (k a b : Nat) (i : Nat) : Nat :=
  match Nat.decEq i k with
  | isTrue _ => a
  | isFalse _ => b

theorem def_WBv (hl : L0 ψ) (hf : FV (k + 1) ψ) (a b : Nat) : Def M (fun u => WBv M ψ k (u a) (u b)) :=
  def_congr M (fun u => ⟨bnd_agree M ψ k hf k (Nat.le_refl k) _ _ (fun i hi hik => by
      unfold σkw upd
      match Nat.decEq i k with
      | isTrue _ => rfl
      | isFalse h' =>
        have e : i = k + 1 := Nat.le_antisymm hik (Nat.lt_of_le_of_ne hi (fun e => h' e.symm))
        rfl),
    bnd_agree M ψ k hf k (Nat.le_refl k) _ _ (fun i hi hik => by
      unfold σkw upd
      match Nat.decEq i k with
      | isTrue _ => rfl
      | isFalse _ => rfl)⟩)
    (def_ren M (σkw k a b) (def_Bnd M ψ k hl k))

theorem wbv_mono (K : CP.Classical') (hl : L0 ψ) (hf : FV (k + 1) ψ) {Y w w' : M.D} (hw : Ord M w) (hw' : Ord M w')
    (hs : ∀ t, In M t w → In M t w') (h : WBv M ψ k Y w) : WBv M ψ k Y w' :=
  have h1 := bnd_mono M ψ k K hl hf k (Nat.le_refl k) (upd M (fun _ => w) k Y) w'
    (by rw [upd_ne M _ Y (Nat.ne_of_gt (Nat.lt_succ_self k))]; exact hw) hw'
    (by rw [upd_ne M _ Y (Nat.ne_of_gt (Nat.lt_succ_self k))]; exact hs) h
  bnd_agree M ψ k hf k (Nat.le_refl k) _ _ (fun i hi hik => by
    unfold upd
    match Nat.decEq i (k + 1), Nat.decEq i k with
    | isTrue _, isTrue h2 => exact absurd (h2 ▸ ‹i = k + 1›) (Nat.ne_of_lt (Nat.lt_succ_self k))
    | isTrue _, isFalse _ => rfl
    | isFalse _, isTrue _ => rfl
    | isFalse h1, isFalse h2 => exact absurd (Nat.le_antisymm hik (Nat.lt_of_le_of_ne hi (fun e => h2 e.symm))) h1) h1

theorem wbv_ex (K : CP.Classical') (hl : L0 ψ) (hf : FV (k + 1) ψ) (Y : M.D) : ∃ w, Ord M w ∧ WBv M ψ k Y w :=
  match bnd_ex M ψ k K hl hf k (Nat.le_refl k) (upd M (fun _ => M.d0) k Y) with
  | ⟨w, hw, hb⟩ => ⟨w, hw, bnd_agree M ψ k hf k (Nat.le_refl k) _ _ (fun i hi hik => by
      unfold upd
      match Nat.decEq i (k + 1), Nat.decEq i k with
      | isTrue h1, isTrue h2 => exact absurd (h2.symm.trans h1) (Nat.ne_of_lt (Nat.lt_succ_self k))
      | isTrue _, isFalse _ => rfl
      | isFalse _, isTrue _ => rfl
      | isFalse h1, isFalse h2 => exact absurd (Nat.le_antisymm hik (Nat.lt_of_le_of_ne hi (fun e => h2 e.symm))) h1) hb⟩

/-- the meta reading of WBv -/
theorem wbv_meta (hf : FV (k + 1) ψ) {Y w : M.D} (h : WBv M ψ k Y w) (v' : Nat → M.D)
    (hin : ∀ i, i < k → In M (v' i) Y) (hex : ∃ d, Sat M.R ψ (ext v' d)) :
    ∃ d, (∃ yw, Vl M w yw ∧ In M d yw) ∧ Sat M.R ψ (ext v' d) :=
  let v'' := mixk M k v' (upd M (fun _ => w) k Y)
  have e : ∀ d, Sat M.R ψ (ext v' d) ↔ Sat M.R ψ (ext v'' d) :=
    psi_agree M ψ k hf (fun i hi => (mixk_lt M k v' _ hi).symm)
  match bnd_meta M ψ k hf k (Nat.le_refl k) _ h v'' (fun i hi => mixk_ge M k v' _ hi)
      (fun i hi => by
        show In M (mixk M k v' (upd M (fun _ => w) k Y) i) (upd M (fun _ => w) k Y k)
        rw [mixk_lt M k v' _ hi, upd_eq]
        exact hin i hi)
      (match hex with | ⟨d, hd⟩ => ⟨d, (e d).1 hd⟩) with
  | ⟨d, ⟨yw, hyw, hd⟩, hs⟩ => ⟨d, ⟨yw, by
      rw [upd_ne M _ Y (Nat.ne_of_gt (Nat.lt_succ_self k))] at hyw
      exact hyw, hd⟩, (e d).2 hs⟩

end B

end IZ

end Found

#print axioms Found.IZ.bnd_agree
#print axioms Found.IZ.def_WBv
#print axioms Found.IZ.wbv_mono
#print axioms Found.IZ.wbv_ex
#print axioms Found.IZ.wbv_meta
