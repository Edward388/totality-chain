/-
  Shared tool R5, part 2. found/IZ7 — witness bounds inside a model of ZF:
  for an L0 formula ψ(d, p₀ … p_{k−1}) and a set Y (a level), there is an
  ordinal w such that whenever parameters from Y have a witness, they have
  one in V_w.
  Valuations carry the parameters at 0 … k−1, Y at k and the bound w at
  k+1; Bnd j says "for all choices of the first j parameters in Y …" with
  bounded internal quantifiers (definable for every j, by meta recursion);
  least bounds for one more parameter are collected by replacement and
  their union bounds them all.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.IZ6
import found.Refl2

namespace Found

namespace IZ

open FO FOCT NBGc RF

variable (M : ZM)

/-- update one position of a valuation -/
def upd (v : Nat → M.D) (j : Nat) (s : M.D) (i : Nat) : M.D :=
  match Nat.decEq i j with
  | isTrue _ => s
  | isFalse _ => v i

theorem upd_eq (v : Nat → M.D) (j : Nat) (s : M.D) : upd M v j s j = s := by
  unfold upd
  match Nat.decEq j j with
  | isTrue _ => rfl
  | isFalse h => exact absurd rfl h

theorem upd_ne (v : Nat → M.D) {i j : Nat} (s : M.D) (h : i ≠ j) : upd M v j s i = v i := by
  unfold upd
  match Nat.decEq i j with
  | isTrue h' => exact absurd h' h
  | isFalse _ => rfl

theorem eqc {v w : Nat → M.D} (h : ∀ n, v n = w n) : ∀ n, Ceq M.R (v n) (w n) := fun n => h n ▸ ceq_refl M.R _

theorem def_pw {P : (Nat → M.D) → Prop} (hP : Def M P) {v w : Nat → M.D} (h : ∀ n, v n = w n) (hv : P v) : P w :=
  def_resp M hP (eqc M h) hv

section W

variable (ψ : Fm) (k : Nat)

/-- the bounded statement -/
def Bnd : Nat → (Nat → M.D) → Prop
  | 0, v => (∃ d, Sat M.R ψ (ext v d)) → ∃ d, (∃ yw, Vl M (v (k + 1)) yw ∧ In M d yw) ∧ Sat M.R ψ (ext v d)
  | j + 1, v => ∀ s, In M s (v k) → Bnd j (upd M v j s)

def σu (j : Nat) (i : Nat) : Nat :=
  match Nat.decEq i j with
  | isTrue _ => 0
  | isFalse _ => i + 1

theorem upd_σ (u : Nat → M.D) (j : Nat) : ∀ i, u (σu j i) = upd M (fun n => u (n + 1)) j (u 0) i := fun i => by
  unfold σu upd
  match Nat.decEq i j with
  | isTrue _ => rfl
  | isFalse _ => rfl

theorem def_Bnd (hl : L0 ψ) : (j : Nat) → Def M (Bnd M ψ k j)
  | 0 => def_imp M (def_ex M ⟨ψ, hl, fun _ => Iff.rfl⟩)
      (def_ex M (def_and M (def_congr M (fun _ => Iff.rfl) (def_ex M (def_and M (def_Vl M (k + 3) 0) (def_mem M 1 0))))
        ⟨ψ, hl, fun _ => Iff.rfl⟩))
  | j + 1 =>
    have h1 : Def M (fun u => Bnd M ψ k j (upd M (fun n => u (n + 1)) j (u 0))) :=
      def_congr M (fun u => ⟨def_pw M (def_Bnd hl j) (upd_σ M u j),
        def_pw M (def_Bnd hl j) (fun i => (upd_σ M u j i).symm)⟩) (def_ren M (σu j) (def_Bnd hl j))
    def_congr M (fun _ => Iff.rfl) (def_all M (def_imp M (def_mem M 0 (k + 1)) h1))

/-- the formula only sees positions below k -/
theorem psi_agree (hf : FV (k + 1) ψ) {v v' : Nat → M.D} (h : ∀ i, i < k → v i = v' i) (d : M.D) :
    Sat M.R ψ (ext v d) ↔ Sat M.R ψ (ext v' d) :=
  ⟨sat_agreeU M.R ψ (k + 1) hf (ext_agreeU h d), sat_agreeU M.R ψ (k + 1) hf (ext_agreeU (fun i hi => (h i hi).symm) d)⟩

/-- unfolding Bnd into meta quantifiers -/
theorem bnd_meta (hf : FV (k + 1) ψ) : (j : Nat) → j ≤ k → ∀ v, Bnd M ψ k j v → ∀ v' : Nat → M.D,
    (∀ i, j ≤ i → v' i = v i) → (∀ i, i < j → In M (v' i) (v k)) → (∃ d, Sat M.R ψ (ext v' d)) →
    ∃ d, (∃ yw, Vl M (v (k + 1)) yw ∧ In M d yw) ∧ Sat M.R ψ (ext v' d)
  | 0, _, v, hb, v', hag, _, hex =>
    have e : ∀ d, Sat M.R ψ (ext v d) ↔ Sat M.R ψ (ext v' d) :=
      psi_agree M ψ k hf (fun i _ => (hag i (Nat.zero_le i)).symm)
    match hb (match hex with | ⟨d, h⟩ => ⟨d, (e d).2 h⟩) with
    | ⟨d, hd, hs⟩ => ⟨d, hd, (e d).1 hs⟩
  | j + 1, hj, v, hb, v', hag, hin, hex =>
    have hjk : j < k := Nat.lt_of_succ_le hj
    have hs : In M (v' j) (v k) := hin j (Nat.lt_succ_self j)
    have hb' := hb (v' j) hs
    match bnd_meta hf j (Nat.le_of_lt hjk) (upd M v j (v' j)) hb' v'
        (fun i hi => (Nat.lt_or_ge j i).elim
          (fun hlt => by
            rw [upd_ne M v (v' j) (Nat.ne_of_gt hlt)]
            exact hag i hlt)
          (fun hge => by
            have e : i = j := Nat.le_antisymm hge hi
            rw [e, upd_eq]))
        (fun i hi => by
          rw [upd_ne M v (v' j) (Nat.ne_of_gt hjk)]
          exact hin i (Nat.lt_succ_of_lt hi)) hex with
    | ⟨d, ⟨yw, hyw, hd⟩, hs'⟩ => ⟨d, ⟨yw, by
        rw [upd_ne M v (v' j) (Nat.ne_of_gt (Nat.lt_of_lt_of_le hjk (Nat.le_succ k)))] at hyw
        exact hyw, hd⟩, hs'⟩

/-! ## updates commute -/

theorem upd_upd (v : Nat → M.D) (p : Nat) (a b : M.D) : ∀ i, upd M (upd M v p a) p b i = upd M v p b i := fun i => by
  unfold upd
  match Nat.decEq i p with
  | isTrue _ => rfl
  | isFalse _ => rfl

theorem upd_comm (v : Nat → M.D) {p q : Nat} (h : p ≠ q) (a b : M.D) :
    ∀ i, upd M (upd M v p a) q b i = upd M (upd M v q b) p a i := fun i => by
  unfold upd
  match Nat.decEq i q, Nat.decEq i p with
  | isTrue h1, isTrue h2 => exact absurd (h2.symm.trans h1) h
  | isTrue _, isFalse _ => rfl
  | isFalse _, isTrue _ => rfl
  | isFalse _, isFalse _ => rfl

/-- the position map placing s (at 0) at j and w (at 1) at k+1, parameters shifted by c -/
def ρ2 (j k c : Nat) (a b : Nat) (i : Nat) : Nat :=
  match Nat.decEq i j with
  | isTrue _ => a
  | isFalse _ => match Nat.decEq i (k + 1) with
    | isTrue _ => b
    | isFalse _ => i + c

theorem upd_ρ2 (u : Nat → M.D) (j k c a b : Nat) (hjk : j ≠ k + 1) :
    ∀ i, u (ρ2 j k c a b i) = upd M (upd M (fun n => u (n + c)) j (u a)) (k + 1) (u b) i := fun i => by
  unfold ρ2 upd
  match Nat.decEq i j, Nat.decEq i (k + 1) with
  | isTrue h1, isTrue h2 => exact absurd (h1.symm.trans h2) hjk
  | isTrue _, isFalse _ => rfl
  | isFalse _, isTrue _ => rfl
  | isFalse _, isFalse _ => rfl

theorem def_Bnd2 (hl : L0 ψ) (j c a b : Nat) (hjk : j ≠ k + 1) :
    Def M (fun u => Bnd M ψ k j (upd M (upd M (fun n => u (n + c)) j (u a)) (k + 1) (u b))) :=
  def_congr M (fun u => ⟨def_pw M (def_Bnd M ψ k hl j) (upd_ρ2 M u j k c a b hjk),
    def_pw M (def_Bnd M ψ k hl j) (fun i => (upd_ρ2 M u j k c a b hjk i).symm)⟩)
    (def_ren M (ρ2 j k c a b) (def_Bnd M ψ k hl j))

/-! ## monotonicity and existence of bounds -/

theorem bnd_mono (K : CP.Classical') (hl : L0 ψ) (hf : FV (k + 1) ψ) : (j : Nat) → j ≤ k → ∀ v w',
    Ord M (v (k + 1)) → Ord M w' → (∀ s, In M s (v (k + 1)) → In M s w') →
    Bnd M ψ k j v → Bnd M ψ k j (upd M v (k + 1) w')
  | 0, _, v, w', ho, hw', hs, hb => fun hex =>
    have e : ∀ d, Sat M.R ψ (ext v d) ↔ Sat M.R ψ (ext (upd M v (k + 1) w') d) :=
      psi_agree M ψ k hf (fun i hi => (upd_ne M v w' (Nat.ne_of_lt (Nat.lt_succ_of_lt hi))).symm)
    match hb (match hex with | ⟨d, h⟩ => ⟨d, (e d).2 h⟩) with
    | ⟨d, ⟨yw, hyw, hd⟩, hsd⟩ => match vl_exists M K hw' with
      | ⟨yw', hyw'⟩ => ⟨d, ⟨yw', by rw [upd_eq]; exact hyw', vl_mono' M K hw' ho hyw' hyw hs d hd⟩, (e d).1 hsd⟩
  | j + 1, hj, v, w', ho, hw', hs, hb => fun s hsY =>
    have hjk : j < k := Nat.lt_of_succ_le hj
    have hne : j ≠ k + 1 := Nat.ne_of_lt (Nat.lt_succ_of_lt hjk)
    have hY : In M s (v k) := by
      rw [upd_ne M v w' (Nat.ne_of_lt (Nat.lt_succ_self k))] at hsY
      exact hsY
    have h1 := bnd_mono K hl hf j (Nat.le_of_lt hjk) (upd M v j s) w'
      (by rw [upd_ne M v s (Nat.ne_of_gt (Nat.lt_succ_of_lt hjk))]; exact ho) hw'
      (by rw [upd_ne M v s (Nat.ne_of_gt (Nat.lt_succ_of_lt hjk))]; exact hs) (hb s hY)
    def_pw M (def_Bnd M ψ k hl j) (upd_comm M v hne s w') h1

theorem empty_ord : ∃ e, Ord M e :=
  match inf_ex M with
  | ⟨_, ⟨e, _, hne⟩, _⟩ => ⟨e, fun y _ hy => (hne y hy).elim, fun y hy => (hne y hy).elim⟩

theorem bnd_ex (K : CP.Classical') (hl : L0 ψ) (hf : FV (k + 1) ψ) : (j : Nat) → j ≤ k → ∀ v,
    ∃ w, Ord M w ∧ Bnd M ψ k j (upd M v (k + 1) w)
  | 0, _, v =>
    have e : ∀ w d, Sat M.R ψ (ext v d) ↔ Sat M.R ψ (ext (upd M v (k + 1) w) d) := fun w =>
      psi_agree M ψ k hf (fun i hi => (upd_ne M v w (Nat.ne_of_lt (Nat.lt_succ_of_lt hi))).symm)
    (K.lem (∃ d, Sat M.R ψ (ext v d))).elim
      (fun ⟨d, hd⟩ => match vl_cover M K d with
        | ⟨a, y, ha, hy, hdy⟩ => ⟨a, ha, fun _ => ⟨d, ⟨y, by rw [upd_eq]; exact hy, hdy⟩, (e a d).1 hd⟩⟩)
      (fun hn => match empty_ord M with
        | ⟨e0, he0⟩ => ⟨e0, he0, fun ⟨d, hd⟩ => (hn ⟨d, (e e0 d).2 hd⟩).elim⟩)
  | j + 1, hj, v =>
    have hjk : j < k := Nat.lt_of_succ_le hj
    have hne : j ≠ k + 1 := Nat.ne_of_lt (Nat.lt_succ_of_lt hjk)
    -- the least bound for each s
    let L : (Nat → M.D) → Prop := fun u => Bnd M ψ k j (upd M (upd M (fun n => u (n + 2)) j (u 1)) (k + 1) (u 0))
    have hL : Def M L := def_Bnd2 M ψ k hl j 2 1 0 hne
    have least : ∀ s, ∃ w, Ord M w ∧ L (ext (ext v s) w) ∧ ∀ w', Ord M w' → L (ext (ext v s) w') →
        In M w w' ∨ Ceq M.R w w' := fun s =>
      match bnd_ex K hl hf j (Nat.le_of_lt hjk) (upd M v j s) with
      | ⟨w0, hw0, hb0⟩ => ord_least M K hL (ext v s) ⟨w0, hw0, hb0⟩
    let Θ : (Nat → M.D) → Prop := fun u => Ord M (u 1) ∧
      Bnd M ψ k j (upd M (upd M (fun n => u (n + 2)) j (u 0)) (k + 1) (u 1)) ∧
      ∀ w', Ord M w' → Bnd M ψ k j (upd M (upd M (fun n => u (n + 2)) j (u 0)) (k + 1) w') →
        ∀ t, In M t (u 1) → In M t w'
    have hΘ : Def M Θ := def_and M (def_Ord M 1) (def_and M (def_Bnd2 M ψ k hl j 2 0 1 hne)
      (def_congr M (fun _ => Iff.rfl) (def_all M (def_imp M (def_Ord M 0) (def_imp M (def_Bnd2 M ψ k hl j 3 1 0 hne)
        (def_all M (def_imp M (def_mem M 0 3) (def_mem M 0 1))))))))
    have sub_of : ∀ {w w' : M.D}, Ord M w' → (In M w w' ∨ Ceq M.R w w') → ∀ t, In M t w → In M t w' :=
      fun hw' h t ht => h.elim (fun hm => hw'.1 _ t hm ht) (fun e => (e t).1 ht)
    match repl M hΘ v (v k) (fun _ _ z z' ⟨o1, h1, m1⟩ ⟨o2, h2, m2⟩ =>
        fun t => ⟨fun ht => m1 z' o2 h2 t ht, fun ht => m2 z o1 h1 t ht⟩) with
    | ⟨W, hW⟩ => match union_ex M W with
      | ⟨U, hU⟩ =>
        have hWo : ∀ w, In M w W → Ord M w := fun w hw => match (hW w).1 hw with
          | ⟨_, _, ho, _, _⟩ => ho
        have hUo : Ord M U := ord_union M hWo hU
        ⟨U, hUo, fun s hsY =>
          have hY : In M s (v k) := by
            rw [upd_ne M v U (Nat.ne_of_lt (Nat.lt_succ_self k))] at hsY
            exact hsY
          match least s with
          | ⟨w, hw, hLw, hmin⟩ =>
            have hwW : In M w W := (hW w).2 ⟨s, hY, hw, hLw, fun w' hw' hb' => sub_of hw' (hmin w' hw' hb')⟩
            have hwU : ∀ t, In M t w → In M t U := fun t ht => (hU t).2 ⟨w, hwW, ht⟩
            have h1 := bnd_mono M ψ k K hl hf j (Nat.le_of_lt hjk) (upd M (upd M v j s) (k + 1) w) U
              (by rw [upd_eq]; exact hw) hUo (by rw [upd_eq]; exact hwU) hLw
            def_pw M (def_Bnd M ψ k hl j)
              (fun i => (upd_upd M (upd M v j s) (k + 1) w U i).trans (upd_comm M v hne s U i)) h1⟩

def mixk (k : Nat) (a b : Nat → M.D) (i : Nat) : M.D :=
  match Nat.decLt i k with
  | isTrue _ => a i
  | isFalse _ => b i

theorem mixk_lt (k : Nat) (a b : Nat → M.D) {i : Nat} (h : i < k) : mixk M k a b i = a i := by
  unfold mixk
  match Nat.decLt i k with
  | isTrue _ => rfl
  | isFalse h' => exact absurd h h'

theorem mixk_ge (k : Nat) (a b : Nat → M.D) {i : Nat} (h : k ≤ i) : mixk M k a b i = b i := by
  unfold mixk
  match Nat.decLt i k with
  | isTrue h' => exact absurd h' (Nat.not_lt_of_le h)
  | isFalse _ => rfl

/-- witness bounds -/
theorem witness_bound (K : CP.Classical') (hl : L0 ψ) (hf : FV (k + 1) ψ) (Y : M.D) :
    ∃ w, Ord M w ∧ ∀ v' : Nat → M.D, (∀ i, i < k → In M (v' i) Y) → (∃ d, Sat M.R ψ (ext v' d)) →
      ∃ d, (∃ yw, Vl M w yw ∧ In M d yw) ∧ Sat M.R ψ (ext v' d) :=
  let v0 : Nat → M.D := upd M (fun _ => M.d0) k Y
  match bnd_ex M ψ k K hl hf k (Nat.le_refl k) v0 with
  | ⟨w, hw, hb⟩ => ⟨w, hw, fun v' hin hex =>
    let v'' := mixk M k v' (upd M v0 (k + 1) w)
    have e : ∀ d, Sat M.R ψ (ext v' d) ↔ Sat M.R ψ (ext v'' d) :=
      psi_agree M ψ k hf (fun i hi => (mixk_lt M k v' _ hi).symm)
    match bnd_meta M ψ k hf k (Nat.le_refl k) _ hb v'' (fun i hi => mixk_ge M k v' _ hi)
        (fun i hi => by
          show In M (mixk M k v' (upd M (upd M (fun _ => M.d0) k Y) (k + 1) w) i)
            (upd M (upd M (fun _ => M.d0) k Y) (k + 1) w k)
          rw [mixk_lt M k v' _ hi, upd_ne M _ w (Nat.ne_of_lt (Nat.lt_succ_self k)), upd_eq]
          exact hin i hi)
        (match hex with | ⟨d, h⟩ => ⟨d, (e d).1 h⟩) with
    | ⟨d, ⟨yw, hyw, hd⟩, hs⟩ => ⟨d, ⟨yw, by rw [upd_eq] at hyw; exact hyw, hd⟩, (e d).2 hs⟩⟩

end W

end IZ

end Found

#print axioms Found.IZ.upd_eq
#print axioms Found.IZ.upd_ne
#print axioms Found.IZ.def_Bnd
#print axioms Found.IZ.bnd_meta
#print axioms Found.IZ.bnd_mono
#print axioms Found.IZ.bnd_ex
#print axioms Found.IZ.witness_bound
#print axioms Found.IZ.eqc
#print axioms Found.IZ.def_pw
#print axioms Found.IZ.upd_σ
#print axioms Found.IZ.psi_agree
#print axioms Found.IZ.upd_upd
#print axioms Found.IZ.upd_comm
#print axioms Found.IZ.upd_ρ2
#print axioms Found.IZ.def_Bnd2
#print axioms Found.IZ.empty_ord
#print axioms Found.IZ.mixk_lt
#print axioms Found.IZ.mixk_ge
