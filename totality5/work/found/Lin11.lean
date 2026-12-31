/-
  T190 (Lindström), part 11. found/Lin11 — Lindström's theorem: every
  sentence of an abstract logic extending first-order logic (closed under
  ¬, ∧, relativization and renaming, invariant under isomorphism, with
  compactness and the downward Löwenheim–Skolem property) is equivalent on
  normal structures to a first-order sentence.
  If not, for every n there are n-equivalent A ⊨ s and B ⊭ s; the combined
  structures C_n satisfy "s on the A-part, ¬s on the B-part, θ_τ, Ch k
  (k ≤ n)"; by compactness some model has a constant with predecessors of
  every length; the levels below it form a predecessor-closed set, which is
  added as a fresh symbol; by Löwenheim–Skolem there is a countable model,
  where the codes give a back-and-forth system, so the two parts are
  isomorphic — but s holds on one and fails on the other.

  Lean 4 core only, hand-written proofs, no axioms (classical logic only as
  the parameter K).
-/
import found.Lin10

namespace Found

namespace Lind

open FO FOCT NBGc

section M

variable (K : CP.Classical') (L : ALogic)

def foS (φ : Fm) : L.Sen :=
  K.ch (fun t => (∀ p, p ∈ L.voc t → p ∈ symsF φ) ∧ ∀ {A : Type} (R : Nat → List A → Prop) (v : Nat → A),
    FV 0 φ → (L.sat R t ↔ Sat R φ v)) (L.fo φ)

theorem foS_spec (φ : Fm) {A : Type} (R : Nat → List A → Prop) (v : Nat → A) (h : FV 0 φ) :
    L.sat R (foS K L φ) ↔ Sat R φ v :=
  (K.ch_spec (fun t => (∀ p, p ∈ L.voc t → p ∈ symsF φ) ∧ ∀ {A : Type} (R : Nat → List A → Prop) (v : Nat → A),
    FV 0 φ → (L.sat R t ↔ Sat R φ v)) (L.fo φ)).2 R v h

def negS (s : L.Sen) : L.Sen :=
  K.ch (fun t => (∀ p, p ∈ L.voc t → p ∈ L.voc s) ∧ ∀ {A : Type} (R : Nat → List A → Prop), L.sat R t ↔ ¬ L.sat R s) (L.neg s)

theorem negS_spec (s : L.Sen) {A : Type} (R : Nat → List A → Prop) : L.sat R (negS K L s) ↔ ¬ L.sat R s :=
  (K.ch_spec (fun t => (∀ p, p ∈ L.voc t → p ∈ L.voc s) ∧ ∀ {A : Type} (R : Nat → List A → Prop),
    L.sat R t ↔ ¬ L.sat R s) (L.neg s)).2 R

def conjS (s t : L.Sen) : L.Sen :=
  K.ch (fun u => (∀ p, p ∈ L.voc u → p ∈ L.voc s ∨ p ∈ L.voc t) ∧ ∀ {A : Type} (R : Nat → List A → Prop),
    L.sat R u ↔ L.sat R s ∧ L.sat R t) (L.conj s t)

theorem conjS_spec (s t : L.Sen) {A : Type} (R : Nat → List A → Prop) : L.sat R (conjS K L s t) ↔ L.sat R s ∧ L.sat R t :=
  (K.ch_spec (fun u => (∀ p, p ∈ L.voc u → p ∈ L.voc s ∨ p ∈ L.voc t) ∧ ∀ {A : Type} (R : Nat → List A → Prop),
    L.sat R u ↔ L.sat R s ∧ L.sat R t) (L.conj s t)).2 R

def relS (s : L.Sen) (P : Nat) : L.Sen :=
  K.ch (fun t => (∀ p, p ∈ L.voc t → p ∈ L.voc s ∨ p = (P, 1)) ∧ ∀ {A : Type} (R : Nat → List A → Prop),
    (∃ a, R P [a]) → (L.sat R t ↔ L.sat (Rsub R P) s)) (L.rel s P)

theorem relS_spec (s : L.Sen) (P : Nat) {A : Type} (R : Nat → List A → Prop) (h : ∃ a, R P [a]) :
    L.sat R (relS K L s P) ↔ L.sat (Rsub R P) s :=
  (K.ch_spec (fun t => (∀ p, p ∈ L.voc t → p ∈ L.voc s ∨ p = (P, 1)) ∧ ∀ {A : Type} (R : Nat → List A → Prop),
    (∃ a, R P [a]) → (L.sat R t ↔ L.sat (Rsub R P) s)) (L.rel s P)).2 R h

def renS (s : L.Sen) (σ : Nat → Nat) : L.Sen :=
  K.ch (fun t => (∀ p, p ∈ L.voc t → ∃ q, q ∈ L.voc s ∧ p = (σ q.1, q.2)) ∧ ∀ {A : Type} (R : Nat → List A → Prop),
    L.sat R t ↔ L.sat (fun r l => R (σ r) l) s) (L.ren s σ)

theorem renS_spec (s : L.Sen) (σ : Nat → Nat) {A : Type} (R : Nat → List A → Prop) :
    L.sat R (renS K L s σ) ↔ L.sat (fun r l => R (σ r) l) s :=
  (K.ch_spec (fun t => (∀ p, p ∈ L.voc t → ∃ q, q ∈ L.voc s ∧ p = (σ q.1, q.2)) ∧ ∀ {A : Type} (R : Nat → List A → Prop),
    L.sat R t ↔ L.sat (fun r l => R (σ r) l) s) (L.ren s σ)).2 R

variable (s : L.Sen)

def tauS : List (Nat × Nat) := (0, 2) :: L.voc s
def sAS : L.Sen := relS K L (renS K L s cA) 1
def sBS : L.Sen := relS K L (renS K L (negS K L s) cB) 2
def psiS : L.Sen := conjS K L (conjS K L (sAS K L s) (sBS K L s)) (foS K L (theta (tauS L s)))
def ChS (k : Nat) : L.Sen := foS K L (Ch k)

def sumF : List (Nat × Nat) → Nat
  | [] => 0
  | p :: l => p.1 + sumF l

theorem lt_sumF : (l : List (Nat × Nat)) → ∀ p, p ∈ l → p.1 < sumF l + 13
  | [], _, h => nomatch h
  | q :: l, p, h => by
    cases h with
    | head => exact Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.zero_lt_succ 12)) (Nat.add_le_add_right (Nat.le_add_right _ _) 13)
    | tail _ h' => exact Nat.lt_of_lt_of_le (lt_sumF l p h') (Nat.add_le_add_right (Nat.le_add_left _ _) 13)

theorem ne_big (x k : Nat) (hk : k < 13) : k = x + 13 → False := fun e =>
  Nat.lt_irrefl k (Nat.lt_of_lt_of_le hk (by rw [e]; exact Nat.le_add_left 13 x))

/-- the combined structure satisfies ψ and the chain sentences up to n -/
theorem cn_sat {A B : Type} (RA : Nat → List A → Prop) (RB : Nat → List B → Prop) (n : Nat) (v : Nat → A) (w : Nat → B)
    (hA : Normal RA) (hB : Normal RB) (hE : EQ RA RB (tauS L s) n 0 v w) (hs : L.sat RA s) (hns : L.sat RB s → False) :
    L.sat (Rc RA RB (tauS L s) n v w) (psiS K L s) ∧
      ∀ k, k ≤ n → L.sat (Rc RA RB (tauS L s) n v w) (ChS K L k) := by
  let R := Rc RA RB (tauS L s) n v w
  let ρ : Nat → CU A B := fun _ => CU.lv 0
  refine ⟨(conjS_spec K L _ _ R).2 ⟨(conjS_spec K L _ _ R).2 ⟨?_, ?_⟩, ?_⟩, fun k hk => ?_⟩
  · refine (relS_spec K L _ 1 R ⟨CU.a (v 0), v 0, rfl⟩).2 ((renS_spec K L s cA _).2 ?_)
    exact L.iso s RA _ (isoA RA RB (tauS L s) n v w) hs
  · refine (relS_spec K L _ 2 R ⟨CU.b (w 0), w 0, rfl⟩).2 ((renS_spec K L _ cB _).2 ((negS_spec K L s _).2 ?_))
    exact fun h => hns (L.iso s _ RB (isoB RA RB (tauS L s) n v w).symm' h)
  · exact (foS_spec K L _ R ρ (fv_theta _)).2 (sTheta RA RB (tauS L s) n v w hA hB (.head _) hE ρ)
  · exact (foS_spec K L _ R ρ (fv_Ch k)).2 (sCh RA RB (tauS L s) n v w k hk ρ)

/-- bounding the chain sentences in a finite list -/
theorem bound (T : L.Sen → Prop) (hT : ∀ t, T t ↔ t = psiS K L s ∨ ∃ k, t = ChS K L k) :
    (Ls : List L.Sen) → (∀ t, t ∈ Ls → T t) → ∃ N, ∀ t, t ∈ Ls → t = psiS K L s ∨ ∃ k, k ≤ N ∧ t = ChS K L k
  | [], _ => ⟨0, fun _ m => nomatch m⟩
  | t :: Ls, h => match bound T hT Ls (fun x m => h x (.tail _ m)) with
    | ⟨N, hN⟩ => ((hT t).1 (h t (.head _))).elim
        (fun e => ⟨N, fun x m => by
          cases m with
          | head => exact .inl e
          | tail _ m' => exact hN x m'⟩)
        (fun ⟨k, e⟩ => ⟨N + k, fun x m => by
          cases m with
          | head => exact .inr ⟨k, Nat.le_add_left k N, e⟩
          | tail _ m' => exact (hN x m').elim .inl (fun ⟨j, hj, ej⟩ => .inr ⟨j, Nat.le_trans hj (Nat.le_add_right N k), ej⟩)⟩)

include K in
/-- no n-equivalence bound gives a contradiction -/
theorem no_bound (hcex : ∀ n, ∃ (A B : Type) (RA : Nat → List A → Prop) (RB : Nat → List B → Prop) (v : Nat → A)
    (w : Nat → B), Normal RA ∧ Normal RB ∧ EQ RA RB (tauS L s) n 0 v w ∧ L.sat RA s ∧ (L.sat RB s → False)) : False := by
  let τ := tauS L s
  let ψ := psiS K L s
  let T : L.Sen → Prop := fun t => t = ψ ∨ ∃ k, t = ChS K L k
  -- compactness
  have fin : ∀ Ls : List L.Sen, (∀ t, t ∈ Ls → T t) →
      ∃ (A : Type) (R : Nat → List A → Prop), Normal R ∧ Nonempty A ∧ ∀ t, t ∈ Ls → L.sat R t := fun Ls hLs =>
    match bound K L s T (fun _ => Iff.rfl) Ls hLs with
    | ⟨N, hN⟩ => match hcex N with
      | ⟨A, B, RA, RB, v, w, hA, hB, hE, hs, hns⟩ =>
        have c := cn_sat K L s RA RB N v w hA hB hE hs hns
        ⟨CU A B, Rc RA RB τ N v w, rc_normal RA RB τ N v w, ⟨CU.lv 0⟩, fun t ht => (hN t ht).elim
          (fun e => by rw [e]; exact c.1) (fun ⟨k, hk, e⟩ => by rw [e]; exact c.2 k hk)⟩
  match L.compact T fin with
  | ⟨C0, R0, hN0, ⟨c'⟩, hall⟩ =>
  let ρ0 : Nat → C0 := fun _ => c'
  have hψ0 := hall ψ (.inl rfl)
  have hθ0 : Sat R0 (theta τ) ρ0 :=
    (foS_spec K L _ R0 ρ0 (fv_theta τ)).1 ((conjS_spec K L _ _ R0).1 hψ0).2
  have hCh : ∀ k, Sat R0 (Ch k) ρ0 := fun k => (foS_spec K L _ R0 ρ0 (fv_Ch k)).1 (hall _ (.inr ⟨k, rfl⟩))
  have t8 := getT R0 τ ρ0 hθ0 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
  have t9 := getT R0 τ ρ0 hθ0 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
  have agr : ∀ k (ρ ρ' : Nat → C0) (u : C0), Sat R0 (chainF k) (ext ρ u) → Sat R0 (chainF k) (ext ρ' u) :=
    fun k ρ ρ' u h => (sat_agree R0 (chainF k) 1 (fv_chain k) (v := ext ρ u) (w := ext ρ' u) (fun n hn => match n, hn with
      | 0, _ => rfl
      | _ + 1, hn => (Nat.not_succ_le_zero _ (Nat.le_of_succ_le_succ hn)).elim)).1 h
  -- the levels with predecessors of every length
  let Dp : C0 → Prop := fun u => R0 3 [u] ∧ ∀ k, Sat R0 (chainF k) (ext ρ0 u)
  have c0D : ∃ c, Dp c := match hCh 0 with
    | ⟨c, hc8, hc3, _⟩ => ⟨c, hc3, fun k => match hCh k with
      | ⟨ck, hk8, _, hk⟩ =>
        have e : ck = c := (hN0 ck c).1 (t9 ck c ⟨hk8, hc8⟩)
        by rw [← e]; exact agr k _ _ ck hk⟩
  have predD : ∀ u, Dp u → ∃ u1, Dp u1 ∧ R0 4 [u1, u] := fun u ⟨_, hu⟩ =>
    match hu 1 with
    | ⟨u1, h41, h31, _⟩ => ⟨u1, ⟨h31, fun k => match hu (k + 1) with
        | ⟨u2, h42, _, hk⟩ =>
          have e : u2 = u1 := (hN0 u2 u1).1 (t8 u u2 u1 ⟨h42, h41⟩)
          by rw [← e]; exact agr k _ _ u2 hk⟩, h41⟩
  -- a fresh symbol for these levels
  let dS := sumF (L.voc ψ) + 13
  let R1 : Nat → List C0 → Prop := fun r l => (r = dS ∧ ∃ u, l = [u] ∧ Dp u) ∨ ((r = dS → False) ∧ R0 r l)
  have n0 : (0 = dS → False) := ne_big _ 0 (by exact Nat.zero_lt_succ 12)
  have n3 : (3 = dS → False) := ne_big _ 3 (Nat.lt_succ_of_le (Nat.le_of_ble_eq_true rfl))
  have n4 : (4 = dS → False) := ne_big _ 4 (Nat.lt_succ_of_le (Nat.le_of_ble_eq_true rfl))
  have hN1 : Normal R1 := fun x y => ⟨fun h => h.elim (fun ⟨e, _⟩ => (n0 e).elim) (fun ⟨_, h⟩ => (hN0 x y).1 h),
    fun e => .inr ⟨n0, (hN0 x y).2 e⟩⟩
  have agree1 : Agree (L.voc ψ) R0 R1 := fun r l hr =>
    have ne : r = dS → False := fun e => Nat.lt_irrefl r (Nat.lt_of_lt_of_le (lt_sumF _ _ hr) (by rw [e]; exact Nat.le_refl _))
    ⟨fun h => .inr ⟨ne, h⟩, fun h => h.elim (fun ⟨e, _⟩ => (ne e).elim) (fun ⟨_, h⟩ => h)⟩
  have hψ1 : L.sat R1 ψ := (L.dep ψ R0 R1 agree1).1 hψ0
  have hD1 : Sat R1 (thetaD dS) ρ0 := by
    match c0D with
    | ⟨c, hc⟩ =>
    refine ⟨⟨c, .inl ⟨rfl, c, rfl, hc⟩⟩, fun u hu => ?_⟩
    have hDu : Dp u := hu.elim (fun ⟨_, u', e, h⟩ => by
        have e' : u = u' := inj1 e
        rw [e']; exact h) (fun ⟨ne, _⟩ => (ne rfl).elim)
    match predD u hDu with
    | ⟨u1, hD1, h4⟩ => exact ⟨.inr ⟨n3, hDu.1⟩, u1, .inl ⟨rfl, u1, rfl, hD1⟩, .inr ⟨n4, h4⟩⟩
  let ψ' := conjS K L ψ (foS K L (thetaD dS))
  have hψ'1 : L.sat R1 ψ' := (conjS_spec K L _ _ R1).2 ⟨hψ1, (foS_spec K L _ R1 ρ0 (fv_thetaD dS)).2 hD1⟩
  -- Löwenheim–Skolem
  match L.ls ψ' R1 hN1 ⟨c'⟩ hψ'1 with
  | ⟨C2, R2, hN2, ⟨c2⟩, hc2, hψ'2⟩ =>
  let ρ2 : Nat → C2 := fun _ => c2
  have hs2 := (conjS_spec K L _ _ R2).1 hψ'2
  have hD2 : Sat R2 (thetaD dS) ρ2 := (foS_spec K L _ R2 ρ2 (fv_thetaD dS)).1 hs2.2
  have hψ2 := (conjS_spec K L _ _ R2).1 hs2.1
  have hAB := (conjS_spec K L _ _ R2).1 hψ2.1
  have hθ2 : Sat R2 (theta τ) ρ2 := (foS_spec K L _ R2 ρ2 (fv_theta τ)).1 hψ2.2
  have na := getT R2 τ ρ2 hθ2 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
  have nb := getT R2 τ ρ2 hθ2 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))
  match na, nb with
  | ⟨a0, ha0⟩, ⟨b0, hb0⟩ =>
  have sA2 : L.sat (fun r l => Rsub R2 1 (cA r) l) s :=
    (renS_spec K L s cA _).1 ((relS_spec K L _ 1 R2 ⟨a0, ha0⟩).1 hAB.1)
  have sB2 : L.sat (fun r l => Rsub R2 2 (cB r) l) s → False :=
    (negS_spec K L s _).1 ((renS_spec K L _ cB _).1 ((relS_spec K L _ 2 R2 ⟨b0, hb0⟩).1 hAB.2))
  have iso := partsIso R2 τ dS ρ2 K hN2 hθ2 hD2 hc2 ⟨a0, ha0⟩ ⟨b0, hb0⟩
  have agA : Agree (L.voc s) (fun r l => Rsub R2 1 (cA r) l) (RA2 R2 τ) := fun _ _ hr =>
    ⟨fun h => ⟨.tail _ hr, h⟩, fun h => h.2⟩
  have agB : Agree (L.voc s) (RB2 R2 τ) (fun r l => Rsub R2 2 (cB r) l) := fun _ _ _ =>
    ⟨fun h => h.2, fun h => ⟨.tail _ (by assumption), h⟩⟩
  exact sB2 ((L.dep s _ _ agB).1 (L.iso s _ _ iso ((L.dep s _ _ agA).1 sA2)))

include K in
/-- Lindström's theorem -/
theorem lindstrom : ∃ φ : Fm, ∀ (A : Type) (RA : Nat → List A → Prop) (v : Nat → A), Normal RA →
    (L.sat RA s ↔ Sat RA φ v) := by
  refine (K.lem (∃ n, ∀ (A B : Type) (RA : Nat → List A → Prop) (RB : Nat → List B → Prop) (v : Nat → A) (w : Nat → B),
      Normal RA → Normal RB → EQ RA RB (tauS L s) n 0 v w → L.sat RA s → L.sat RB s)).elim (fun ⟨n, hn⟩ => ?_)
    (fun hno => (no_bound K L s (fun n => ?_)).elim)
  · match closed_defN K (tauS L s) n (fun A RA => L.sat RA s) hn with
    | ⟨φs, _, hφ⟩ => exact ⟨disjL φs, hφ⟩
  · -- push the negation inside
    refine (K.lem _).elim (fun h => h) (fun hne => (hno ⟨n, fun A B RA RB v w hA hB hE hs => ?_⟩).elim)
    exact (K.lem (L.sat RB s)).elim (fun h => h) (fun h => (hne ⟨A, B, RA, RB, v, w, hA, hB, hE, hs, h⟩).elim)

end M

end Lind

end Found

#print axioms Found.Lind.foS_spec
#print axioms Found.Lind.relS_spec
#print axioms Found.Lind.lt_sumF
#print axioms Found.Lind.cn_sat
#print axioms Found.Lind.bound
#print axioms Found.Lind.no_bound
#print axioms Found.Lind.lindstrom
#print axioms Found.Lind.negS_spec
#print axioms Found.Lind.conjS_spec
#print axioms Found.Lind.renS_spec
#print axioms Found.Lind.ne_big
