/-
  lib/acc/AccGateMerge.lean — T46 shared library, P vs NP cell 5' (round 743). **Merging gates with the same set, and
  the n^(4/3) wire bound with no side conditions.** Two MOD_6 count gates on the same input set with 6-bit function
  codes a, b act as one gate with code xc a b (bitwise xor; checked for all 64 * 64 pairs, Fm_xc); the xor of two
  affine codes is affine (aff_xc). Merging gates one by one (merge) gives a circuit with pairwise different sets, at
  most as many wires, the same output, and every non-affine merged gate has the set of some non-affine original gate.
  Hence for every XOR of MOD_6 count gates computing the second count bit there is m with n * n <= n + m * W and, if
  m >= 9, some d >= m - 3 with (m / 3) * d <= W (wires43), W the number of wires: W is of order at least n^(4/3).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccB2Wires43
namespace LibAccGateMerge
set_option autoImplicit false
open LibAccDep2Sep (gsum gsum_congr)
open LibAccSubXor (cntB)
open LibAccSubXorTop (xsF b2f)
open LibAccFacetCount (cntS)
open LibAccMod3Gates (sz)
open LibAccLucasCoef (hb)
open LibAccSubPeriod (Fm affine)
open LibAccOneFacet (exB exB_t exB_f)
open LibAccTopPartners (fnd fnd_spec)
open LibAccB2Wires43 (pairs_bound top_bound)

def allN (p : Nat → Bool) : Nat → Bool
  | 0 => true
  | k + 1 => allN p k && p k

theorem allN_spec (p : Nat → Bool) : ∀ k, allN p k = true → ∀ j, j < k → p j = true
  | 0, _, j, hj => absurd hj (Nat.not_lt_zero j)
  | k + 1, h, j, hj => by
    have h' : (allN p k && p k) = true := h
    cases a : allN p k
    · rw [a] at h'; exact Bool.noConfusion h'
    · rw [a, Bool.true_and] at h'
      cases Nat.lt_or_ge j k with
      | inl l => exact allN_spec p k a j l
      | inr g => rw [Nat.le_antisymm (Nat.le_of_lt_succ hj) g]; exact h'

theorem allN_f (p : Nat → Bool) : ∀ k, allN p k = false → ∃ j, j < k ∧ p j = false
  | 0, h => Bool.noConfusion h
  | k + 1, h => by
    have h' : (allN p k && p k) = false := h
    cases a : allN p k
    · obtain ⟨j, hj, e⟩ := allN_f p k a
      exact ⟨j, Nat.lt_succ_of_lt hj, e⟩
    · rw [a, Bool.true_and] at h'
      exact ⟨k, Nat.lt_succ_self k, h'⟩

theorem beqB : ∀ x y : Bool, (x == y) = true → x = y
  | false, false, _ => rfl
  | true, true, _ => rfl
  | false, true, h => Bool.noConfusion h
  | true, false, h => Bool.noConfusion h

theorem beqB_f : ∀ x y : Bool, (x == y) = false → x ≠ y
  | false, false, h => Bool.noConfusion h
  | true, true, h => Bool.noConfusion h
  | false, true, _ => fun e => Bool.noConfusion e
  | true, false, _ => fun e => Bool.noConfusion e

theorem andT : ∀ x y : Bool, (x && y) = true → x = true ∧ y = true
  | true, true, _ => ⟨rfl, rfl⟩
  | false, _, h => Bool.noConfusion h
  | true, false, h => Bool.noConfusion h

/-- Bitwise xor of two 6-bit gate codes. -/
def xc (a b : Nat) : Nat :=
  cond (xor (hb a 0) (hb b 0)) 1 0 + cond (xor (hb a 1) (hb b 1)) 2 0 + cond (xor (hb a 2) (hb b 2)) 4 0
  + cond (xor (hb a 3) (hb b 3)) 8 0 + cond (xor (hb a 4) (hb b 4)) 16 0 + cond (xor (hb a 5) (hb b 5)) 32 0

def chk (a b : Nat) : Bool :=
  Nat.ble (xc a b + 1) 64 && (allN (fun i => hb (xc a b) i == xor (hb a i) (hb b i)) 6
    && (!(affine a && affine b) || affine (xc a b)))

def allPairs : Bool := allN (fun a => allN (fun b => chk a b) 64) 64

theorem allPairs_ok : allPairs = true := rfl

theorem chk_of (a b : Nat) (ha : a < 64) (hb' : b < 64) : chk a b = true :=
  allN_spec _ 64 (allN_spec _ 64 allPairs_ok a ha) b hb'

theorem xc_lt (a b : Nat) (ha : a < 64) (hb' : b < 64) : xc a b < 64 :=
  Nat.le_of_ble_eq_true (andT _ _ (chk_of a b ha hb')).1

/-- **Merging two codes is xor of the gate functions.** -/
theorem Fm_xc (a b : Nat) (ha : a < 64) (hb' : b < 64) (w : Nat) : Fm (xc a b) w = xor (Fm a w) (Fm b w) := by
  have c := (andT _ _ (andT _ _ (chk_of a b ha hb')).2).1
  exact beqB _ _ (allN_spec _ 6 c (LibMod.md 6 w) (LibMod.md_lt (by decide : 0 < 6) w))

theorem aff_xc (a b : Nat) (ha : a < 64) (hb' : b < 64) (h : affine (xc a b) = false) :
    affine a = false ∨ affine b = false := by
  have c := (andT _ _ (andT _ _ (chk_of a b ha hb')).2).2
  cases x : affine a
  · exact Or.inl rfl
  · cases y : affine b
    · exact Or.inr rfl
    · rw [x, y, h] at c; exact Bool.noConfusion c

theorem cntS_congr (P Q : Nat → Bool) (y : Nat → Bool) : ∀ n, (∀ j, j < n → P j = Q j) →
    cntS P y n = cntS Q y n
  | 0, _ => rfl
  | n + 1, h => by
    show cntS P y n + cond (P n && y n) 1 0 = cntS Q y n + cond (Q n && y n) 1 0
    rw [cntS_congr P Q y n (fun j hj => h j (Nat.lt_succ_of_lt hj)), h n (Nat.lt_succ_self n)]

theorem xsF_congr (F G : Nat → (Nat → Bool) → Bool) (y : Nat → Bool) : ∀ r, (∀ g, g < r → F g y = G g y) →
    xsF F r y = xsF G r y
  | 0, _ => rfl
  | r + 1, h => by
    show xor (xsF F r y) (F r y) = xor (xsF G r y) (G r y)
    rw [xsF_congr F G y r (fun g hg => h g (Nat.lt_succ_of_lt hg)), h r (Nat.lt_succ_self r)]

theorem xor_l : ∀ a b c : Bool, xor (xor a c) b = xor (xor a b) c
  | false, false, false => rfl | false, false, true => rfl | false, true, false => rfl | false, true, true => rfl
  | true, false, false => rfl | true, false, true => rfl | true, true, false => rfl | true, true, true => rfl

theorem xor_r : ∀ a b c : Bool, xor a (xor b c) = xor (xor a b) c
  | false, false, false => rfl | false, false, true => rfl | false, true, false => rfl | false, true, true => rfl
  | true, false, false => rfl | true, false, true => rfl | true, true, false => rfl | true, true, true => rfl

theorem xsF_upd (F G : Nat → (Nat → Bool) → Bool) (y : Nat → Bool) (g1 : Nat) (c : Bool)
    (hne : ∀ g, g ≠ g1 → G g y = F g y) (h1 : G g1 y = xor (F g1 y) c) :
    ∀ r, g1 < r → xsF G r y = xor (xsF F r y) c
  | 0, h => absurd h (Nat.not_lt_zero g1)
  | r + 1, h => by
    show xor (xsF G r y) (G r y) = xor (xor (xsF F r y) (F r y)) c
    cases Nat.lt_or_ge g1 r with
    | inl l =>
      rw [xsF_upd F G y g1 c hne h1 r l, hne r (Nat.ne_of_gt l)]
      exact xor_l _ _ _
    | inr gg =>
      have e : g1 = r := Nat.le_antisymm (Nat.le_of_lt_succ h) gg
      rw [xsF_congr G F y r (fun g hg => hne g (fun eq => Nat.ne_of_lt hg (Eq.trans eq e)))]
      rw [← e, h1]
      exact xor_r _ _ _

def upd {α : Type} (f : Nat → α) (a : Nat) (v : α) : Nat → α := fun g => cond (Nat.beq g a) v (f g)

theorem upd_eq {α : Type} (f : Nat → α) (a : Nat) (v : α) : upd f a v a = v := by
  show cond (Nat.beq a a) v (f a) = v
  rw [LibMod.beq_self]; rfl

theorem upd_ne {α : Type} (f : Nat → α) (a : Nat) (v : α) (g : Nat) (h : g ≠ a) : upd f a v g = f g := by
  show cond (Nat.beq g a) v (f g) = f g
  rw [LibAccMod2Affine.beq_ne h]; rfl

/-- The gate functions of a circuit. -/
def gF (n : Nat) (S : Nat → Nat → Bool) (fm : Nat → Nat) : Nat → (Nat → Bool) → Bool :=
  fun g y => Fm (fm g) (cntS (S g) y n)

def eqS (P Q : Nat → Bool) (n : Nat) : Bool := allN (fun j => P j == Q j) n

theorem eqS_t (P Q : Nat → Bool) (n : Nat) (h : eqS P Q n = true) : ∀ j, j < n → P j = Q j :=
  fun j hj => beqB _ _ (allN_spec _ n h j hj)

theorem eqS_f (P Q : Nat → Bool) (n : Nat) (h : eqS P Q n = false) : ∃ j, j < n ∧ P j ≠ Q j := by
  obtain ⟨j, hj, e⟩ := allN_f _ n h
  exact ⟨j, hj, beqB_f _ _ e⟩

def MergeOK (n r : Nat) (S : Nat → Nat → Bool) (fm : Nat → Nat) (r' : Nat) (S' : Nat → Nat → Bool)
    (fm' : Nat → Nat) : Prop :=
  (∀ y, xsF (gF n S' fm') r' y = xsF (gF n S fm) r y) ∧
  gsum (fun g => sz (S' g) n) r' ≤ gsum (fun g => sz (S g) n) r ∧
  (∀ g g', g < r' → g' < r' → g ≠ g' → ∃ j, j < n ∧ S' g j ≠ S' g' j) ∧
  (∀ g, g < r' → fm' g < 64) ∧
  (∀ g, g < r' → affine (fm' g) = false → ∃ h, h < r ∧ affine (fm h) = false ∧ ∀ j, j < n → S' g j = S h j)

theorem lt_or_eq_of_lt_succ {g r : Nat} (h : g < r + 1) : g < r ∨ g = r := by
  cases Nat.lt_or_ge g r with
  | inl l => exact Or.inl l
  | inr gg => exact Or.inr (Nat.le_antisymm (Nat.le_of_lt_succ h) gg)

/-- **Merging gates with equal sets.** -/
theorem merge (n : Nat) (S : Nat → Nat → Bool) (fm : Nat → Nat) : ∀ r, (∀ g, g < r → fm g < 64) →
    ∃ r' S' fm', MergeOK n r S fm r' S' fm'
  | 0, _ => ⟨0, S, fm, fun _ => rfl, Nat.le_refl _, fun g _ h _ _ => absurd h (Nat.not_lt_zero g),
      fun g h => absurd h (Nat.not_lt_zero g), fun g h _ => absurd h (Nat.not_lt_zero g)⟩
  | r + 1, hf => by
    obtain ⟨r', S', fm', h1, h2, h3, h4, h5⟩ := merge n S fm r (fun g hg => hf g (Nat.lt_succ_of_lt hg))
    have hfr : fm r < 64 := hf r (Nat.lt_succ_self r)
    cases e : exB (fun g => eqS (S' g) (S r) n) r'
    · -- append a new gate
      refine ⟨r' + 1, upd S' r' (S r), upd fm' r' (fm r), ?_, ?_, ?_, ?_, ?_⟩
      · intro y
        show xor (xsF (gF n (upd S' r' (S r)) (upd fm' r' (fm r))) r' y) (gF n (upd S' r' (S r)) (upd fm' r' (fm r)) r' y)
          = xor (xsF (gF n S fm) r y) (gF n S fm r y)
        rw [xsF_congr _ (gF n S' fm') y r' (fun g hg => by
          show Fm (upd fm' r' (fm r) g) (cntS (upd S' r' (S r) g) y n) = Fm (fm' g) (cntS (S' g) y n)
          rw [upd_ne fm' r' (fm r) g (Nat.ne_of_lt hg), upd_ne S' r' (S r) g (Nat.ne_of_lt hg)]), h1 y]
        show xor _ (Fm (upd fm' r' (fm r) r') (cntS (upd S' r' (S r) r') y n)) = _
        rw [upd_eq, upd_eq]; rfl
      · show gsum (fun g => sz (upd S' r' (S r) g) n) r' + sz (upd S' r' (S r) r') n
          ≤ gsum (fun g => sz (S g) n) r + sz (S r) n
        rw [gsum_congr _ (fun g => sz (S' g) n) r' (fun g hg => by
          show sz (upd S' r' (S r) g) n = sz (S' g) n
          rw [upd_ne S' r' (S r) g (Nat.ne_of_lt hg)]), upd_eq]
        exact Nat.add_le_add_right h2 _
      · intro g g' hg hg' hne
        have newold : ∀ a, a < r' → ∃ j, j < n ∧ upd S' r' (S r) a j ≠ upd S' r' (S r) r' j := by
          intro a ha
          obtain ⟨j, hj, d⟩ := eqS_f _ _ n (exB_f _ r' e a ha)
          refine ⟨j, hj, ?_⟩
          rw [upd_ne S' r' (S r) a (Nat.ne_of_lt ha), upd_eq]; exact d
        cases lt_or_eq_of_lt_succ hg with
        | inl l =>
          cases lt_or_eq_of_lt_succ hg' with
          | inl l' =>
            rw [upd_ne S' r' (S r) g (Nat.ne_of_lt l), upd_ne S' r' (S r) g' (Nat.ne_of_lt l')]
            exact h3 g g' l l' hne
          | inr e' => rw [e']; exact newold g l
        | inr eg =>
          cases lt_or_eq_of_lt_succ hg' with
          | inl l' =>
            obtain ⟨j, hj, d⟩ := newold g' l'
            rw [eg]; exact ⟨j, hj, fun q => d q.symm⟩
          | inr e' => exact absurd (Eq.trans eg e'.symm) hne
      · intro g hg
        cases lt_or_eq_of_lt_succ hg with
        | inl l => rw [upd_ne fm' r' (fm r) g (Nat.ne_of_lt l)]; exact h4 g l
        | inr eg => rw [eg, upd_eq]; exact hfr
      · intro g hg ha
        cases lt_or_eq_of_lt_succ hg with
        | inl l =>
          rw [upd_ne fm' r' (fm r) g (Nat.ne_of_lt l)] at ha
          obtain ⟨h, hh, ah, sh⟩ := h5 g l ha
          refine ⟨h, Nat.lt_succ_of_lt hh, ah, fun j hj => ?_⟩
          rw [upd_ne S' r' (S r) g (Nat.ne_of_lt l)]; exact sh j hj
        | inr eg =>
          rw [eg, upd_eq] at ha
          refine ⟨r, Nat.lt_succ_self r, ha, fun j _ => ?_⟩
          rw [eg, upd_eq]
    · -- merge into an existing gate with the same set
      have s := fnd_spec _ r' e
      have hg1 : fnd (fun g => eqS (S' g) (S r) n) r' < r' := s.1
      have hS : ∀ j, j < n → S' (fnd (fun g => eqS (S' g) (S r) n) r') j = S r j := eqS_t _ _ n s.2
      generalize fnd (fun g => eqS (S' g) (S r) n) r' = g1 at hg1 hS
      have hf1 : fm' g1 < 64 := h4 g1 hg1
      refine ⟨r', S', upd fm' g1 (xc (fm' g1) (fm r)), ?_, ?_, h3, ?_, ?_⟩
      · intro y
        rw [xsF_upd (gF n S' fm') (gF n S' (upd fm' g1 (xc (fm' g1) (fm r)))) y g1 (gF n S fm r y)
          (fun g hg => by
            show Fm (upd fm' g1 (xc (fm' g1) (fm r)) g) (cntS (S' g) y n) = Fm (fm' g) (cntS (S' g) y n)
            rw [upd_ne fm' g1 _ g hg])
          (by
            show Fm (upd fm' g1 (xc (fm' g1) (fm r)) g1) (cntS (S' g1) y n)
              = xor (Fm (fm' g1) (cntS (S' g1) y n)) (Fm (fm r) (cntS (S r) y n))
            rw [upd_eq, Fm_xc (fm' g1) (fm r) hf1 hfr, cntS_congr (S' g1) (S r) y n hS])
          r' hg1, h1 y]
        rfl
      · exact Nat.le_trans h2 (Nat.le_add_right _ _)
      · intro g hg
        cases Nat.decEq g g1 with
        | isFalse ne => rw [upd_ne fm' g1 _ g ne]; exact h4 g hg
        | isTrue eq => rw [eq, upd_eq]; exact xc_lt _ _ hf1 hfr
      · intro g hg ha
        cases Nat.decEq g g1 with
        | isFalse ne =>
          rw [upd_ne fm' g1 _ g ne] at ha
          obtain ⟨h, hh, ah, sh⟩ := h5 g hg ha
          exact ⟨h, Nat.lt_succ_of_lt hh, ah, sh⟩
        | isTrue eq =>
          rw [eq, upd_eq] at ha
          rw [eq]
          cases aff_xc _ _ hf1 hfr ha with
          | inl a1 =>
            obtain ⟨h, hh, ah, sh⟩ := h5 g1 hg1 a1
            exact ⟨h, Nat.lt_succ_of_lt hh, ah, sh⟩
          | inr a2 => exact ⟨r, Nat.lt_succ_self r, a2, hS⟩

def mx (v : Nat → Nat) : Nat → Nat
  | 0 => 0
  | r + 1 => cond (Nat.ble (v r) (mx v r)) (mx v r) (v r)

theorem mx_ge (v : Nat → Nat) : ∀ r g, g < r → v g ≤ mx v r
  | 0, g, h => absurd h (Nat.not_lt_zero g)
  | r + 1, g, h => by
    show v g ≤ cond (Nat.ble (v r) (mx v r)) (mx v r) (v r)
    cases e : Nat.ble (v r) (mx v r)
    · have lt : mx v r < v r := by
        cases Nat.lt_or_ge (mx v r) (v r) with
        | inl l => exact l
        | inr gg => rw [Nat.ble_eq_true_of_le gg] at e; exact Bool.noConfusion e
      cases lt_or_eq_of_lt_succ h with
      | inl l => exact Nat.le_of_lt (Nat.lt_of_le_of_lt (mx_ge v r g l) lt)
      | inr eg => rw [eg]; exact Nat.le_refl _
    · cases lt_or_eq_of_lt_succ h with
      | inl l => exact mx_ge v r g l
      | inr eg => rw [eg]; exact Nat.le_of_ble_eq_true e

theorem mx_att (v : Nat → Nat) : ∀ r, 0 < mx v r → ∃ g, g < r ∧ v g = mx v r
  | 0, h => absurd h (Nat.lt_irrefl 0)
  | r + 1, h => by
    cases e : Nat.ble (v r) (mx v r)
    · exact ⟨r, Nat.lt_succ_self r, by
        show v r = cond (Nat.ble (v r) (mx v r)) (mx v r) (v r); rw [e]; rfl⟩
    · have h2 : 0 < cond (Nat.ble (v r) (mx v r)) (mx v r) (v r) := h
      rw [e] at h2
      obtain ⟨g, hg, eg⟩ := mx_att v r h2
      exact ⟨g, Nat.lt_succ_of_lt hg, by
        show v g = cond (Nat.ble (v r) (mx v r)) (mx v r) (v r); rw [e]; exact eg⟩

/-- **The n^(4/3) wire bound, no side conditions.** -/
theorem wires43 (n r : Nat) (S : Nat → Nat → Bool) (fm : Nat → Nat) (hfm : ∀ g, g < r → fm g < 64)
    (hC : ∀ y : Nat → Bool, xsF (gF n S fm) r y = b2f (cntB y n)) :
    ∃ m, n * n ≤ n + m * gsum (fun g => sz (S g) n) r ∧
      (9 ≤ m → ∃ d, m ≤ d + 3 ∧ LibMod.dv 3 m * d ≤ gsum (fun g => sz (S g) n) r) := by
  obtain ⟨r', S', fm', h1, h2, h3, h4, _⟩ := merge n S fm r hfm
  have hC' : ∀ y : Nat → Bool, xsF (fun g y => Fm (fm' g) (cntS (S' g) y n)) r' y = b2f (cntB y n) :=
    fun y => Eq.trans (h1 y) (hC y)
  let v : Nat → Nat := fun g => cond (affine (fm' g)) 0 (sz (S' g) n)
  have hsz : ∀ g, g < r' → affine (fm' g) = false → sz (S' g) n ≤ mx v r' := fun g hg ha => by
    have a := mx_ge v r' g hg
    have b : v g = sz (S' g) n := by show cond (affine (fm' g)) 0 (sz (S' g) n) = _; rw [ha]; rfl
    rw [b] at a; exact a
  refine ⟨mx v r', Nat.le_trans (pairs_bound n r' (mx v r') S' fm' hC' hsz)
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ h2) n), fun h9 => ?_⟩
  obtain ⟨g0, hg0, e0⟩ := mx_att v r' (Nat.lt_of_lt_of_le (by decide : 0 < 9) h9)
  cases a0 : affine (fm' g0)
  · have hm0 : sz (S' g0) n = mx v r' := by
      rw [← e0]; show sz (S' g0) n = cond (affine (fm' g0)) 0 (sz (S' g0) n); rw [a0]; rfl
    obtain ⟨d, hd1, hd2⟩ := top_bound n r' (mx v r') g0 S' fm' hC' h4 hsz h3 hg0 a0 hm0 h9
    exact ⟨d, hd1, Nat.le_trans hd2 h2⟩
  · have z : v g0 = 0 := by show cond (affine (fm' g0)) 0 (sz (S' g0) n) = 0; rw [a0]; rfl
    rw [z] at e0
    rw [← e0] at h9
    exact absurd h9 (by decide)

end LibAccGateMerge

#print axioms LibAccGateMerge.allN
#print axioms LibAccGateMerge.allN_spec
#print axioms LibAccGateMerge.allN_f
#print axioms LibAccGateMerge.beqB
#print axioms LibAccGateMerge.beqB_f
#print axioms LibAccGateMerge.andT
#print axioms LibAccGateMerge.xc
#print axioms LibAccGateMerge.chk
#print axioms LibAccGateMerge.allPairs
#print axioms LibAccGateMerge.allPairs_ok
#print axioms LibAccGateMerge.chk_of
#print axioms LibAccGateMerge.xc_lt
#print axioms LibAccGateMerge.Fm_xc
#print axioms LibAccGateMerge.aff_xc
#print axioms LibAccGateMerge.cntS_congr
#print axioms LibAccGateMerge.xsF_congr
#print axioms LibAccGateMerge.xor_l
#print axioms LibAccGateMerge.xor_r
#print axioms LibAccGateMerge.xsF_upd
#print axioms LibAccGateMerge.upd
#print axioms LibAccGateMerge.upd_eq
#print axioms LibAccGateMerge.upd_ne
#print axioms LibAccGateMerge.gF
#print axioms LibAccGateMerge.eqS
#print axioms LibAccGateMerge.eqS_t
#print axioms LibAccGateMerge.eqS_f
#print axioms LibAccGateMerge.MergeOK
#print axioms LibAccGateMerge.lt_or_eq_of_lt_succ
#print axioms LibAccGateMerge.merge
#print axioms LibAccGateMerge.mx
#print axioms LibAccGateMerge.mx_ge
#print axioms LibAccGateMerge.mx_att
#print axioms LibAccGateMerge.wires43
