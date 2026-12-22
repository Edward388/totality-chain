import lib.acc.AccTriple
/-
  lib/acc/AccBlocks.lean — T46 shared library, P vs NP cell 5' (round 310, wall W50 attacks (b') and (b'')). General
  block restriction for mixed depth-2 MOD_6 formulas (AccTriple model). Selected inputs D and block map β: the
  restriction sets x_j = y_{β j} for j ∈ D and x_j = 0 otherwise. fibN a n k = Σ_{j<n, j∈D, βj=k} a_j. swB: the gate
  counts become Σ_k fibN(ind S) k · y_k. If every MOD_3 / MOD_6 gate set meets every block in a multiple of 3 (okB)
  and every block size is ≡ c mod 5 with c ∈ {1,2,3,4} (sz), the restricted formula is a MOD_6 ∘ MOD_2 formula on m
  bits computing MOD_5 (restrictB), and blocks_lb: C(m, b + i) ≤ (s + 1)^2 + 1.
    embB, fibN, sw_zero, sw_bump, swB, md3_sw, sw_dv3, md5_sw, md5_c, gkB, okB, trB, gate_trB, gs_trB, one_trB,
    restrictB, blocks_lb
  Lean 4 core only, proofs by hand, no axioms.
-/
namespace LibAccBlocks
open LibMod
open LibAccMod2Affine (sw)
open LibAccFormTab (ind gsum Computes5 sw_scale sw_lin ch5 len_map mod6_mod2_lb)
open LibAccTriple (gv gsM vM ComputesM sw_acongr md2_sw gv2 gv3 gv6 md2_ind)

def embB (D : Nat → Bool) (β : Nat → Nat) (y : Nat → Bool) (j : Nat) : Bool := D j && y (β j)

def fibN (D : Nat → Bool) (β : Nat → Nat) (a : Nat → Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, k => fibN D β a n k + cond (D n && Nat.beq (β n) k) (a n) 0

theorem sw_zero (y : Nat → Bool) : ∀ m, sw (fun _ => 0) y m = 0
  | 0 => rfl
  | m + 1 => by show sw _ y m + cond (y m) 0 0 = 0; rw [sw_zero y m]; cases y m <;> rfl

theorem sw_bump (c p : Nat) (y : Nat → Bool) : ∀ m, p < m → sw (fun k => cond (Nat.beq p k) c 0) y m = cond (y p) c 0
  | 0, h => absurd h (Nat.not_lt_zero p)
  | m + 1, h => by
    show sw (fun k => cond (Nat.beq p k) c 0) y m + cond (y m) (cond (Nat.beq p m) c 0) 0 = cond (y p) c 0
    match Nat.lt_or_ge p m with
    | .inl hl =>
      rw [sw_bump c p y m hl]
      have ne : Nat.beq p m = false := LibAccMod2Affine.beq_ne (Nat.ne_of_lt hl)
      rw [ne]; cases y m <;> cases y p <;> rfl
    | .inr hg =>
      have e : p = m := Nat.le_antisymm (Nat.le_of_lt_succ h) hg
      subst e
      have z : sw (fun k => cond (Nat.beq p k) c 0) y p = 0 := by
        rw [sw_acongr (fun k => cond (Nat.beq p k) c 0) (fun _ => 0) y p (fun k hk => by
          rw [LibAccMod2Affine.beq_ne (Nat.ne_of_gt hk)]; rfl), sw_zero]
      rw [z, beq_self]
      cases y p <;> exact Nat.zero_add _

theorem swB (D : Nat → Bool) (β : Nat → Nat) (a : Nat → Nat) (y : Nat → Bool) (m : Nat) :
    ∀ n, (∀ j, j < n → D j = true → β j < m) → sw a (embB D β y) n = sw (fibN D β a n) y m
  | 0, _ => (sw_zero y m).symm
  | n + 1, h => by
    show sw a (embB D β y) n + cond (D n && y (β n)) (a n) 0
      = sw (fun k => fibN D β a n k + cond (D n && Nat.beq (β n) k) (a n) 0) y m
    rw [sw_lin, swB D β a y m n (fun j hj => h j (Nat.lt_succ_of_lt hj))]
    cases hd : D n
    · show sw (fibN D β a n) y m + 0 = sw (fibN D β a n) y m + sw (fun _ => 0) y m
      rw [sw_zero]
    · show _ + cond (y (β n)) (a n) 0 = _ + sw (fun k => cond (Nat.beq (β n) k) (a n) 0) y m
      rw [sw_bump (a n) (β n) y m (h n (Nat.lt_succ_self n) hd)]

theorem md3_sw (c : Nat → Nat) (y : Nat → Bool) : ∀ m, (∀ k, k < m → md 3 (c k) = 0) → md 3 (sw c y m) = 0
  | 0, _ => rfl
  | m + 1, h => by
    show md 3 (sw c y m + cond (y m) (c m) 0) = 0
    rw [md_add (by decide : 0 < 3), md3_sw c y m (fun k hk => h k (Nat.lt_succ_of_lt hk))]
    cases y m
    · rfl
    · show md 3 (0 + md 3 (c m)) = 0
      rw [h m (Nat.lt_succ_self m)]; rfl

theorem sw_dv3 (c : Nat → Nat) (y : Nat → Bool) (m : Nat) (h : ∀ k, k < m → md 3 (c k) = 0) :
    sw c y m = 3 * sw (fun k => dv 3 (c k)) y m := by
  rw [← sw_scale]
  exact sw_acongr c (fun k => 3 * dv 3 (c k)) y m (fun k hk => by
    have e := spec 3 (c k)
    rw [h k hk, Nat.add_zero] at e
    exact e)

theorem md5_sw (f : Nat → Nat) (c : Nat) (y : Nat → Bool) : ∀ m, (∀ k, k < m → md 5 (f k) = c) →
    md 5 (sw f y m) = md 5 (c * sw (fun _ => 1) y m)
  | 0, _ => by show md 5 0 = md 5 (c * 0); rw [Nat.mul_zero]
  | m + 1, h => by
    show md 5 (sw f y m + cond (y m) (f m) 0) = md 5 (c * (sw (fun _ => 1) y m + cond (y m) 1 0))
    rw [md_add (by decide : 0 < 5), md5_sw f c y m (fun k hk => h k (Nat.lt_succ_of_lt hk)), ← md_add (by decide : 0 < 5)]
    cases y m
    · rfl
    · show md 5 (c * sw (fun _ => 1) y m + f m) = md 5 (c * (sw (fun _ => 1) y m + 1))
      rw [← md_add_r (by decide : 0 < 5) (c * sw (fun _ => 1) y m) (f m), h m (Nat.lt_succ_self m),
        show c * (sw (fun _ => 1) y m + 1) = c * sw (fun _ => 1) y m + c by lib_nat]

theorem md5_c (c L : Nat) (hc1 : 0 < c) (hc2 : c < 5) : Nat.beq (md 5 (c * L)) 0 = Nat.beq (md 5 L) 0 := by
  rw [md_mul (by decide : 0 < 5), md_of_lt (by decide : 0 < 5) hc2]
  have hl := md_lt (by decide : 0 < 5) L
  generalize md 5 L = r at hl
  match c, hc1, hc2, r, hl with
  | 1, _, _, 0, _ => rfl
  | 1, _, _, 1, _ => rfl
  | 1, _, _, 2, _ => rfl
  | 1, _, _, 3, _ => rfl
  | 1, _, _, 4, _ => rfl
  | 2, _, _, 0, _ => rfl
  | 2, _, _, 1, _ => rfl
  | 2, _, _, 2, _ => rfl
  | 2, _, _, 3, _ => rfl
  | 2, _, _, 4, _ => rfl
  | 3, _, _, 0, _ => rfl
  | 3, _, _, 1, _ => rfl
  | 3, _, _, 2, _ => rfl
  | 3, _, _, 3, _ => rfl
  | 3, _, _, 4, _ => rfl
  | 4, _, _, 0, _ => rfl
  | 4, _, _, 1, _ => rfl
  | 4, _, _, 2, _ => rfl
  | 4, _, _, 3, _ => rfl
  | 4, _, _, 4, _ => rfl
  | 0, h1, _, _, _ => exact absurd h1 (Nat.lt_irrefl 0)
  | k + 5, _, h2, _, _ => exact absurd h2 (fun e => Nat.not_lt_zero k (Nat.lt_of_add_lt_add_right (show k + 5 < 0 + 5 from e)))
  | _ + 1, _, _, k + 5, hk => exact absurd hk (fun e => Nat.not_lt_zero k (Nat.lt_of_add_lt_add_right (show k + 5 < 0 + 5 from e)))

/-- allowed gates: MOD_2 anything; MOD_3 / MOD_6 gate sets meet every block in a multiple of 3. -/
def gkB (D : Nat → Bool) (β : Nat → Nat) (n m k : Nat) (S : Nat → Bool) : Prop :=
  k = 2 ∨ ((k = 3 ∨ k = 6) ∧ ∀ j, j < m → md 3 (fibN D β (ind S) n j) = 0)

def okB (D : Nat → Bool) (β : Nat → Nat) (n m : Nat) : List (Prod Nat (Prod Nat (Nat → Bool))) → Prop
  | [] => True
  | g :: Gs => gkB D β n m g.2.1 g.2.2 ∧ okB D β n m Gs

def trB (D : Nat → Bool) (β : Nat → Nat) (n : Nat) (g : Prod Nat (Prod Nat (Nat → Bool))) : Prod Nat (Nat → Bool) :=
  cond (Nat.beq g.2.1 2) (g.1, fun j => Nat.beq (md 2 (fibN D β (ind g.2.2) n j)) 1)
    (cond (Nat.beq g.2.1 3) (0, fun _ => false) (g.1, fun j => Nat.beq (md 2 (dv 3 (fibN D β (ind g.2.2) n j))) 1))

theorem gate_trB (D : Nat → Bool) (β : Nat → Nat) (n m : Nat) (hβ : ∀ j, j < n → D j = true → β j < m)
    (y : Nat → Bool) (w k : Nat) (S : Nat → Bool) (h : gkB D β n m k S) :
    w * gv k (sw (ind S) (embB D β y) n) = (trB D β n (w, k, S)).1 * md 2 (sw (ind (trB D β n (w, k, S)).2) y m) := by
  rw [swB D β (ind S) y m n hβ]
  match h with
  | Or.inl e =>
    subst e
    show w * gv 2 (sw (fibN D β (ind S) n) y m) = w * md 2 (sw (ind (fun j => Nat.beq (md 2 (fibN D β (ind S) n j)) 1)) y m)
    rw [gv2, md2_sw, sw_acongr (fun j => md 2 (fibN D β (ind S) n j)) (ind (fun j => Nat.beq (md 2 (fibN D β (ind S) n j)) 1)) y m
      (fun j _ => md2_ind _)]
  | Or.inr ⟨Or.inl e, hb⟩ =>
    subst e
    show w * gv 3 (sw (fibN D β (ind S) n) y m) = 0 * md 2 (sw (ind (fun _ => false)) y m)
    rw [sw_dv3 _ y m hb, gv3, Nat.mul_zero, Nat.zero_mul]
  | Or.inr ⟨Or.inr e, hb⟩ =>
    subst e
    show w * gv 6 (sw (fibN D β (ind S) n) y m)
      = w * md 2 (sw (ind (fun j => Nat.beq (md 2 (dv 3 (fibN D β (ind S) n j))) 1)) y m)
    rw [sw_dv3 _ y m hb, gv6, md2_sw, sw_acongr (fun j => md 2 (dv 3 (fibN D β (ind S) n j)))
      (ind (fun j => Nat.beq (md 2 (dv 3 (fibN D β (ind S) n j))) 1)) y m (fun j _ => md2_ind _)]

theorem gs_trB (D : Nat → Bool) (β : Nat → Nat) (n m : Nat) (hβ : ∀ j, j < n → D j = true → β j < m) (y : Nat → Bool) :
    ∀ Gs, okB D β n m Gs → gsM n (embB D β y) Gs = gsum m y (Gs.map (trB D β n))
  | [], _ => rfl
  | g :: Gs, ⟨hg, hs⟩ => by
    show g.1 * gv g.2.1 (sw (ind g.2.2) (embB D β y) n) + gsM n (embB D β y) Gs
      = (trB D β n g).1 * md 2 (sw (ind (trB D β n g).2) y m) + gsum m y (Gs.map (trB D β n))
    rw [gate_trB D β n m hβ y g.1 g.2.1 g.2.2 hg, gs_trB D β n m hβ y Gs hs]

/-- **General block restriction.** -/
theorem restrictB (D : Nat → Bool) (β : Nat → Nat) (n m c w0 : Nat) (Gs : List (Prod Nat (Prod Nat (Nat → Bool))))
    (hβ : ∀ j, j < n → D j = true → β j < m) (hok : okB D β n m Gs)
    (hc1 : 0 < c) (hc2 : c < 5) (sz : ∀ k, k < m → md 5 (fibN D β (fun _ => 1) n k) = c)
    (hf : ComputesM n w0 Gs) : Computes5 m w0 (Gs.map (trB D β n)) := by
  intro y
  have r := hf (embB D β y)
  show Nat.beq (md 6 (w0 + gsum m y (Gs.map (trB D β n)))) 0 = _
  rw [← gs_trB D β n m hβ y Gs hok, ← md5_c c _ hc1 hc2, ← md5_sw _ c y m sz, ← swB D β (fun _ => 1) y m n hβ]
  exact r

/-- **Block lower bound for mixed formulas.** -/
theorem blocks_lb (D : Nat → Bool) (β : Nat → Nat) (n a b c w0 : Nat) (Gs : List (Prod Nat (Prod Nat (Nat → Bool))))
    (hβ : ∀ j, j < n → D j = true → β j < a + 2 + b + 4) (hok : okB D β n (a + 2 + b + 4) Gs)
    (hc1 : 0 < c) (hc2 : c < 5) (sz : ∀ k, k < a + 2 + b + 4 → md 5 (fibN D β (fun _ => 1) n k) = c)
    (hf : ComputesM n w0 Gs) : ch5 (a + 2 + b + 4) b (Gs.length + 1) := by
  have r := mod6_mod2_lb a b w0 (Gs.map (trB D β n)) (restrictB D β n _ c w0 Gs hβ hok hc1 hc2 sz hf)
  rw [len_map] at r
  exact r

end LibAccBlocks

#print axioms LibAccBlocks.sw_zero
#print axioms LibAccBlocks.sw_bump
#print axioms LibAccBlocks.swB
#print axioms LibAccBlocks.md3_sw
#print axioms LibAccBlocks.sw_dv3
#print axioms LibAccBlocks.md5_sw
#print axioms LibAccBlocks.md5_c
#print axioms LibAccBlocks.gate_trB
#print axioms LibAccBlocks.gs_trB
#print axioms LibAccBlocks.restrictB
#print axioms LibAccBlocks.blocks_lb
