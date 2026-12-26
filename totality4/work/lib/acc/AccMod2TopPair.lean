/-
  lib/acc/AccMod2TopPair.lean — T46 shared library, P vs NP cell 5' (round 533). Depth-2 MOD_6 circuits whose top only
  reads the mod-2 part (an XOR of arbitrary gate functions phi_g of the gate sums mod 6) and compute the second count
  bit b2 = [count mod 4 in {2,3}]: every two inputs share a gate with nonzero weights on both (share_all), because a
  circuit with no gate reading both i and j has zero XOR over the four settings of (x_i, x_j) (four_zero) while b2
  has XOR true (b2_four). Hence n*n <= n + sum_g F_g^2, F_g the gate fan-in (mod2_fanin).
    upd, XV, B2, cnt_upd, b2_shift, b2_four, gate_i, gate_j, four_zero, share_all, mod2_fanin
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccParAnd
namespace LibAccMod2TopPair
set_option autoImplicit false
open LibMod
open LibAccMod2Affine (sw)
open LibAccDep2Sep (gsum gsum_congr)
open LibAccHashCnt (ind)
open LibAccPairTouch (anyT anyT_true anyT_false)
open LibAccPairCount (pair_count)
open LibAccPairCol (xs xs_xor)
open LibAccPairModM3 (nzM sw_agree nz_false)
open LibAccPairSymAndUpper (xs_congr blt_succ_ne)
open LibAccPairPrefix (xs_false)

def upd (x : Nat → Bool) (i : Nat) (v : Bool) : Nat → Bool := fun j => cond (Nat.beq j i) v (x j)

/-- XOR of phi_g of the gate sums mod 6. -/
def XV (n r : Nat) (a : Nat → Nat → Nat) (phi : Nat → Nat → Bool) (x : Nat → Bool) : Bool :=
  xs (fun g => phi g (md 6 (sw (a g) x n))) r

def B2 (c : Nat) : Bool := Nat.ble 2 (md 4 c)

theorem cnt_upd (x : Nat → Bool) (i : Nat) (v : Bool) (hx : x i = false) : ∀ n,
    gsum (fun k => ind (upd x i v k)) n = gsum (fun k => ind (x k)) n + cond (Nat.blt i n) (ind v) 0
  | 0 => rfl
  | n + 1 => by
    show gsum (fun k => ind (upd x i v k)) n + ind (cond (Nat.beq n i) v (x n))
      = gsum (fun k => ind (x k)) n + ind (x n) + cond (Nat.blt i (n + 1)) (ind v) 0
    rw [cnt_upd x i v hx n]
    cases e : Nat.beq n i
    · have ne : n ≠ i := fun h => by rw [h, LibMod.beq_self] at e; exact Bool.noConfusion e
      rw [blt_succ_ne i n (fun h => ne h.symm)]
      show _ + _ + ind (x n) = _
      exact Nat.add_right_comm _ _ _
    · have ei : n = i := LibMod.beq_true e
      subst ei
      rw [hx, LibAccPairAbsC.blt_f (Nat.le_refl n), LibAccSignQ.blt_lt (Nat.lt_succ_self n)]
      cases v <;> rfl

theorem b2_shift (c : Nat) : xor (B2 c) (B2 (c + 2)) = true := by
  have h := md_lt (by decide : 0 < 4) c
  have e : md 4 (c + 2) = md 4 (md 4 c + 2) := by
    rw [md_add (by decide : 0 < 4) c 2]; rfl
  unfold B2
  rw [e]
  generalize md 4 c = r at h ⊢
  match r, h with
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl
  | r + 4, h => exact absurd h (Nat.not_lt_of_ge (Nat.le_add_left 4 r))

theorem b2_four (c : Nat) :
    xor (xor (B2 (c + ind false + ind false)) (B2 (c + ind false + ind true)))
      (xor (B2 (c + ind true + ind false)) (B2 (c + ind true + ind true))) = true := by
  show xor (xor (B2 c) (B2 (c + 1))) (xor (B2 (c + 1)) (B2 (c + 2))) = true
  generalize B2 (c + 1) = u
  have := b2_shift c
  revert this
  cases B2 c <;> cases B2 (c + 2) <;> cases u <;> intro h <;> first | rfl | exact Bool.noConfusion h

theorem gate_i (n : Nat) (a : Nat → Nat) (x : Nat → Bool) (i j : Nat) (hz : md 6 (a i) = 0) (v v' w : Bool) :
    md 6 (sw a (upd (upd x i v) j w) n) = md 6 (sw a (upd (upd x i v') j w) n) :=
  sw_agree 6 (by decide) a _ _ n (fun k _ hk => by
    cases e : Nat.beq k i
    · exfalso; apply hk
      show cond (Nat.beq k j) w (cond (Nat.beq k i) v (x k)) = cond (Nat.beq k j) w (cond (Nat.beq k i) v' (x k))
      rw [e]; rfl
    · rw [LibMod.beq_true e]; exact hz)

theorem gate_j (n : Nat) (a : Nat → Nat) (x : Nat → Bool) (i j : Nat) (hz : md 6 (a j) = 0) (v w w' : Bool) :
    md 6 (sw a (upd (upd x i v) j w) n) = md 6 (sw a (upd (upd x i v) j w') n) :=
  sw_agree 6 (by decide) a _ _ n (fun k _ hk => by
    cases e : Nat.beq k j
    · exfalso; apply hk
      show cond (Nat.beq k j) w _ = cond (Nat.beq k j) w' _
      rw [e]; rfl
    · rw [LibMod.beq_true e]; exact hz)

theorem four_zero (n r : Nat) (a : Nat → Nat → Nat) (phi : Nat → Nat → Bool) (x : Nat → Bool) (i j : Nat)
    (hs : ∀ g, g < r → md 6 (a g i) = 0 ∨ md 6 (a g j) = 0) :
    xor (xor (XV n r a phi (upd (upd x i false) j false)) (XV n r a phi (upd (upd x i false) j true)))
      (xor (XV n r a phi (upd (upd x i true) j false)) (XV n r a phi (upd (upd x i true) j true))) = false := by
  unfold XV
  rw [← xs_xor, ← xs_xor, ← xs_xor]
  rw [xs_congr _ (fun _ => false) r (fun g hg => by
    match hs g hg with
    | .inl hz =>
      show xor (xor (phi g _) (phi g _)) (xor (phi g _) (phi g _)) = false
      rw [gate_i n (a g) x i j hz false true false, gate_i n (a g) x i j hz false true true]
      cases phi g (md 6 (sw (a g) (upd (upd x i true) j false) n)) <;>
        cases phi g (md 6 (sw (a g) (upd (upd x i true) j true) n)) <;> rfl
    | .inr hz =>
      show xor (xor (phi g _) (phi g _)) (xor (phi g _) (phi g _)) = false
      rw [gate_j n (a g) x i j hz false false true, gate_j n (a g) x i j hz true false true]
      cases phi g (md 6 (sw (a g) (upd (upd x i false) j true) n)) <;>
        cases phi g (md 6 (sw (a g) (upd (upd x i true) j true) n)) <;> rfl)]
  exact xs_false r

/-- **A mod-2-top depth-2 MOD_6 circuit for b2: every two inputs share a gate.** -/
theorem share_all (n r : Nat) (a : Nat → Nat → Nat) (phi : Nat → Nat → Bool)
    (hC : ∀ x, XV n r a phi x = B2 (gsum (fun k => ind (x k)) n)) (i j : Nat) (hi : i < n) (hj : j < n) (hij : i ≠ j) :
    anyT (fun g => nzM 6 (a g i) && nzM 6 (a g j)) r = true := by
  cases e : anyT (fun g => nzM 6 (a g i) && nzM 6 (a g j)) r
  · exfalso
    have hs : ∀ g, g < r → md 6 (a g i) = 0 ∨ md 6 (a g j) = 0 := by
      intro g hg
      have p := anyT_false _ r e g hg
      cases ei : nzM 6 (a g i)
      · exact Or.inl (nz_false 6 ei)
      · rw [ei, Bool.true_and] at p; exact Or.inr (nz_false 6 p)
    let x0 : Nat → Bool := fun _ => false
    have cnt : ∀ v w : Bool, gsum (fun k => ind (upd (upd x0 i v) j w k)) n
        = gsum (fun k => ind (x0 k)) n + ind v + ind w := by
      intro v w
      have hj0 : upd x0 i v j = false := by
        show cond (Nat.beq j i) v false = false
        rw [LibAccMod2Affine.beq_ne (fun h => hij h.symm)]; rfl
      rw [cnt_upd (upd x0 i v) j w hj0 n, cnt_upd x0 i v rfl n, LibAccSignQ.blt_lt hi, LibAccSignQ.blt_lt hj]
      rfl
    have z := four_zero n r a phi x0 i j hs
    rw [hC, hC, hC, hC, cnt, cnt, cnt, cnt, b2_four] at z
    exact Bool.noConfusion z
  · rfl

/-- **Fan-in bound: n*n <= n + sum_g F_g^2.** -/
theorem mod2_fanin (n r : Nat) (a : Nat → Nat → Nat) (phi : Nat → Nat → Bool)
    (hC : ∀ x, XV n r a phi x = B2 (gsum (fun k => ind (x k)) n)) :
    n * n ≤ n + gsum (fun g => gsum (fun b => ind (nzM 6 (a g b))) n * gsum (fun b => ind (nzM 6 (a g b))) n) r :=
  pair_count n r (fun g b => nzM 6 (a g b)) (fun i j hi hj hij => by
    obtain ⟨g, hg, hp⟩ := anyT_true _ r (share_all n r a phi hC i j hi hj hij)
    refine ⟨g, hg, ?_, ?_⟩
    · revert hp; cases nzM 6 (a g i) <;> intro hp <;> first | rfl | exact Bool.noConfusion hp
    · revert hp; cases nzM 6 (a g i) <;> cases nzM 6 (a g j) <;> intro hp <;> first | rfl | exact Bool.noConfusion hp)

end LibAccMod2TopPair

#print axioms LibAccMod2TopPair.cnt_upd
#print axioms LibAccMod2TopPair.b2_shift
#print axioms LibAccMod2TopPair.b2_four
#print axioms LibAccMod2TopPair.gate_i
#print axioms LibAccMod2TopPair.gate_j
#print axioms LibAccMod2TopPair.four_zero
#print axioms LibAccMod2TopPair.share_all
#print axioms LibAccMod2TopPair.mod2_fanin
