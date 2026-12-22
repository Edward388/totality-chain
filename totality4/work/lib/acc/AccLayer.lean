import lib.acc.AccMidTab
/-
  lib/acc/AccLayer.lean — T46 shared library, P vs NP cell 5' (round 334, wall W57: MOD_6 circuits of any depth).
  Layered MOD_6 circuits over parities: level 0 is m0 parity bits b_i = |S_i ∩ y| mod 2; each later layer has gates
  g = (c, w, F) reading the previous layer of size m, value [F((c + Σ_{i<m} w_i b_i) mod 6)] ∈ {0,1} (gval, layV); the
  output is gate 0 of the last layer (ComputesL). Over F_3, every gate value is a character sum: z3(c + Σ w b) is a
  sum (sumL), (−1)^(c + Σ w b) a product of 1 + (pm w_i − 1) b_i (prdL, pm_bitN), and the gate bit is
  1 + 2 Hform F(pm, z3) (BL, ev_BL, via AccTopTab.top_val). Layer by layer (ev_lay) the MOD_5 table is a character sum
  (lay_tab), of length ≤ 2 + bnd m0 2 Ls where one layer maps B to stepB m B = 1 + 2 (1 + (1+B)^m)(1 + Z + Z^2),
  Z = 2 + m B (len_lay); lay_lb: C(a + b + 4, b + i) ≤ 3 + bnd m0 2 Ls for some i ∈ {1..4}.
    LG, lsum, gval, layV, b0, ComputesL, L0, sumL, prdL, ZLg, ULg, HL, BL, layC, pwB, stepB, bnd, TopL,
    ev_L0, ev_sumL, pm_bitN, ev_prdL, ev_HL, ev_BL, ev_lay, top_bit, lay_tab, len_sumL, len_prdL, len_HL, len_lay,
    len_top, lay_lb
  Lean 4 core only, proofs by hand, no axioms.
-/
namespace LibAccLayer
open LibMod
open LibAccMod2Affine (sw)
open Found.Pnp2466 (Tab sumChi zadd zmul nz nz_sum)
open Found.Pnp2466.Z3
open Found.Pnp2467 (prodL len_app len_prod)
open Found.Pnp2504 (mbit modT)
open LibAccFormTab (FZ ev ev_modT tab_ext ind pm pm_add pm_md z3 z3_add z3_mul sw_zero_ind)
open LibAccTopTab (hv Hform top_val E_app E_prod E_const E_one oneL QL P0L P1L lenQ)
open LibAccMidTab (z3_bit)
open LibAccWalshCount5 (ch nzc nz_count)
open LibAccModTBridge (nz_ge)

/-- a gate: constant c, weights w on the previous layer, function F of the sum mod 6. -/
abbrev LG := Prod Nat (Prod (Nat → Nat) (Nat → Bool))

def lsum (w b : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => lsum w b k + w k * b k

def gval (m : Nat) (b : Nat → Nat) (g : LG) : Nat := cond (g.2.2 (md 6 (g.1 + lsum g.2.1 b m))) 1 0

/-- the values of the last layer. -/
def layV : Nat → (Nat → Nat) → List (Prod Nat (Nat → LG)) → (Nat → Nat)
  | _, b, [] => b
  | m, b, (m', G) :: Ls => layV m' (fun j => gval m b (G j)) Ls

def b0 (n : Nat) (y : Nat → Bool) (S : Nat → Nat → Bool) (i : Nat) : Nat := md 2 (sw (ind (S i)) y n)

def ComputesL (n : Nat) (S : Nat → Nat → Bool) (m0 : Nat) (Ls : List (Prod Nat (Nat → LG))) : Prop :=
  ∀ y : Nat → Bool, layV m0 (b0 n y S) Ls 0 = cond (Nat.beq (md 5 (sw (fun _ => 1) y n)) 0) 1 0

def L0 (S : Nat → Nat → Bool) (i : Nat) : List (Prod FZ (Nat → Bool)) := oneL a2 ++ [(a1, S i)]

def sumL (w : Nat → Nat) (C : Nat → List (Prod FZ (Nat → Bool))) : Nat → List (Prod FZ (Nat → Bool))
  | 0 => oneL a0
  | k + 1 => sumL w C k ++ prodL (oneL (z3 (w k))) (C k)

def prdL (w : Nat → Nat) (C : Nat → List (Prod FZ (Nat → Bool))) : Nat → List (Prod FZ (Nat → Bool))
  | 0 => oneL a1
  | k + 1 => prodL (prdL w C k) (oneL a1 ++ prodL (oneL (zadd (pm (w k)) a2)) (C k))

def ZLg (m : Nat) (C : Nat → List (Prod FZ (Nat → Bool))) (g : LG) : List (Prod FZ (Nat → Bool)) :=
  oneL (z3 g.1) ++ sumL g.2.1 C m

def ULg (m : Nat) (C : Nat → List (Prod FZ (Nat → Bool))) (g : LG) : List (Prod FZ (Nat → Bool)) :=
  prodL (oneL (pm g.1)) (prdL g.2.1 C m)

def HL (m : Nat) (C : Nat → List (Prod FZ (Nat → Bool))) (g : LG) : List (Prod FZ (Nat → Bool)) :=
  prodL (P0L (ULg m C g)) (QL (hv (g.2.2 0)) (hv (g.2.2 4)) (hv (g.2.2 2)) (ZLg m C g))
    ++ prodL (P1L (ULg m C g)) (QL (hv (g.2.2 3)) (hv (g.2.2 1)) (hv (g.2.2 5)) (ZLg m C g))

def BL (m : Nat) (C : Nat → List (Prod FZ (Nat → Bool))) (g : LG) : List (Prod FZ (Nat → Bool)) :=
  oneL a1 ++ prodL (oneL a2) (HL m C g)

def layC : Nat → (Nat → List (Prod FZ (Nat → Bool))) → List (Prod Nat (Nat → LG)) → (Nat → List (Prod FZ (Nat → Bool)))
  | _, C, [] => C
  | m, C, (m', G) :: Ls => layC m' (fun j => BL m C (G j)) Ls

def TopL (S : Nat → Nat → Bool) (m0 : Nat) (Ls : List (Prod Nat (Nat → LG))) : List (Prod FZ (Nat → Bool)) :=
  oneL a1 ++ prodL (oneL a2) (layC m0 (L0 S) Ls 0)

theorem ev_L0 (n : Nat) (y : Nat → Bool) (S : Nat → Nat → Bool) (i : Nat) :
    ev n (sumChi n (L0 S i)) y = z3 (b0 n y S i) := by
  unfold L0 oneL
  rw [E_app, E_const, E_one, pm_md]
  show _ = z3 (md 2 (sw (ind (S i)) y n))
  have hl := md_lt (by decide : 0 < 2) (sw (ind (S i)) y n)
  generalize md 2 (sw (ind (S i)) y n) = r at hl ⊢
  match r, hl with
  | 0, _ => rfl
  | 1, _ => rfl
  | k + 2, hk => exact absurd hk (fun e => Nat.not_lt_zero k (Nat.lt_of_add_lt_add_right (show k + 2 < 0 + 2 from e)))

theorem ev_sumL (n : Nat) (y : Nat → Bool) (w b : Nat → Nat) (C : Nat → List (Prod FZ (Nat → Bool)))
    (hC : ∀ i, ev n (sumChi n (C i)) y = z3 (b i)) : ∀ k, ev n (sumChi n (sumL w C k)) y = z3 (lsum w b k)
  | 0 => by unfold sumL oneL; rw [E_const]; rfl
  | k + 1 => by
    show ev n (sumChi n (sumL w C k ++ prodL (oneL (z3 (w k))) (C k))) y = z3 (lsum w b k + w k * b k)
    unfold oneL
    rw [E_app, E_prod, E_const, ev_sumL n y w b C hC k, hC k, z3_add, z3_mul]

theorem pm_bitN (w b : Nat) (h : b ≤ 1) : pm (w * b) = zadd a1 (zmul (zadd (pm w) a2) (z3 b)) := by
  match b, h with
  | 0, _ =>
    show pm (w * 0) = zadd a1 (zmul (zadd (pm w) a2) a0)
    rw [Nat.mul_zero]
    cases pm w <;> rfl
  | 1, _ =>
    show pm (w * 1) = zadd a1 (zmul (zadd (pm w) a2) a1)
    rw [Nat.mul_one]
    cases pm w <;> rfl
  | k + 2, hk => exact absurd hk (fun e => Nat.not_succ_le_zero k (Nat.le_of_succ_le_succ e))

theorem ev_prdL (n : Nat) (y : Nat → Bool) (w b : Nat → Nat) (C : Nat → List (Prod FZ (Nat → Bool)))
    (hC : ∀ i, ev n (sumChi n (C i)) y = z3 (b i)) (hb : ∀ i, b i ≤ 1) :
    ∀ k, ev n (sumChi n (prdL w C k)) y = pm (lsum w b k)
  | 0 => by unfold prdL oneL; rw [E_const]; rfl
  | k + 1 => by
    show ev n (sumChi n (prodL (prdL w C k) (oneL a1 ++ prodL (oneL (zadd (pm (w k)) a2)) (C k)))) y
      = pm (lsum w b k + w k * b k)
    unfold oneL
    rw [E_prod, E_app, E_const, E_prod, E_const, ev_prdL n y w b C hC hb k, hC k, pm_add, pm_bitN _ _ (hb k)]

theorem ev_HL (n : Nat) (y : Nat → Bool) (m : Nat) (b : Nat → Nat) (C : Nat → List (Prod FZ (Nat → Bool)))
    (hC : ∀ i, ev n (sumChi n (C i)) y = z3 (b i)) (hb : ∀ i, b i ≤ 1) (g : LG) :
    ev n (sumChi n (HL m C g)) y = hv (g.2.2 (md 6 (g.1 + lsum g.2.1 b m))) := by
  rw [top_val, pm_add, z3_add]
  unfold HL P0L P1L QL ZLg ULg oneL
  repeat (first | rw [E_app] | rw [E_prod])
  repeat rw [E_const]
  rw [ev_sumL n y g.2.1 b C hC, ev_prdL n y g.2.1 b C hC hb]
  rfl

theorem ev_BL (n : Nat) (y : Nat → Bool) (m : Nat) (b : Nat → Nat) (C : Nat → List (Prod FZ (Nat → Bool)))
    (hC : ∀ i, ev n (sumChi n (C i)) y = z3 (b i)) (hb : ∀ i, b i ≤ 1) (g : LG) :
    ev n (sumChi n (BL m C g)) y = z3 (gval m b g) := by
  unfold BL oneL
  rw [E_app, E_const, E_prod, E_const, ev_HL n y m b C hC hb g]
  exact z3_bit _

theorem gval_le (m : Nat) (b : Nat → Nat) (g : LG) : gval m b g ≤ 1 := by
  show cond (g.2.2 (md 6 (g.1 + lsum g.2.1 b m))) 1 0 ≤ 1
  cases g.2.2 (md 6 (g.1 + lsum g.2.1 b m))
  · exact Nat.zero_le 1
  · exact Nat.le_refl 1

theorem ev_lay (n : Nat) (y : Nat → Bool) : ∀ (Ls : List (Prod Nat (Nat → LG))) (m : Nat) (b : Nat → Nat)
    (C : Nat → List (Prod FZ (Nat → Bool))), (∀ i, ev n (sumChi n (C i)) y = z3 (b i)) → (∀ i, b i ≤ 1) →
    ∀ i, ev n (sumChi n (layC m C Ls i)) y = z3 (layV m b Ls i)
  | [], _, _, _, hC, _ => hC
  | (m', G) :: Ls, m, b, C, hC, hb =>
    ev_lay n y Ls m' (fun j => gval m b (G j)) (fun j => BL m C (G j))
      (fun j => ev_BL n y m b C hC hb (G j)) (fun j => gval_le m b (G j))

theorem b0_le (n : Nat) (y : Nat → Bool) (S : Nat → Nat → Bool) (i : Nat) : b0 n y S i ≤ 1 :=
  Nat.le_of_lt_succ (md_lt (by decide : 0 < 2) _)

theorem top_bit (c : Bool) : zadd a1 (zmul a2 (z3 (cond c 1 0))) = hv c := by cases c <;> rfl

/-- **The MOD_5 table of a layered MOD_6 circuit is the character sum TopL.** -/
theorem lay_tab (n : Nat) (S : Nat → Nat → Bool) (m0 : Nat) (Ls : List (Prod Nat (Nat → LG)))
    (hf : ComputesL n S m0 Ls) : modT 5 n 0 = sumChi n (TopL S m0 Ls) :=
  tab_ext n _ _ (fun y => by
    unfold TopL oneL
    rw [ev_modT, E_app, E_const, E_prod, E_const,
      ev_lay n y Ls m0 (b0 n y S) (L0 S) (ev_L0 n y S) (b0_le n y S) 0, hf y, top_bit]
    show cond (Nat.beq ((0 + sw (fun _ => 1) y n) % 5) 0) a0 a1 = hv (Nat.beq (md 5 (sw (fun _ => 1) y n)) 0)
    rw [Nat.zero_add, LibNatMod.mod_eq_md (by decide : 0 < 5)]
    rfl)

def pwB (B : Nat) : Nat → Nat
  | 0 => 1
  | k + 1 => pwB B k * B

def stepB (m B : Nat) : Nat := 1 + 2 * ((1 + pwB (1 + B) m) * (1 + (2 + m * B) + (2 + m * B) * (2 + m * B)))

def bnd : Nat → Nat → List (Prod Nat (Nat → LG)) → Nat
  | _, B, [] => B
  | m, B, (m', _) :: Ls => bnd m' (stepB m B) Ls

theorem len_sumL (w : Nat → Nat) (C : Nat → List (Prod FZ (Nat → Bool))) (B : Nat) (hC : ∀ i, (C i).length ≤ B) :
    ∀ k, (sumL w C k).length ≤ 1 + k * B
  | 0 => Nat.le_add_right 1 _
  | k + 1 => by
    show (sumL w C k ++ prodL (oneL (z3 (w k))) (C k)).length ≤ 1 + (k + 1) * B
    rw [len_app, len_prod]
    show (sumL w C k).length + 1 * (C k).length ≤ _
    rw [Nat.one_mul, Nat.succ_mul, ← Nat.add_assoc]
    exact Nat.add_le_add (len_sumL w C B hC k) (hC k)

theorem len_prdL (w : Nat → Nat) (C : Nat → List (Prod FZ (Nat → Bool))) (B : Nat) (hC : ∀ i, (C i).length ≤ B) :
    ∀ k, (prdL w C k).length ≤ pwB (1 + B) k
  | 0 => Nat.le_refl 1
  | k + 1 => by
    show (prodL (prdL w C k) (oneL a1 ++ prodL (oneL (zadd (pm (w k)) a2)) (C k))).length ≤ pwB (1 + B) k * (1 + B)
    rw [len_prod, len_app, len_prod]
    show (prdL w C k).length * (1 + 1 * (C k).length) ≤ _
    rw [Nat.one_mul]
    exact Nat.mul_le_mul (len_prdL w C B hC k) (Nat.add_le_add_left (hC k) 1)

theorem len_BL (m : Nat) (C : Nat → List (Prod FZ (Nat → Bool))) (B : Nat) (hC : ∀ i, (C i).length ≤ B) (g : LG) :
    (BL m C g).length ≤ stepB m B := by
  unfold BL HL P0L P1L
  rw [len_app, len_prod, len_app, len_prod, len_prod, lenQ, lenQ, len_app, len_app, len_prod]
  have hu : (ULg m C g).length ≤ pwB (1 + B) m := by
    unfold ULg; rw [len_prod]
    show 1 * (prdL g.2.1 C m).length ≤ _
    rw [Nat.one_mul]; exact len_prdL g.2.1 C B hC m
  have hz : (ZLg m C g).length ≤ 2 + m * B := by
    unfold ZLg; rw [len_app]
    show 1 + (sumL g.2.1 C m).length ≤ 2 + m * B
    rw [show 2 + m * B = 1 + (1 + m * B) by lib_nat]
    exact Nat.add_le_add_left (len_sumL g.2.1 C B hC m) 1
  show 1 + 1 * ((1 + 1 * (ULg m C g).length) * (1 + (1 * (ZLg m C g).length + 1 * ((ZLg m C g).length * (ZLg m C g).length)))
    + (1 + (ULg m C g).length) * (1 + (1 * (ZLg m C g).length + 1 * ((ZLg m C g).length * (ZLg m C g).length)))) ≤ stepB m B
  generalize (ULg m C g).length = U at hu
  generalize (ZLg m C g).length = G at hz
  show _ ≤ 1 + 2 * ((1 + pwB (1 + B) m) * (1 + (2 + m * B) + (2 + m * B) * (2 + m * B)))
  generalize pwB (1 + B) m = P at hu
  generalize 2 + m * B = H at hz
  rw [Nat.one_mul, Nat.one_mul, Nat.one_mul, Nat.one_mul]
  have e1 : (1 + U) * (1 + (G + G * G)) ≤ (1 + P) * (1 + H + H * H) := by
    rw [show 1 + H + H * H = 1 + (H + H * H) by lib_nat]
    exact Nat.mul_le_mul (Nat.add_le_add_left hu 1) (Nat.add_le_add_left (Nat.add_le_add hz (Nat.mul_le_mul hz hz)) 1)
  rw [Nat.two_mul]
  exact Nat.add_le_add_left (Nat.add_le_add e1 e1) 1

theorem len_lay : ∀ (Ls : List (Prod Nat (Nat → LG))) (m B : Nat) (C : Nat → List (Prod FZ (Nat → Bool))),
    (∀ i, (C i).length ≤ B) → ∀ i, (layC m C Ls i).length ≤ bnd m B Ls
  | [], _, _, _, hC => hC
  | (m', G) :: Ls, m, B, C, hC =>
    len_lay Ls m' (stepB m B) (fun j => BL m C (G j)) (fun j => len_BL m C B hC (G j))

theorem len_top (S : Nat → Nat → Bool) (m0 : Nat) (Ls : List (Prod Nat (Nat → LG))) :
    (TopL S m0 Ls).length ≤ 1 + bnd m0 2 Ls := by
  unfold TopL
  rw [len_app, len_prod]
  show 1 + 1 * (layC m0 (L0 S) Ls 0).length ≤ _
  rw [Nat.one_mul]
  exact Nat.add_le_add_left (len_lay Ls m0 2 (L0 S) (fun _ => Nat.le_refl 2) 0) 1

/-- **Layered MOD_6 circuits over parities computing MOD_5: C(a + b + 4, b + i) ≤ 2 + bnd m0 2 Ls, some i ∈ {1..4}.** -/
theorem lay_lb (a b : Nat) (S : Nat → Nat → Bool) (m0 : Nat) (Ls : List (Prod Nat (Nat → LG)))
    (hf : ComputesL (a + b + 4) S m0 Ls) :
    ch (a + b + 4) (b + 1) ≤ 2 + bnd m0 2 Ls ∨ ch (a + b + 4) (b + 1 + 1) ≤ 2 + bnd m0 2 Ls
      ∨ ch (a + b + 4) (b + 2 + 1) ≤ 2 + bnd m0 2 Ls ∨ ch (a + b + 4) (b + 3 + 1) ≤ 2 + bnd m0 2 Ls := by
  have k : nzc (a + b + 4) ≤ 2 + bnd m0 2 Ls := by
    have q := nz_sum (a + b + 4) (TopL S m0 Ls)
    rw [← lay_tab (a + b + 4) S m0 Ls hf] at q
    have q2 := Nat.le_trans (nz_ge _) (Nat.add_le_add_right (Nat.le_trans q (len_top S m0 Ls)) 1)
    rw [show 1 + bnd m0 2 Ls + 1 = 2 + bnd m0 2 Ls by lib_nat] at q2
    exact q2
  match nz_count a b with
  | Or.inl r => exact Or.inl (Nat.le_trans r k)
  | Or.inr (Or.inl r) => exact Or.inr (Or.inl (Nat.le_trans r k))
  | Or.inr (Or.inr (Or.inl r)) => exact Or.inr (Or.inr (Or.inl (Nat.le_trans r k)))
  | Or.inr (Or.inr (Or.inr r)) => exact Or.inr (Or.inr (Or.inr (Nat.le_trans r k)))

end LibAccLayer

#print axioms LibAccLayer.ev_L0
#print axioms LibAccLayer.ev_sumL
#print axioms LibAccLayer.pm_bitN
#print axioms LibAccLayer.ev_prdL
#print axioms LibAccLayer.ev_HL
#print axioms LibAccLayer.ev_BL
#print axioms LibAccLayer.gval_le
#print axioms LibAccLayer.ev_lay
#print axioms LibAccLayer.b0_le
#print axioms LibAccLayer.top_bit
#print axioms LibAccLayer.lay_tab
#print axioms LibAccLayer.len_sumL
#print axioms LibAccLayer.len_prdL
#print axioms LibAccLayer.len_BL
#print axioms LibAccLayer.len_lay
#print axioms LibAccLayer.len_top
#print axioms LibAccLayer.lay_lb
