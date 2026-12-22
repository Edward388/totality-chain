import lib.acc.AccBlocks
/-
  lib/acc/AccGenBlocks.lean — T46 shared library, P vs NP cell 5' (round 323, wall W55: general bottom gates).
  General depth-2 MOD_6 formulas: top [w0 + Σ w · gate ≡ 0 mod 6], each bottom gate (w, a, f) has arbitrary input
  weights a (a Nat-weighted sum Σ a_j x_j) and an arbitrary gate function f on the residue mod 6 (so shifted MOD_2 /
  MOD_3 / MOD_6 gates and any accepting set are included): gate value f (Σ_j a_j x_j mod 6) (ComputesG). Block
  restriction x_j = y_{bm j} (j ∈ D): if for every gate the block sums fibN(a) are ≡ 0 (mod 3) (okG3), each gate
  becomes f(3p) with p a parity of y, i.e. w f(0) + (w f(3) + 5 w f(0)) p (mod 6) (gate_G), so the restricted
  formula is a MOD_6 ∘ MOD_2 formula with top constant w0 + Σ w f(0) (restrictG), and blocks_lbG:
  C(m, b + i) ≤ (s + 1)^2 + 1.
    gvG, gsG, ComputesG, md6_3x, par_G, gate_G, csum, okG3, trG, gs_G, add6, restrictG, blocks_lbG
  Lean 4 core only, proofs by hand, no axioms.
-/
namespace LibAccGenBlocks
open LibMod
open LibAccMod2Affine (sw)
open LibAccFormTab (ind gsum Computes5 ch5 len_map mod6_mod2_lb)
open LibAccTriple (sw_acongr md2_sw md2_ind)
open LibAccBlocks (embB fibN swB sw_dv3 md5_sw md5_c)

/-- gate value f (Σ a_j x_j mod 6). -/
def gvG (n : Nat) (x : Nat → Bool) (g : Prod Nat (Prod (Nat → Nat) (Nat → Nat))) : Nat :=
  g.1 * g.2.2 (md 6 (sw g.2.1 x n))

def gsG (n : Nat) (x : Nat → Bool) : List (Prod Nat (Prod (Nat → Nat) (Nat → Nat))) → Nat
  | [] => 0
  | g :: Gs => gvG n x g + gsG n x Gs

def ComputesG (n w0 : Nat) (Gs : List (Prod Nat (Prod (Nat → Nat) (Nat → Nat)))) : Prop :=
  ∀ x : Nat → Bool, Nat.beq (md 6 (w0 + gsG n x Gs)) 0 = Nat.beq (md 5 (sw (fun _ => 1) x n)) 0

theorem md6_3x (Q : Nat) : md 6 (3 * Q) = 3 * md 2 Q := by
  have e : 3 * Q = 3 * md 2 Q + 6 * dv 2 Q := by
    conv => lhs; rw [spec 2 Q]
    lib_nat
  rw [e, md_add_mul (by decide : 0 < 6)]
  have hl := md_lt (by decide : 0 < 2) Q
  generalize md 2 Q = r at hl
  match r, hl with
  | 0, _ => rfl
  | 1, _ => rfl
  | k + 2, hk => exact absurd hk (fun e => Nat.not_lt_zero k (Nat.lt_of_add_lt_add_right (show k + 2 < 0 + 2 from e)))

def csum : List (Prod Nat (Prod (Nat → Nat) (Nat → Nat))) → Nat
  | [] => 0
  | g :: Gs => g.1 * g.2.2 0 + csum Gs

def okG3 (D : Nat → Bool) (bm : Nat → Nat) (n m : Nat) : List (Prod Nat (Prod (Nat → Nat) (Nat → Nat))) → Prop
  | [] => True
  | g :: Gs => (∀ k, k < m → md 3 (fibN D bm g.2.1 n k) = 0) ∧ okG3 D bm n m Gs

def trG (D : Nat → Bool) (bm : Nat → Nat) (n : Nat) (g : Prod Nat (Prod (Nat → Nat) (Nat → Nat))) : Prod Nat (Nat → Bool) :=
  (g.1 * g.2.2 3 + 5 * (g.1 * g.2.2 0), fun j => Nat.beq (md 2 (dv 3 (fibN D bm g.2.1 n j))) 1)

/-- the restricted gate input is 3 × a parity. -/
theorem par_G (D : Nat → Bool) (bm : Nat → Nat) (n m : Nat) (hb : ∀ j, j < n → D j = true → bm j < m)
    (y : Nat → Bool) (a : Nat → Nat) (h : ∀ k, k < m → md 3 (fibN D bm a n k) = 0) :
    md 6 (sw a (embB D bm y) n) = 3 * md 2 (sw (ind (fun j => Nat.beq (md 2 (dv 3 (fibN D bm a n j))) 1)) y m) := by
  rw [swB D bm a y m n hb, sw_dv3 _ y m h, md6_3x, md2_sw, sw_acongr (fun j => md 2 (dv 3 (fibN D bm a n j)))
    (ind (fun j => Nat.beq (md 2 (dv 3 (fibN D bm a n j))) 1)) y m (fun j _ => md2_ind _)]

theorem gate_G (D : Nat → Bool) (bm : Nat → Nat) (n m : Nat) (hb : ∀ j, j < n → D j = true → bm j < m)
    (y : Nat → Bool) (g : Prod Nat (Prod (Nat → Nat) (Nat → Nat))) (h : ∀ k, k < m → md 3 (fibN D bm g.2.1 n k) = 0) :
    md 6 (gvG n (embB D bm y) g) = md 6 (g.1 * g.2.2 0 + (trG D bm n g).1 * md 2 (sw (ind (trG D bm n g).2) y m)) := by
  show md 6 (g.1 * g.2.2 (md 6 (sw g.2.1 (embB D bm y) n))) = md 6 (g.1 * g.2.2 0
    + (g.1 * g.2.2 3 + 5 * (g.1 * g.2.2 0)) * md 2 (sw (ind (fun j => Nat.beq (md 2 (dv 3 (fibN D bm g.2.1 n j))) 1)) y m))
  rw [par_G D bm n m hb y g.2.1 h]
  have hl := md_lt (by decide : 0 < 2) (sw (ind (fun j => Nat.beq (md 2 (dv 3 (fibN D bm g.2.1 n j))) 1)) y m)
  generalize md 2 (sw (ind (fun j => Nat.beq (md 2 (dv 3 (fibN D bm g.2.1 n j))) 1)) y m) = p at hl
  generalize g.1 = w
  generalize g.2.2 = f
  match p, hl with
  | 0, _ => rw [Nat.mul_zero, Nat.mul_zero, Nat.add_zero]
  | 1, _ =>
    rw [Nat.mul_one, Nat.mul_one, show w * f 0 + (w * f 3 + 5 * (w * f 0)) = w * f 3 + 6 * (w * f 0) by
      generalize w * f 0 = u; generalize w * f 3 = v; lib_nat, md_add_mul (by decide : 0 < 6)]
  | k + 2, hk => exact absurd hk (fun e => Nat.not_lt_zero k (Nat.lt_of_add_lt_add_right (show k + 2 < 0 + 2 from e)))

theorem add6 (a b a' b' : Nat) (ha : md 6 a = md 6 a') (hb : md 6 b = md 6 b') : md 6 (a + b) = md 6 (a' + b') := by
  rw [md_add (by decide : 0 < 6) a b, ha, hb, ← md_add (by decide : 0 < 6) a' b']

theorem gs_G (D : Nat → Bool) (bm : Nat → Nat) (n m : Nat) (hb : ∀ j, j < n → D j = true → bm j < m) (y : Nat → Bool) :
    ∀ Gs, okG3 D bm n m Gs → md 6 (gsG n (embB D bm y) Gs) = md 6 (csum Gs + gsum m y (Gs.map (trG D bm n)))
  | [], _ => rfl
  | g :: Gs, ⟨hg, hs⟩ => by
    show md 6 (gvG n (embB D bm y) g + gsG n (embB D bm y) Gs)
      = md 6 (g.1 * g.2.2 0 + csum Gs + ((trG D bm n g).1 * md 2 (sw (ind (trG D bm n g).2) y m) + gsum m y (Gs.map (trG D bm n))))
    rw [add6 _ _ _ _ (gate_G D bm n m hb y g hg) (gs_G D bm n m hb y Gs hs)]
    generalize g.1 * g.2.2 0 = u
    generalize (trG D bm n g).1 * md 2 (sw (ind (trG D bm n g).2) y m) = v
    generalize csum Gs = c
    generalize gsum m y (Gs.map (trG D bm n)) = t
    rw [show u + v + (c + t) = u + c + (v + t) by lib_nat]

/-- **General block restriction: general depth-2 MOD_6 formulas become MOD_6 ∘ MOD_2 formulas.** -/
theorem restrictG (D : Nat → Bool) (bm : Nat → Nat) (n m c w0 : Nat) (Gs : List (Prod Nat (Prod (Nat → Nat) (Nat → Nat))))
    (hb : ∀ j, j < n → D j = true → bm j < m) (hok : okG3 D bm n m Gs)
    (hc1 : 0 < c) (hc2 : c < 5) (sz : ∀ k, k < m → md 5 (fibN D bm (fun _ => 1) n k) = c)
    (hf : ComputesG n w0 Gs) : Computes5 m (w0 + csum Gs) (Gs.map (trG D bm n)) := by
  intro y
  have r := hf (embB D bm y)
  have e6 : md 6 (w0 + csum Gs + gsum m y (Gs.map (trG D bm n))) = md 6 (w0 + gsG n (embB D bm y) Gs) := by
    rw [Nat.add_assoc]
    exact (add6 _ _ _ _ rfl (gs_G D bm n m hb y Gs hok)).symm
  show Nat.beq (md 6 (w0 + csum Gs + gsum m y (Gs.map (trG D bm n)))) 0 = _
  rw [e6, ← md5_c c _ hc1 hc2, ← md5_sw _ c y m sz, ← swB D bm (fun _ => 1) y m n hb]
  exact r

/-- **Block lower bound for general depth-2 MOD_6 formulas.** -/
theorem blocks_lbG (D : Nat → Bool) (bm : Nat → Nat) (n a b c w0 : Nat) (Gs : List (Prod Nat (Prod (Nat → Nat) (Nat → Nat))))
    (hb : ∀ j, j < n → D j = true → bm j < a + 2 + b + 4) (hok : okG3 D bm n (a + 2 + b + 4) Gs)
    (hc1 : 0 < c) (hc2 : c < 5) (sz : ∀ k, k < a + 2 + b + 4 → md 5 (fibN D bm (fun _ => 1) n k) = c)
    (hf : ComputesG n w0 Gs) : ch5 (a + 2 + b + 4) b (Gs.length + 1) := by
  have r := mod6_mod2_lb a b (w0 + csum Gs) (Gs.map (trG D bm n)) (restrictG D bm n _ c w0 Gs hb hok hc1 hc2 sz hf)
  rw [len_map] at r
  exact r

end LibAccGenBlocks

#print axioms LibAccGenBlocks.md6_3x
#print axioms LibAccGenBlocks.par_G
#print axioms LibAccGenBlocks.gate_G
#print axioms LibAccGenBlocks.add6
#print axioms LibAccGenBlocks.gs_G
#print axioms LibAccGenBlocks.restrictG
#print axioms LibAccGenBlocks.blocks_lbG
