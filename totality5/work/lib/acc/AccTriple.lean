import lib.acc.AccFormTab
/-
  lib/acc/AccTriple.lean — T46 shared library, P vs NP cell 5' (round 309, wall W50 attack (b')). Mixed bottom gates.
  A mixed depth-2 MOD_6 formula has top constant w0 and gates (w, k, S) with k ∈ {2, 3, 6}: gate value gv k |S ∩ x|
  = [|S ∩ x| ≢ 0 mod k], output [w0 + Σ w·gate ≢ 0 mod 6] (ComputesM: it computes MOD_5). Triple restriction:
  x_j = y_{⌊j/3⌋} on n = 3m bits. If every MOD_3 / MOD_6 gate set is a union of the triples {3j, 3j+1, 3j+2} (okG), then
  MOD_3 gates become 0, MOD_6 gates become parities of y, MOD_2 gates stay parities, and |x| = 3|y| keeps MOD_5
  (3 is invertible mod 5): restrict gives a MOD_6 ∘ MOD_2 formula on m bits computing MOD_5 (AccFormTab model), and
  mixed_lb: C(m, b + i) ≤ (s + 1)^2 + 1 for some i ∈ {1..4} when m = a + b + 6.
    gv, gsM, vM, ComputesM, emb, dv3, sw_acongr, sw3, tri, blk, tri_blk, md2_sw, gv2, gv3, gv6, gk, okG, tr,
    gate_tr, gs_tr, tri_one, md5_3, restrict, mixed_lb
  Lean 4 core only, proofs by hand, no axioms.
-/
namespace LibAccTriple
open LibMod
open LibAccMod2Affine (sw)
open LibAccFormTab (ind gsum Computes5 sw_scale ch5 len_map mod6_mod2_lb)

/-- [c ≢ 0 mod k]. -/
def gv (k c : Nat) : Nat := cond (Nat.beq (md k c) 0) 0 1

def gsM (n : Nat) (x : Nat → Bool) : List (Prod Nat (Prod Nat (Nat → Bool))) → Nat
  | [] => 0
  | g :: Gs => g.1 * gv g.2.1 (sw (ind g.2.2) x n) + gsM n x Gs

def vM (n w0 : Nat) (Gs : List (Prod Nat (Prod Nat (Nat → Bool)))) (x : Nat → Bool) : Nat := w0 + gsM n x Gs

def ComputesM (n w0 : Nat) (Gs : List (Prod Nat (Prod Nat (Nat → Bool)))) : Prop :=
  ∀ x : Nat → Bool, Nat.beq (md 6 (vM n w0 Gs x)) 0 = Nat.beq (md 5 (sw (fun _ => 1) x n)) 0

/-- x_j = y_{⌊j/3⌋}. -/
def emb (y : Nat → Bool) (j : Nat) : Bool := y (dv 3 j)

theorem dv3 (m r : Nat) (hr : r < 3) : dv 3 (3 * m + r) = m := (md_unique hr rfl).2

theorem sw_acongr (a b : Nat → Nat) (x : Nat → Bool) : ∀ n, (∀ k, k < n → a k = b k) → sw a x n = sw b x n
  | 0, _ => rfl
  | n + 1, h => by
    show sw a x n + cond (x n) (a n) 0 = sw b x n + cond (x n) (b n) 0
    rw [sw_acongr a b x n (fun k hk => h k (Nat.lt_succ_of_lt hk)), h n (Nat.lt_succ_self n)]

def tri (a : Nat → Nat) (j : Nat) : Nat := a (3 * j) + a (3 * j + 1) + a (3 * j + 2)

theorem sw3 (a : Nat → Nat) (y : Nat → Bool) : ∀ m, sw a (emb y) (3 * m) = sw (tri a) y m
  | 0 => rfl
  | m + 1 => by
    rw [show 3 * (m + 1) = 3 * m + 2 + 1 by lib_nat]
    show sw a (emb y) (3 * m + 2) + cond (emb y (3 * m + 2)) (a (3 * m + 2)) 0 = sw (tri a) y m + cond (y m) (tri a m) 0
    rw [show 3 * m + 2 = 3 * m + 1 + 1 by lib_nat]
    show sw a (emb y) (3 * m + 1) + cond (emb y (3 * m + 1)) (a (3 * m + 1)) 0 + cond (emb y (3 * m + 1 + 1)) (a (3 * m + 1 + 1)) 0 = _
    rw [show 3 * m + 1 = 3 * m + 0 + 1 by lib_nat]
    show sw a (emb y) (3 * m + 0) + cond (emb y (3 * m + 0)) (a (3 * m + 0)) 0 + cond (emb y (3 * m + 0 + 1)) (a (3 * m + 0 + 1)) 0
      + cond (emb y (3 * m + 0 + 1 + 1)) (a (3 * m + 0 + 1 + 1)) 0 = _
    have e0 : emb y (3 * m + 0) = y m := congrArg y (dv3 m 0 (by decide))
    have e1 : emb y (3 * m + 0 + 1) = y m := congrArg y (dv3 m 1 (by decide))
    have e2 : emb y (3 * m + 0 + 1 + 1) = y m := congrArg y (dv3 m 2 (by decide))
    rw [e0, e1, e2, show 3 * m + 0 = 3 * m by rfl, sw3 a y m]
    show _ = sw (tri a) y m + cond (y m) (a (3 * m) + a (3 * m + 1) + a (3 * m + 2)) 0
    cases y m
    · show sw (tri a) y m + 0 + 0 + 0 = sw (tri a) y m + 0; rfl
    · show sw (tri a) y m + a (3 * m) + a (3 * m + 0 + 1) + a (3 * m + 0 + 1 + 1) = sw (tri a) y m + (a (3 * m) + a (3 * m + 1) + a (3 * m + 2))
      rw [show 3 * m + 0 + 1 = 3 * m + 1 by rfl, show 3 * m + 0 + 1 + 1 = 3 * m + 2 by rfl]
      lib_nat

/-- S is a union of the first m triples. -/
def blk (m : Nat) (S : Nat → Bool) : Prop := ∀ j, j < m → S (3 * j + 1) = S (3 * j) ∧ S (3 * j + 2) = S (3 * j)

theorem tri_blk (m : Nat) (S : Nat → Bool) (h : blk m S) :
    ∀ j, j < m → tri (ind S) j = 3 * ind (fun j => S (3 * j)) j := by
  intro j hj
  show ind S (3 * j) + ind S (3 * j + 1) + ind S (3 * j + 2) = 3 * ind S (3 * j)
  show cond (S (3 * j)) 1 0 + cond (S (3 * j + 1)) 1 0 + cond (S (3 * j + 2)) 1 0 = 3 * cond (S (3 * j)) 1 0
  rw [(h j hj).1, (h j hj).2]
  cases S (3 * j) <;> rfl

theorem md2_sw (c : Nat → Nat) (y : Nat → Bool) : ∀ m, md 2 (sw c y m) = md 2 (sw (fun j => md 2 (c j)) y m)
  | 0 => rfl
  | m + 1 => by
    show md 2 (sw c y m + cond (y m) (c m) 0) = md 2 (sw (fun j => md 2 (c j)) y m + cond (y m) (md 2 (c m)) 0)
    rw [md_add (by decide : 0 < 2), md2_sw c y m, ← md_add (by decide : 0 < 2)]
    cases y m
    · rfl
    · show md 2 (sw _ y m + c m) = md 2 (sw _ y m + md 2 (c m))
      rw [md_add_r (by decide : 0 < 2)]

theorem gv2 (c : Nat) : gv 2 c = md 2 c := by
  show cond (Nat.beq (md 2 c) 0) 0 1 = md 2 c
  have hl := md_lt (by decide : 0 < 2) c
  generalize md 2 c = r at hl
  match r, hl with
  | 0, _ => rfl
  | 1, _ => rfl
  | k + 2, hk => exact absurd hk (fun e => Nat.not_lt_zero k (Nat.lt_of_add_lt_add_right (show k + 2 < 0 + 2 from e)))

theorem gv3 (L : Nat) : gv 3 (3 * L) = 0 := by
  show cond (Nat.beq (md 3 (3 * L)) 0) 0 1 = 0
  rw [show 3 * L = 0 + 3 * L by lib_nat, md_add_mul (by decide : 0 < 3)]; rfl

theorem gv6 (L : Nat) : gv 6 (3 * L) = md 2 L := by
  show cond (Nat.beq (md 6 (3 * L)) 0) 0 1 = md 2 L
  have e : 3 * L = 3 * md 2 L + 6 * dv 2 L := by
    conv => lhs; rw [spec 2 L]
    lib_nat
  rw [e, md_add_mul (by decide : 0 < 6)]
  have hl := md_lt (by decide : 0 < 2) L
  generalize md 2 L = r at hl
  match r, hl with
  | 0, _ => rfl
  | 1, _ => rfl
  | k + 2, hk => exact absurd hk (fun e => Nat.not_lt_zero k (Nat.lt_of_add_lt_add_right (show k + 2 < 0 + 2 from e)))

/-- allowed gate kinds; MOD_3 and MOD_6 gate sets are unions of triples. -/
def gk (m k : Nat) (S : Nat → Bool) : Prop := k = 2 ∨ ((k = 3 ∨ k = 6) ∧ blk m S)

def okG (m : Nat) : List (Prod Nat (Prod Nat (Nat → Bool))) → Prop
  | [] => True
  | g :: Gs => gk m g.2.1 g.2.2 ∧ okG m Gs

/-- the restricted gate. -/
def tr (g : Prod Nat (Prod Nat (Nat → Bool))) : Prod Nat (Nat → Bool) :=
  cond (Nat.beq g.2.1 2) (g.1, fun j => Nat.beq (md 2 (tri (ind g.2.2) j)) 1)
    (cond (Nat.beq g.2.1 3) (0, fun _ => false) (g.1, fun j => g.2.2 (3 * j)))

theorem md2_ind (t : Nat) : md 2 t = ind (fun _ => Nat.beq (md 2 t) 1) 0 := by
  show md 2 t = cond (Nat.beq (md 2 t) 1) 1 0
  have hl := md_lt (by decide : 0 < 2) t
  generalize md 2 t = r at hl
  match r, hl with
  | 0, _ => rfl
  | 1, _ => rfl
  | k + 2, hk => exact absurd hk (fun e => Nat.not_lt_zero k (Nat.lt_of_add_lt_add_right (show k + 2 < 0 + 2 from e)))

theorem gate_tr (m : Nat) (y : Nat → Bool) (w k : Nat) (S : Nat → Bool) (h : gk m k S) :
    w * gv k (sw (ind S) (emb y) (3 * m)) = (tr (w, k, S)).1 * md 2 (sw (ind (tr (w, k, S)).2) y m) := by
  rw [sw3]
  match h with
  | Or.inl e =>
    subst e
    show w * gv 2 (sw (tri (ind S)) y m) = w * md 2 (sw (ind (fun j => Nat.beq (md 2 (tri (ind S) j)) 1)) y m)
    rw [gv2, md2_sw, sw_acongr (fun j => md 2 (tri (ind S) j)) (ind (fun j => Nat.beq (md 2 (tri (ind S) j)) 1)) y m
      (fun j _ => md2_ind (tri (ind S) j))]
  | Or.inr ⟨Or.inl e, hb⟩ =>
    subst e
    show w * gv 3 (sw (tri (ind S)) y m) = 0 * md 2 (sw (ind (fun _ => false)) y m)
    rw [sw_acongr (tri (ind S)) (fun j => 3 * ind (fun j => S (3 * j)) j) y m (tri_blk m S hb), sw_scale, gv3,
      Nat.mul_zero, Nat.zero_mul]
  | Or.inr ⟨Or.inr e, hb⟩ =>
    subst e
    show w * gv 6 (sw (tri (ind S)) y m) = w * md 2 (sw (ind (fun j => S (3 * j))) y m)
    rw [sw_acongr (tri (ind S)) (fun j => 3 * ind (fun j => S (3 * j)) j) y m (tri_blk m S hb), sw_scale, gv6]

theorem gs_tr (m : Nat) (y : Nat → Bool) : ∀ Gs, okG m Gs → gsM (3 * m) (emb y) Gs = gsum m y (Gs.map tr)
  | [], _ => rfl
  | g :: Gs, ⟨hg, hs⟩ => by
    show g.1 * gv g.2.1 (sw (ind g.2.2) (emb y) (3 * m)) + gsM (3 * m) (emb y) Gs
      = (tr g).1 * md 2 (sw (ind (tr g).2) y m) + gsum m y (Gs.map tr)
    rw [gate_tr m y g.1 g.2.1 g.2.2 hg, gs_tr m y Gs hs]

theorem tri_one (m : Nat) (y : Nat → Bool) : sw (fun _ => 1) (emb y) (3 * m) = 3 * sw (fun _ => 1) y m := by
  rw [sw3, sw_acongr (tri (fun _ => 1)) (fun _ => 3 * 1) y m (fun _ _ => rfl), sw_scale]

theorem md5_3 (c : Nat) : Nat.beq (md 5 (3 * c)) 0 = Nat.beq (md 5 c) 0 := by
  rw [md_mul (by decide : 0 < 5)]
  have hl := md_lt (by decide : 0 < 5) c
  generalize md 5 c = r at hl
  match r, hl with
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl
  | 4, _ => rfl
  | k + 5, hk => exact absurd hk (fun e => Nat.not_lt_zero k (Nat.lt_of_add_lt_add_right (show k + 5 < 0 + 5 from e)))

/-- **Triple restriction: a mixed formula computing MOD_5 on 3m bits becomes a MOD_6 ∘ MOD_2 formula on m bits.** -/
theorem restrict (m w0 : Nat) (Gs : List (Prod Nat (Prod Nat (Nat → Bool)))) (hok : okG m Gs)
    (hf : ComputesM (3 * m) w0 Gs) : Computes5 m w0 (Gs.map tr) := by
  intro y
  have r := hf (emb y)
  show Nat.beq (md 6 (w0 + gsum m y (Gs.map tr))) 0 = _
  rw [← gs_tr m y Gs hok, ← md5_3, ← tri_one]
  exact r

/-- **Mixed lower bound: if the MOD_3 / MOD_6 gate sets are unions of triples, C(m, b + i) ≤ (s + 1)^2 + 1.** -/
theorem mixed_lb (a b w0 : Nat) (Gs : List (Prod Nat (Prod Nat (Nat → Bool)))) (hok : okG (a + 2 + b + 4) Gs)
    (hf : ComputesM (3 * (a + 2 + b + 4)) w0 Gs) : ch5 (a + 2 + b + 4) b (Gs.length + 1) := by
  have r := mod6_mod2_lb a b w0 (Gs.map tr) (restrict _ w0 Gs hok hf)
  rw [len_map] at r
  exact r

end LibAccTriple

#print axioms LibAccTriple.dv3
#print axioms LibAccTriple.sw_acongr
#print axioms LibAccTriple.sw3
#print axioms LibAccTriple.tri_blk
#print axioms LibAccTriple.md2_sw
#print axioms LibAccTriple.gv2
#print axioms LibAccTriple.gv3
#print axioms LibAccTriple.gv6
#print axioms LibAccTriple.md2_ind
#print axioms LibAccTriple.gate_tr
#print axioms LibAccTriple.gs_tr
#print axioms LibAccTriple.tri_one
#print axioms LibAccTriple.md5_3
#print axioms LibAccTriple.restrict
#print axioms LibAccTriple.mixed_lb
