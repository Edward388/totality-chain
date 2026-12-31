/-
  lib/acc/AccF2OrthDim.lean — T46 shared library, P vs NP cell 5' (round 1379, ladder Z3 for zs4_z2). The dimension bound
  for self-orthogonal binary codes: if V 0, ..., V (k-1) in {0,1}^N are independent (LibAccF2Perp.Indep) and pairwise
  orthogonal including each with itself (SelfOrth), then 2^k * 2^k <= 2^N, hence k + k <= N (orth_dim, orth_dim2).
  Proof: the 2^k combinations comb k c V are pairwise different below N (independence) and all orthogonal to every
  V j (self-orthogonality), so they inject into the set of x orthogonal to all V j, whose size is 2^(N-k)
  (AccF2Perp.perp_count). The injection is a count over the cube list: each vector agrees below N with exactly one
  element of allB N (agree_one). Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccF2Perp
namespace LibAccF2OrthDim
set_option autoImplicit false
open LibAccF2Enum (fsum fsum_app fsum_map fsum_congr fsum_add upd allB dot dot_agree upd_lt upd_self len_allB)
open LibAccF2Perp (comb syn dot_xor dot_and dot_zero dot_congr2 bilin fsum_swap zeroB zeroB_t zeroB_f zeroB_of Indep
  perp_count)

/-- x and y agree below N. -/
def agreeB (N : Nat) (x y : Nat → Bool) : Bool := zeroB N (fun i => xor (x i) (y i))

theorem agree_t {N : Nat} {x y : Nat → Bool} (h : agreeB N x y = true) : ∀ i, i < N → x i = y i := fun i hi => by
  have := zeroB_t _ N h i hi
  revert this; cases x i <;> cases y i <;> intro e <;> first | rfl | exact nomatch e

theorem agree_of {N : Nat} {x y : Nat → Bool} (h : ∀ i, i < N → x i = y i) : agreeB N x y = true :=
  zeroB_of _ N (fun i hi => by show xor (x i) (y i) = false; rw [h i hi]; cases y i <;> rfl)

theorem zeroB_ag : ∀ m (s t : Nat → Bool), (∀ i, i < m → s i = t i) → zeroB m s = zeroB m t
  | 0, _, _, _ => rfl
  | m + 1, s, t, h => by
    show (!s m && zeroB m s) = (!t m && zeroB m t)
    rw [h m (Nat.lt_succ_self m), zeroB_ag m s t (fun i hi => h i (Nat.lt_succ_of_lt hi))]

theorem agree_upd (N : Nat) (b : Bool) (x y : Nat → Bool) :
    agreeB (N + 1) (upd N b x) y = (!(xor b (y N)) && agreeB N x y) := by
  show (!(xor (upd N b x N) (y N)) && zeroB N (fun i => xor (upd N b x i) (y i))) = _
  rw [upd_self, zeroB_ag N (fun i => xor (upd N b x i) (y i)) (fun i => xor (x i) (y i))
    (fun i hi => by show xor (upd N b x i) (y i) = xor (x i) (y i); rw [upd_lt N b x i hi])]
  rfl

/-- each vector agrees below N with exactly one element of the cube list. -/
theorem agree_one (y : Nat → Bool) : ∀ N, fsum (allB N) (fun x => cond (agreeB N x y) 1 0) = 1
  | 0 => rfl
  | N + 1 => by
    show fsum ((allB N).map (upd N false) ++ (allB N).map (upd N true)) (fun x => cond (agreeB (N + 1) x y) 1 0) = 1
    rw [fsum_app, fsum_map, fsum_map]
    have e1 : ∀ x, cond (agreeB (N + 1) (upd N false x) y) 1 0 = cond (!(xor false (y N))) 1 0 * cond (agreeB N x y) 1 0 :=
      fun x => by rw [agree_upd]; cases (!(xor false (y N))) <;> cases agreeB N x y <;> rfl
    have e2 : ∀ x, cond (agreeB (N + 1) (upd N true x) y) 1 0 = cond (!(xor true (y N))) 1 0 * cond (agreeB N x y) 1 0 :=
      fun x => by rw [agree_upd]; cases (!(xor true (y N))) <;> cases agreeB N x y <;> rfl
    rw [fsum_congr _ _ _ e1, fsum_congr _ _ _ e2, LibAccF2Perp.fsum_mul_l, LibAccF2Perp.fsum_mul_l, agree_one y N]
    cases y N <;> rfl

theorem dot_comm (a b : Nat → Bool) : ∀ N, dot N a b = dot N b a
  | 0 => rfl
  | N + 1 => by
    show xor (dot N a b) (a N && b N) = xor (dot N b a) (b N && a N)
    rw [dot_comm a b N]; cases a N <;> cases b N <;> rfl

/-- dot is linear in the first argument too. -/
theorem dot_xor1 (c d w : Nat → Bool) (k : Nat) :
    dot k (fun j => xor (c j) (d j)) w = xor (dot k c w) (dot k d w) := by
  rw [dot_comm _ w k, dot_xor w c d k, dot_comm w c k, dot_comm w d k]

theorem comb_xor (k : Nat) (c d : Nat → Bool) (V : Nat → Nat → Bool) (i : Nat) :
    comb k (fun j => xor (c j) (d j)) V i = xor (comb k c V i) (comb k d V i) := dot_xor1 c d (fun j => V j i) k

/-- pairwise orthogonal, including each vector with itself. -/
def SelfOrth (N k : Nat) (V : Nat → Nat → Bool) : Prop := ∀ i j, i < k → j < k → dot N (V i) (V j) = false

theorem dot_zero_l (w : Nat → Bool) : ∀ k (c : Nat → Bool), (∀ i, i < k → c i = false) → dot k c w = false
  | 0, _, _ => rfl
  | k + 1, c, h => by
    show xor (dot k c w) (c k && w k) = false
    rw [dot_zero_l w k c (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]; rfl

theorem dotz (c w : Nat → Bool) : ∀ m, (∀ i, i < m → w i = false) → dot m c w = false
  | 0, _ => rfl
  | m + 1, h => by
    show xor (dot m c w) (c m && w m) = false
    rw [dotz c w m (fun i hi => h i (Nat.lt_succ_of_lt hi)), h m (Nat.lt_succ_self m)]; cases c m <;> rfl

/-- combinations of a self-orthogonal family are orthogonal to every V j. -/
theorem syn_comb (N k : Nat) (V : Nat → Nat → Bool) (hS : SelfOrth N k V) (c : Nat → Bool) :
    zeroB k (syn N V (comb k c V)) = true := by
  apply zeroB_of
  intro j hj
  show dot N (comb k c V) (V j) = false
  rw [dot_comm, bilin]
  exact dotz c (syn N V (V j)) k (fun i hi => by show dot N (V j) (V i) = false; exact hS j i hj hi)

theorem fsum_le {A : Type} (f h : A → Nat) : ∀ l : List A, (∀ a, f a ≤ h a) → fsum l f ≤ fsum l h
  | [], _ => Nat.le_refl 0
  | a :: l, e => Nat.add_le_add (e a) (fsum_le f h l e)

theorem fsum_zero_or {A : Type} (f : A → Nat) : ∀ l : List A, fsum l f = 0 ∨ Exists fun a => f a ≠ 0
  | [] => Or.inl rfl
  | a :: l => by
    cases e : f a with
    | succ m => exact Or.inr ⟨a, by rw [e]; exact fun h => Nat.noConfusion h⟩
    | zero =>
      cases fsum_zero_or f l with
      | inl h => exact Or.inl (by show f a + fsum l f = 0; rw [e, h])
      | inr h => exact Or.inr h

theorem cond_ne {b : Bool} (h : cond b 1 0 ≠ 0) : b = true := by
  cases b with
  | true => rfl
  | false => exact absurd rfl h

/-- per x: the number of c whose combination agrees with x is at most [x is orthogonal to all V j]. -/
theorem per_x (N k : Nat) (V : Nat → Nat → Bool) (hI : Indep N k V) (hS : SelfOrth N k V) (x : Nat → Bool) :
    fsum (allB k) (fun c => cond (agreeB N x (comb k c V)) 1 0) ≤ cond (zeroB k (syn N V x)) 1 0 := by
  cases fsum_zero_or (fun c => cond (agreeB N x (comb k c V)) 1 0) (allB k) with
  | inl h => rw [h]; exact Nat.zero_le _
  | inr h =>
    have ⟨c0, hc0⟩ := h
    have a0 := agree_t (cond_ne hc0)
    -- x is orthogonal to every V j
    have hz : zeroB k (syn N V x) = true := by
      have e := syn_comb N k V hS c0
      rw [← e]
      exact zeroB_ag k _ _ (fun j _ => by
        show dot N x (V j) = dot N (comb k c0 V) (V j)
        exact dot_agree (V j) N x (comb k c0 V) a0)
    rw [hz]
    calc fsum (allB k) (fun c => cond (agreeB N x (comb k c V)) 1 0)
        ≤ fsum (allB k) (fun c => cond (agreeB k c c0) 1 0) := fsum_le _ _ _ (fun c => by
          cases e : agreeB N x (comb k c V) with
          | false => exact Nat.zero_le _
          | true =>
            have a1 := agree_t e
            have hc : ∀ j, j < k → c j = c0 j := by
              have z := hI (fun j => xor (c j) (c0 j)) (fun i hi => by
                rw [comb_xor, ← a1 i hi, ← a0 i hi]; cases x i <;> rfl)
              intro j hj
              have := z j hj
              revert this; cases c j <;> cases c0 j <;> intro e' <;> first | rfl | exact nomatch e'
            rw [agree_of hc]; exact Nat.le_refl _)
      _ = 1 := agree_one c0 k

/-- **the dimension bound**: 2^k * 2^k <= 2^N. -/
theorem orth_dim (N k : Nat) (V : Nat → Nat → Bool) (hI : Indep N k V) (hS : SelfOrth N k V) :
    2 ^ k * 2 ^ k ≤ 2 ^ N := by
  have hP := perp_count N k V hI
  have hlow : 2 ^ k ≤ fsum (allB N) (fun x => cond (zeroB k (syn N V x)) 1 0) := by
    calc 2 ^ k = fsum (allB k) (fun _ => 1) := (len_allB k).symm
      _ = fsum (allB k) (fun c => fsum (allB N) (fun x => cond (agreeB N x (comb k c V)) 1 0)) :=
          fsum_congr _ _ _ (fun c => (agree_one (comb k c V) N).symm)
      _ = fsum (allB N) (fun x => fsum (allB k) (fun c => cond (agreeB N x (comb k c V)) 1 0)) :=
          (fsum_swap (fun x c => cond (agreeB N x (comb k c V)) 1 0) (allB k) (allB N)).symm
      _ ≤ fsum (allB N) (fun x => cond (zeroB k (syn N V x)) 1 0) := fsum_le _ _ _ (per_x N k V hI hS)
  rw [← hP]
  exact Nat.mul_le_mul_left _ hlow

theorem two_pow_pos : ∀ a, 1 ≤ 2 ^ a
  | 0 => Nat.le_refl 1
  | a + 1 => Nat.le_trans (two_pow_pos a) (by show 2 ^ a ≤ 2 ^ a * 2; exact Nat.le_mul_of_pos_right _ (by decide))

theorem pow_le_inv : ∀ a b : Nat, 2 ^ a ≤ 2 ^ b → a ≤ b
  | 0, _, _ => Nat.zero_le _
  | a + 1, 0, h => by
    have h2 : 2 ≤ 2 ^ (a + 1) := by
      show 2 ≤ 2 ^ a * 2
      have := Nat.mul_le_mul_right 2 (two_pow_pos a)
      rw [Nat.one_mul] at this; exact this
    exact absurd (Nat.le_trans h2 h) (by decide)
  | a + 1, b + 1, h => by
    have h' : 2 ^ a * 2 ≤ 2 ^ b * 2 := h
    exact Nat.succ_le_succ (pow_le_inv a b (half _ _ h'))
where
  half : ∀ x y : Nat, x * 2 ≤ y * 2 → x ≤ y
    | 0, _, _ => Nat.zero_le _
    | _ + 1, 0, h => absurd h (fun h' => Nat.not_succ_le_zero _ h')
    | x + 1, y + 1, h => Nat.succ_le_succ (half x y (by
        have e1 : (x + 1) * 2 = (x * 2).succ.succ := by lib_nat
        have e2 : (y + 1) * 2 = (y * 2).succ.succ := by lib_nat
        have h' : (x * 2).succ.succ ≤ (y * 2).succ.succ := e1 ▸ e2 ▸ h
        exact Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ h')))

/-- **2k <= N**. -/
theorem orth_dim2 (N k : Nat) (V : Nat → Nat → Bool) (hI : Indep N k V) (hS : SelfOrth N k V) : k + k ≤ N := by
  have h := orth_dim N k V hI hS
  rw [pw_add k k] at h
  exact pow_le_inv _ _ h
where
  pw_add (a : Nat) : ∀ b, 2 ^ a * 2 ^ b = 2 ^ (a + b)
    | 0 => Nat.mul_one _
    | b + 1 => by
      show 2 ^ a * (2 ^ b * 2) = 2 ^ (a + b) * 2
      rw [← pw_add a b]
      generalize 2 ^ a = p; generalize 2 ^ b = q; lib_nat

end LibAccF2OrthDim

#print axioms LibAccF2OrthDim.agree_t
#print axioms LibAccF2OrthDim.agree_of
#print axioms LibAccF2OrthDim.zeroB_ag
#print axioms LibAccF2OrthDim.agree_upd
#print axioms LibAccF2OrthDim.agree_one
#print axioms LibAccF2OrthDim.dot_comm
#print axioms LibAccF2OrthDim.dot_xor1
#print axioms LibAccF2OrthDim.comb_xor
#print axioms LibAccF2OrthDim.dotz
#print axioms LibAccF2OrthDim.syn_comb
#print axioms LibAccF2OrthDim.fsum_le
#print axioms LibAccF2OrthDim.fsum_zero_or
#print axioms LibAccF2OrthDim.cond_ne
#print axioms LibAccF2OrthDim.per_x
#print axioms LibAccF2OrthDim.orth_dim
#print axioms LibAccF2OrthDim.two_pow_pos
#print axioms LibAccF2OrthDim.pow_le_inv
#print axioms LibAccF2OrthDim.orth_dim2

#print axioms LibAccF2OrthDim.dot_zero_l
