/-
  ym/VTrunc — T45, G56e-4b5f (a): the antidiagonals of the n×n box, truncated or not, all have the A_L(M) form.
  B(e,f) = co(L1,e)co(L1,f) − co(L0,e)co(L2,f) (the summand of VAnti.gap_anti, zero outside the box).
      peel_box :  F zero outside [0, L+c] ⇒ anti_{L+2c} F = anti_L (F(c+·, c+·))
      anti_box :  for T + 1 < 2n there is L (depending on T and n only) with
                  anti_T B = 4·y^{2M²}·VXL.AL (y²) L M,   M = j + 1 + T,  L ≤ T;
      anti_top :  anti_{2n'+1} B = 0 for n = n' + 1.
  Lean 4 core only, no axioms.
-/
import ym.VAnti
import ym.VPhiZ
import lib.NatLe

namespace VTrunc

open YMChain LinkIntegral SU2Char HeatPair

variable {R : Type} (K : DetChain.CRing R)

theorem peel_box (L : Nat) : ∀ (c : Nat) (F : Nat → Nat → R),
    (∀ i k, (L + c + 1 ≤ i ∨ L + c + 1 ≤ k) → F i k = K.zero) →
    anti K F (L + 2 * c) = anti K (fun i k => F (c + i) (c + k)) L
  | 0, F, _ => anti_ext K _ _ (fun i k => by rw [Nat.zero_add, Nat.zero_add]) L
  | c + 1, F, hz => by
    rw [show L + 2 * (c + 1) = L + 2 * c + 1 + 1 by lib_nat, ThetaDup.anti_peel2,
      hz 0 (L + 2 * c + 1 + 1) (Or.inr (by show L + (c + 1) + 1 ≤ L + 2 * c + 1 + 1; lib_nat_le)),
      hz (L + 2 * c + 1 + 1) 0 (Or.inl (by show L + (c + 1) + 1 ≤ L + 2 * c + 1 + 1; lib_nat_le)),
      peel_box L c (fun j k => F (j + 1) (k + 1)) (fun i k h => hz (i + 1) (k + 1) (by
        cases h with
        | inl h => exact Or.inl (by rw [show L + (c + 1) + 1 = L + c + 1 + 1 by lib_nat]; exact Nat.succ_le_succ h)
        | inr h => exact Or.inr (by rw [show L + (c + 1) + 1 = L + c + 1 + 1 by lib_nat]; exact Nat.succ_le_succ h)))]
    rw [show K.add K.zero K.zero = K.zero from K.zero_add _, K.zero_add]
    exact anti_ext K _ _ (fun i k => by
      show F (c + i + 1) (c + k + 1) = F (c + 1 + i) (c + 1 + k)
      rw [show c + i + 1 = c + 1 + i by lib_nat, show c + k + 1 = c + 1 + k by lib_nat]) L

/-- the box summand -/
def B (a : Nat → R) (n j k : Nat) : R :=
  K.add (K.mul (co K (ListRow.listF (fun e => a (2 * e + 1)) 0 n) j) (co K (ListRow.listF (fun e => a (2 * e + 1)) 0 n) k))
    (K.neg (K.mul (co K (ListRow.listF (fun e => a (2 * e)) 0 n) j) (co K (ListRow.listF (fun e => a (2 * e + 2)) 0 n) k)))

theorem co_in (Z : Nat → R) (n i : Nat) (h : i < n) : co K (ListRow.listF Z 0 n) i = Z i := by
  rw [ListRow.co_listF K Z n 0 i h, Nat.zero_add]

theorem co_out (Z : Nat → R) (n i : Nat) (h : n ≤ i) : co K (ListRow.listF Z 0 n) i = K.zero :=
  ThetaDup2.co_ge' K _ i (by rw [ThetaDup2.len_listF']; exact h)

theorem B_in (a : Nat → R) (n j k : Nat) (hj : j < n) (hk : k < n) :
    B K a n j k = K.add (K.mul (a (2 * j + 1)) (a (2 * k + 1))) (K.neg (K.mul (a (2 * j)) (a (2 * k + 2)))) := by
  unfold B
  rw [co_in K _ n j hj, co_in K _ n k hk, co_in K _ n j hj, co_in K _ n k hk]

theorem B_out (a : Nat → R) (n j k : Nat) (h : n ≤ j ∨ n ≤ k) : B K a n j k = K.zero := by
  unfold B
  cases h with
  | inl h => rw [co_out K _ n j h, co_out K _ n j h]; lib_ring
  | inr h => rw [co_out K _ n k h, co_out K _ n k h]; lib_ring

theorem P_eq (y : R) (j e f : Nat) :
    K.add (K.mul ((fun i => VFourG.g K y (j + i)) (2 * e + 1)) ((fun i => VFourG.g K y (j + i)) (2 * f + 1)))
      (K.neg (K.mul ((fun i => VFourG.g K y (j + i)) (2 * e)) ((fun i => VFourG.g K y (j + i)) (2 * f + 2))))
      = VAntiT.P K y j e f := rfl

theorem dist_shift : ∀ c i k, CgSplit.dist (c + i) (c + k) = CgSplit.dist i k
  | 0, i, k => by rw [Nat.zero_add, Nat.zero_add]
  | c + 1, i, k => by
    rw [show c + 1 + i = c + i + 1 by lib_nat, show c + 1 + k = c + k + 1 by lib_nat]
    exact dist_shift c i k

/-- the antidiagonal of the shifted box: L + 1 entries, all inside -/
theorem anti_val (y : R) (j L c : Nat) :
    anti K (fun i k => VAntiT.P K y j (c + i) (c + k)) L
      = K.mul (K.mul (cN K 4) (pwR K y (2 * ((j + 1 + (L + 2 * c)) * (j + 1 + (L + 2 * c))))))
          (VXL.AL K (pwR K y 2) L (j + 1 + (L + 2 * c))) := by
  rw [← VPhiZ.sum_phi]
  have h1 : anti K (fun i k => VAntiT.P K y j (c + i) (c + k)) L
      = anti K (fun i k => K.mul ((fun s => K.mul (cN K 4) (pwR K y (2 * ((j + 1 + (s + 2 * c)) * (j + 1 + (s + 2 * c)))))) (i + k))
          ((fun a s => K.add (VPair.phi K y (j + 1 + (s + 2 * c)) (CgSplit.dist (2 * a) s))
            (K.neg (VPair.phi K y (j + 1 + (s + 2 * c)) (CgSplit.dist (2 * a) (s + 1))))) i (i + k))) L :=
    anti_ext K _ _ (fun i k => by
      have e := VPairD.pair_dist K y j (c + i) (c + k)
      rw [show c + i + (c + k) = i + k + 2 * c by lib_nat,
        show CgSplit.dist (c + i) (c + k) = CgSplit.dist (2 * i) (i + k) by
          rw [← VAntiT.dist_two]; exact dist_shift c i k,
        show CgSplit.dist (c + i) (c + k + 1) = CgSplit.dist (2 * i) (i + k + 1) by
          rw [← VAntiT.dist_two', show c + k + 1 = c + (k + 1) by lib_nat]; exact dist_shift c i (k + 1)] at e
      exact e) L
  rw [h1, anti_diag K (fun s => K.mul (cN K 4) (pwR K y (2 * ((j + 1 + (s + 2 * c)) * (j + 1 + (s + 2 * c))))))
      (fun a b => (fun a s => K.add (VPair.phi K y (j + 1 + (s + 2 * c)) (CgSplit.dist (2 * a) s))
        (K.neg (VPair.phi K y (j + 1 + (s + 2 * c)) (CgSplit.dist (2 * a) (s + 1))))) a (a + b)) L,
    VAntiT.anti_sum K L (fun a s => K.add (VPair.phi K y (j + 1 + (s + 2 * c)) (CgSplit.dist (2 * a) s))
        (K.neg (VPair.phi K y (j + 1 + (s + 2 * c)) (CgSplit.dist (2 * a) (s + 1)))))]

theorem lt_or_ge' (a : Nat) : ∀ b, a < b ∨ b ≤ a := by
  induction a with
  | zero =>
    intro b
    cases b with
    | zero => exact Or.inr (Nat.le_refl 0)
    | succ b => exact Or.inl (Nat.succ_le_succ (Nat.zero_le b))
  | succ a ih =>
    intro b
    cases b with
    | zero => exact Or.inr (Nat.zero_le _)
    | succ b =>
      cases ih b with
      | inl h => exact Or.inl (Nat.succ_le_succ h)
      | inr h => exact Or.inr (Nat.succ_le_succ h)

theorem add_cancel_l : ∀ (i k l : Nat), i + k = i + l → k = l
  | 0, k, l, h => by rw [Nat.zero_add, Nat.zero_add] at h; exact h
  | i + 1, k, l, h => by
    have h' : i + k + 1 = i + l + 1 := by
      rw [show i + k + 1 = i + 1 + k by lib_nat, show i + l + 1 = i + 1 + l by lib_nat]; exact h
    exact add_cancel_l i k l (Nat.succ.inj h')

theorem le_cancel_l : ∀ (n a b : Nat), n + a ≤ n + b → a ≤ b
  | 0, a, b, h => by rw [Nat.zero_add, Nat.zero_add] at h; exact h
  | n + 1, a, b, h => by
    have h' : n + a + 1 ≤ n + b + 1 := by
      rw [show n + a + 1 = n + 1 + a by lib_nat, show n + b + 1 = n + 1 + b by lib_nat]; exact h
    exact le_cancel_l n a b (Nat.le_of_succ_le_succ h')

theorem anti_box (y : R) (n T : Nat) (hT : T + 1 + 1 ≤ 2 * n) :
    ∃ L, L ≤ T ∧ ∀ j, anti K (B K (fun i => VFourG.g K y (j + i)) n) T
      = K.mul (K.mul (cN K 4) (pwR K y (2 * ((j + 1 + T) * (j + 1 + T))))) (VXL.AL K (pwR K y 2) L (j + 1 + T)) := by
  cases lt_or_ge' T n with
  | inl hlt =>
    refine ⟨T, Nat.le_refl T, fun j => ?_⟩
    have e1 : anti K (B K (fun i => VFourG.g K y (j + i)) n) T = anti K (fun i k => VAntiT.P K y j (0 + i) (0 + k)) T :=
      VAntiT.anti_on K T _ _ (fun i k hik => by
        rw [B_in K _ n i k (Nat.lt_of_le_of_lt (by rw [← hik]; exact Nat.le_add_right i k) hlt)
          (Nat.lt_of_le_of_lt (by rw [← hik]; exact Nat.le_add_left k i) hlt), Nat.zero_add, Nat.zero_add]
        rfl)
    rw [e1]
    have e2 := anti_val K y j T 0
    rw [show T + 2 * 0 = T by lib_nat] at e2
    exact e2
  | inr hge =>
    match Nat.le.dest hge with
    | ⟨m, hm⟩ =>
      have h2 : m + 2 ≤ n := by
        have : n + (m + 2) ≤ n + n := by rw [show n + (m + 2) = n + m + 1 + 1 by lib_nat, hm, show n + n = 2 * n by lib_nat]; exact hT
        exact le_cancel_l n _ _ this
      match Nat.le.dest h2 with
      | ⟨L, hL⟩ =>
        refine ⟨L, by rw [← hm, ← hL]; lib_nat_le, fun j => ?_⟩
        have hT' : T = L + 2 * (m + 1) := by rw [← hm, ← hL]; lib_nat
        rw [hT', peel_box K L (m + 1) (B K (fun i => VFourG.g K y (j + i)) n) (fun i k h => B_out K _ n i k (by
          rw [show L + (m + 1) + 1 = n by rw [← hL]; lib_nat] at h; exact h))]
        have e1 : anti K (fun i k => B K (fun i => VFourG.g K y (j + i)) n (m + 1 + i) (m + 1 + k)) L
            = anti K (fun i k => VAntiT.P K y j (m + 1 + i) (m + 1 + k)) L :=
          VAntiT.anti_on K L _ _ (fun i k hik => by
            have hi : m + 1 + i < n := by rw [← hL, ← hik]; show m + 1 + i + 1 ≤ m + 2 + (i + k); lib_nat_le
            have hk : m + 1 + k < n := by rw [← hL, ← hik]; show m + 1 + k + 1 ≤ m + 2 + (i + k); lib_nat_le
            rw [B_in K _ n _ _ hi hk]
            rfl)
        rw [e1]
        exact anti_val K y j L (m + 1)

theorem anti_top (a : Nat → R) (n' : Nat) : anti K (B K a (n' + 1)) (n' + n' + 1) = K.zero := by
  rw [VAntiT.anti_on K _ _ (fun _ _ => K.zero) (fun i k hik => B_out K a _ i k (by
    cases lt_or_ge' i (n' + 1) with
    | inl hi =>
      match Nat.le.dest (Nat.le_of_succ_le_succ hi) with
      | ⟨r, hr⟩ =>
        have hk : k = r + n' + 1 := add_cancel_l i _ _ (show i + k = i + (r + n' + 1) by
          rw [hik, ← hr]; lib_nat)
        exact Or.inr (by rw [hk]; lib_nat_le)
    | inr hi => exact Or.inl hi))]
  exact anti_zero K _ (fun _ _ => rfl) _

end VTrunc

#print axioms VTrunc.lt_or_ge'
#print axioms VTrunc.add_cancel_l
#print axioms VTrunc.le_cancel_l
#print axioms VTrunc.peel_box
#print axioms VTrunc.co_in
#print axioms VTrunc.co_out
#print axioms VTrunc.B_in
#print axioms VTrunc.B_out
#print axioms VTrunc.anti_val
#print axioms VTrunc.dist_shift
#print axioms VTrunc.anti_box
#print axioms VTrunc.anti_top
