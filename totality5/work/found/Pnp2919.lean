/-
  T330 piece 2919. found/Pnp2919 -- cell 3, step C2e-3b: one long-division step read off the top bit of a sum.
  For words A, M of width W + 1 with val M = m < 2 ^ W and val A = v < 2 m, the sum addBits true A (notL M) is
  L0 ++ [c]. Its last bit (the top bit once the sum is turned over) is c = not [m <= v] (step_msb), and when m <= v
  the other bits give v - m (val L0 + m = v). So the register program reads the top bit of the turned-over sum to
  choose between v - m and v: this is red m v of Pnp2916 with no separate comparison.
    * val_snoc, split_last, revApp_snoc, step_msb.
  CIC dependence: none.
-/
import found.Pnp2917
import lib.Semi
namespace Found.Pnp2919
set_option autoImplicit false
open Found.Pnp20 (revApp)
open Found.Pnp2872 (addBits)
open Found.Pnp2873 (bv val cOut pow_succ2)
open Found.Pnp2917 (notL len_notL len_add val_lt sub_core sub_cout sub_val)

theorem val_snoc (c : Bool) : forall (L : List Bool), val (L ++ [c]) = val L + 2 ^ L.length * bv c
  | [] => by show bv c + 2 * 0 = 0 + 1 * bv c; rw [Nat.mul_zero, Nat.one_mul, Nat.add_zero, Nat.zero_add]
  | b :: L => by
    show bv b + 2 * val (L ++ [c]) = bv b + 2 * val L + 2 ^ (L.length + 1) * bv c
    rw [val_snoc c L, pow_succ2]
    generalize val L = a
    generalize 2 ^ L.length = p
    generalize bv b = x
    generalize bv c = y
    lib_nat

theorem split_last : forall (n : Nat) (L : List Bool), L.length = n + 1 ->
    Exists fun L0 : List Bool => Exists fun c : Bool => L = L0 ++ [c] /\ L0.length = n
  | _, [], h => Nat.noConfusion h
  | 0, [c], _ => ⟨[], c, rfl, rfl⟩
  | 0, _ :: _ :: _, h => Nat.noConfusion (Nat.succ.inj h)
  | n + 1, b :: L, h => by
    have ⟨L0, c, e, hl⟩ := split_last n L (Nat.succ.inj h)
    exact ⟨b :: L0, c, by rw [e]; rfl, congrArg (fun t => t + 1) hl⟩

theorem revApp_app : forall (L K a : List Bool), revApp (L ++ K) a = revApp K (revApp L a)
  | [], _, _ => rfl
  | b :: L, K, a => revApp_app L K (b :: a)

theorem revApp_snoc (L0 : List Bool) (c : Bool) : revApp (L0 ++ [c]) [] = c :: revApp L0 [] :=
  revApp_app L0 [c] []

theorem lt_cancel {a b c : Nat} (h : a + c < b + c) : a < b := Nat.lt_of_add_lt_add_right h

/-- **The top bit of the sum decides; the other bits are v - m.** -/
theorem step_msb (W : Nat) (A M : List Bool) (hA : A.length = W + 1) (hM : M.length = W + 1)
    (hm : val M < 2 ^ W) (hv : val A < val M + val M) :
    Exists fun L0 : List Bool => Exists fun c : Bool =>
      addBits true A (notL M) = L0 ++ [c] /\ L0.length = W /\ c = !(Nat.ble (val M) (val A)) /\
      (Nat.ble (val M) (val A) = true -> val L0 + val M = val A) := by
  have hl : A.length = (notL M).length := by rw [len_notL, hA, hM]
  have hS : (addBits true A (notL M)).length = W + 1 := (len_add true A (notL M) hl).trans hA
  have ⟨L0, c, e, h0⟩ := split_last W _ hS
  have hAM : A.length = M.length := hA.trans hM.symm
  have hv0 := val_snoc c L0
  rw [← e, h0] at hv0
  have hL0 := val_lt L0
  rw [h0] at hL0
  refine ⟨L0, c, e, h0, ?_, ?_⟩
  · cases hb : Nat.ble (val M) (val A) with
    | true =>
      have e1 := sub_val A M hAM (Nat.le_of_ble_eq_true hb)
      cases c with
      | false => rfl
      | true =>
        rw [hv0] at e1
        have h1 : val L0 + 2 ^ W * 1 + val M = val A := e1
        have h2 : 2 ^ W <= val L0 + 2 ^ W * 1 := by rw [Nat.mul_one]; exact Nat.le_add_left _ _
        have h3 : val A < val M + 2 ^ W := Nat.lt_of_lt_of_le hv (Nat.add_le_add_left (Nat.le_of_lt hm) _)
        rw [← h1, Nat.add_comm (val L0 + 2 ^ W * 1)] at h3
        exact absurd (Nat.lt_of_add_lt_add_left h3) (Nat.not_lt_of_le h2)
    | false =>
      have e1 := sub_core A M hAM
      rw [sub_cout A M hAM, hb, hA] at e1
      cases c with
      | true => rfl
      | false =>
        rw [hv0] at e1
        have h1 : val L0 + 2 ^ W * 0 + 2 ^ (W + 1) * 0 + val M = val A + 2 ^ (W + 1) := e1
        rw [Nat.mul_zero, Nat.mul_zero, Nat.add_zero, Nat.add_zero, pow_succ2] at h1
        have h2 : val L0 + val M < 2 ^ W + 2 ^ W := Nat.add_lt_add hL0 hm
        have h3 : 2 ^ W + 2 ^ W <= val A + 2 * 2 ^ W := by
          rw [Nat.two_mul]; exact Nat.le_add_left _ _
        rw [h1] at h2
        exact absurd (Nat.lt_of_lt_of_le h2 h3) (Nat.lt_irrefl _)
  · intro hb
    have e1 := sub_val A M hAM (Nat.le_of_ble_eq_true hb)
    rw [hv0] at e1
    cases c with
    | false =>
      have h1 : val L0 + 2 ^ W * 0 + val M = val A := e1
      rw [Nat.mul_zero, Nat.add_zero] at h1
      exact h1
    | true =>
      have h1 : val L0 + 2 ^ W * 1 + val M = val A := e1
      have h2 : 2 ^ W <= val L0 + 2 ^ W * 1 := by rw [Nat.mul_one]; exact Nat.le_add_left _ _
      have h3 : val A < val M + 2 ^ W := Nat.lt_of_lt_of_le hv (Nat.add_le_add_left (Nat.le_of_lt hm) _)
      rw [← h1, Nat.add_comm (val L0 + 2 ^ W * 1)] at h3
      exact absurd (Nat.lt_of_add_lt_add_left h3) (Nat.not_lt_of_le h2)

end Found.Pnp2919

#print axioms Found.Pnp2919.val_snoc
#print axioms Found.Pnp2919.split_last
#print axioms Found.Pnp2919.revApp_app
#print axioms Found.Pnp2919.revApp_snoc
#print axioms Found.Pnp2919.lt_cancel
#print axioms Found.Pnp2919.step_msb
