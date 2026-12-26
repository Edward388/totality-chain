/-
  T330 piece 2849. found/Pnp2849 -- H67 path (i), piece K6f-23g2c: the length parameters.
  The remaining side conditions of decide_allF (Pnp2842) are met by explicit values:
    t0 = L l (cond_t0: (2^L)^l <= 2^t0),
    M = L l + 4 (cond_M: ((2^L)^l + 1) pow2 3 <= pow2 M),
    QB = hInLen l L n M (qlen n t0) (l L + 1) (M (l L + 1)) M (cond_QB: every query length for m < M, w <= t0 is at
      most QB, since hInLen and qlen are monotone, hIn_mono, qlen_mono),
    SC = pe e (hInLen l L n M (qlenF (n+1) t0) (l L + 1) (M (l L + 1)) M) + 1 (cond_SC, with pe monotone, pe_mono).
  All of them are polynomials in L, l, n (and pe e), so the circuit bound of decide_allF becomes a polynomial bound.
    * pe_mono, hIn_mono, qlen_mono, qlenF_mono, cond_t0, cond_M, cond_QB, cond_SC.
  CIC dependence: none.
-/
import found.Pnp2848
namespace Found.Pnp2849
set_option autoImplicit false
open Found.Pnp9 (pow2)
open Found.Pnp3 (PE pe)

theorem pe_mono (a b : Nat) (h : a ≤ b) : forall e : PE, pe e a ≤ pe e b
  | .x => h
  | .c _ => Nat.le_refl _
  | .add e1 e2 => Nat.add_le_add (pe_mono a b h e1) (pe_mono a b h e2)
  | .mul e1 e2 => Nat.mul_le_mul (pe_mono a b h e1) (pe_mono a b h e2)

theorem dbl (a b : Nat) (h : a ≤ b) : a + a ≤ b + b := Nat.add_le_add h h

theorem hIn_mono (l L n m m' q q' d s s' t t' : Nat) (hm : m ≤ m') (hq : q ≤ q') (hs : s ≤ s') (ht : t ≤ t') :
    Found.Pnp2677.hInLen l L n m q d s t ≤ Found.Pnp2677.hInLen l L n m' q' d s' t' := by
  unfold Found.Pnp2677.hInLen
  refine Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add
    (Nat.add_le_add_left (Nat.add_le_add_left hq _) _) (Nat.add_le_add_left (Nat.add_le_add_left hq _) _)) _)
    (Nat.add_le_add_left (Nat.add_le_add (dbl _ _ hm |> Nat.add_le_add_right <| 2)
      (Nat.add_le_add (dbl _ _ hs |> Nat.add_le_add_right <| 2)
        (Nat.add_le_add_right (Nat.add_le_add_right (dbl _ _ ht) 2) 0))) _)) _) _

theorem qlen_mono (n a b : Nat) (h : a ≤ b) : Found.Pnp2684.qlen n a ≤ Found.Pnp2684.qlen n b :=
  Nat.add_le_add (Nat.add_le_add_right (dbl _ _ h) 2) (Nat.mul_le_mul_right _ h)

theorem qlenF_mono (P a b : Nat) (h : a ≤ b) : Found.Pnp2823.qlenF P a ≤ Found.Pnp2823.qlenF P b :=
  Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 2 h) 2) (Nat.mul_le_mul_right _ h)

theorem cond_t0 (L l : Nat) : (2 ^ L) ^ l ≤ 2 ^ (L * l) := by
  rw [Found.Pnp2847.pw_mul]
  exact Nat.le_refl _

theorem e_M (A : Nat) : (A + 1) * 8 ≤ A * 16 + 8 := by
  have e : (A + 1) * 8 = A * 8 + 8 := by lib_nat
  rw [e]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left A (Nat.le_of_ble_eq_true rfl)) 8

theorem cond_M (L l : Nat) : ((2 ^ L) ^ l + 1) * pow2 3 ≤ pow2 (L * l + 4) := by
  rw [Found.Pnp2847.pw_mul, Found.Pnp2847.pw2, Found.Pnp2847.pw2, Found.Pnp2845.pw_add]
  show (2 ^ (L * l) + 1) * 8 ≤ 2 ^ (L * l) * 16
  have hp := Found.Pnp2845.pw_pos (L * l)
  have h16 : 2 ^ (L * l) * 16 = 2 ^ (L * l) * 8 + 2 ^ (L * l) * 8 := by lib_nat
  have e : (2 ^ (L * l) + 1) * 8 = 2 ^ (L * l) * 8 + 8 := by lib_nat
  rw [h16, e]
  exact Nat.add_le_add_left (Nat.le_trans (Nat.le_of_ble_eq_true rfl : 8 ≤ 1 * 8) (Nat.mul_le_mul_right 8 hp)) _

/-- **The query length bound QB.** -/
theorem cond_QB (l L n M t0 : Nat) : forall m w, m < M -> w ≤ t0 ->
    Found.Pnp2677.hInLen l L n m (Found.Pnp2684.qlen n w) (l * L + 1) (m * (l * L + 1)) m ≤
      Found.Pnp2677.hInLen l L n M (Found.Pnp2684.qlen n t0) (l * L + 1) (M * (l * L + 1)) M :=
  fun m w hm hw => hIn_mono l L n m M _ _ (l * L + 1) _ _ m M (Nat.le_of_lt hm) (qlen_mono n w t0 hw)
    (Nat.mul_le_mul_right _ (Nat.le_of_lt hm)) (Nat.le_of_lt hm)

/-- **The circuit size bound SC.** -/
theorem cond_SC (e : PE) (l L n M t0 : Nat) : forall m qd, m < M -> qd < Found.Pnp2823.qlenF (n + 1) t0 + 1 ->
    pe e (Found.Pnp2677.hInLen l L n m qd (l * L + 1) (m * (l * L + 1)) m) + 1 ≤
      pe e (Found.Pnp2677.hInLen l L n M (Found.Pnp2823.qlenF (n + 1) t0) (l * L + 1) (M * (l * L + 1)) M) + 1 :=
  fun m qd hm hq => Nat.add_le_add_right (pe_mono _ _ (hIn_mono l L n m M qd _ (l * L + 1) _ _ m M (Nat.le_of_lt hm)
    (Nat.le_of_lt_succ hq) (Nat.mul_le_mul_right _ (Nat.le_of_lt hm)) (Nat.le_of_lt hm)) e) 1

end Found.Pnp2849

#print axioms Found.Pnp2849.pe_mono
#print axioms Found.Pnp2849.dbl
#print axioms Found.Pnp2849.hIn_mono
#print axioms Found.Pnp2849.qlen_mono
#print axioms Found.Pnp2849.qlenF_mono
#print axioms Found.Pnp2849.cond_t0
#print axioms Found.Pnp2849.e_M
#print axioms Found.Pnp2849.cond_M
#print axioms Found.Pnp2849.cond_QB
#print axioms Found.Pnp2849.cond_SC
