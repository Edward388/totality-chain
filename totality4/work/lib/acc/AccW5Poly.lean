/-
  lib/acc/AccW5Poly.lean — T46 shared library, P vs NP cell 5' (round 1530, S5-c bridge).
  From ACC0 formulas for width-5 reachability to the polynomial bound the amplification step refutes.
  Poly1 is LibAccAmpW5.Poly required only at sizes m >= 1, which is all that amp uses (amp1, mag1).
  poly_of_forms: if for every n >= 1 there are 25 formulas F (5 c + d) computing rch x n c d, of depth at most dd,
  every modulus at most M, and constructor count cA at most C0 * n ^ k0, then the block circuits of
  LibAccFmSize.comp_of_formsM give Poly1 (CompG (AccG (fac M))) with constant (dd + 1) (50 C0) + 25, exponent k0
  and depth dd + 2. no_forms: under PowLB for that gate class no such formula family exists.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccFmSize
namespace LibAccW5Poly
set_option autoImplicit false
open LibAccDep2Sep (gsum)
open LibAccAmpW5 (Mono Split PowLB dep bnd dep_le bnd_le one_le_pw)
open LibAccFmCirc (modP)
open LibAccFmSize (cA fac comp_of_formsM)
open LibAccW5SplitG (CompG AccG w5_monoG w5_splitG)
open LibAccW5Reach (rch)
open Found.Pnp815 (AF evA dpA)

/-- the polynomial upper bound, asked only at sizes m >= 1 -/
def Poly1 (Comp : Nat → Nat → Nat → Prop) (C k d0 : Nat) : Prop := ∀ m, 1 ≤ m → Comp m d0 (C * m ^ k)

theorem amp1 (Comp : Nat → Nat → Nat → Prop) (a c0 c1 C k d0 m : Nat) (hm : 1 ≤ m) (hS : Split Comp a c0 c1)
    (hP : Poly1 Comp C k d0) : ∀ t, Comp (m ^ (t + 1)) (dep d0 c0 t) (bnd a C c1 k m t)
  | 0 => by
    have e : m ^ (0 + 1) = m := by show m ^ 0 * m = m; rw [Nat.pow_zero, Nat.one_mul]
    rw [e]; exact hP m hm
  | t + 1 => hS m (m ^ (t + 1)) d0 (C * m ^ k) (dep d0 c0 t) (bnd a C c1 k m t) (hP m hm)
      (amp1 Comp a c0 c1 C k d0 m hm hS hP t)

theorem mag1 (Comp : Nat → Nat → Nat → Prop) (a c0 c1 : Nat) (hM : Mono Comp) (hS : Split Comp a c0 c1)
    (hL : PowLB Comp a c0 c1) (C k d0 : Nat) (hk : 1 ≤ k) : ¬ Poly1 Comp C k d0 := fun hP =>
  match hL C k d0 with
  | ⟨t, m, hm, hn⟩ =>
    hn (hM _ _ _ _ _ (amp1 Comp a c0 c1 C k d0 m hm hS hP t) (dep_le d0 c0 t) (bnd_le a C c1 k m hm hk t))

theorem gsum_le (f : Nat → Nat) (B : Nat) : ∀ N, (∀ k, k < N → f k ≤ B) → gsum f N ≤ N * B
  | 0, _ => Nat.zero_le _
  | N + 1, h => by
    show gsum f N + f N ≤ (N + 1) * B
    have i := gsum_le f B N (fun k hk => h k (Nat.le_trans hk (Nat.le_succ N)))
    have j := h N (Nat.le_refl (N + 1))
    have e : (N + 1) * B = N * B + B := Nat.succ_mul N B
    rw [e]; exact Nat.add_le_add i j

theorem wire_le (dd C0 G P : Nat) (hG : G ≤ 25 * (C0 * P)) (hP : 1 ≤ P) :
    (dd + 1) * (2 * G) + 25 ≤ ((dd + 1) * (2 * (25 * C0)) + 25) * P := by
  have a : (dd + 1) * (2 * G) ≤ (dd + 1) * (2 * (25 * (C0 * P))) :=
    Nat.mul_le_mul_left (dd + 1) (Nat.mul_le_mul_left 2 hG)
  have b : 25 ≤ 25 * P := Nat.le_trans (Nat.le_of_eq (Nat.mul_one 25).symm) (Nat.mul_le_mul_left 25 hP)
  have e : (dd + 1) * (2 * (25 * (C0 * P))) + 25 * P = ((dd + 1) * (2 * (25 * C0)) + 25) * P := by
    generalize dd + 1 = D; lib_nat
  exact Nat.le_trans (Nat.add_le_add a b) (Nat.le_of_eq e)

theorem poly_of_forms (C0 k0 dd M : Nat)
    (hF : ∀ n, 1 ≤ n → ∃ F : Nat → AF,
      (∀ k, k < 25 → cA (F k) ≤ C0 * n ^ k0 ∧ dpA (F k) ≤ dd ∧ modP (fun m => m ≤ M) (F k)) ∧
      ∀ c d, c < 5 → d < 5 → ∀ x, evA x (F (5 * c + d)) = rch x n c d) :
    Poly1 (CompG (AccG (fac M))) ((dd + 1) * (2 * (25 * C0)) + 25) k0 (dd + 2) := fun n hn =>
  match hF n hn with
  | ⟨F, hb, hv⟩ =>
    w5_monoG (AccG (fac M)) n (dd + 2) _ (dd + 2) _
      (comp_of_formsM M n dd F hn (fun k hk => (hb k hk).2.1) (fun k hk => (hb k hk).2.2) hv) (Nat.le_refl _)
      (wire_le dd C0 _ (n ^ k0) (gsum_le _ _ 25 (fun k hk => (hb k hk).1)) (one_le_pw n hn k0))

theorem no_forms (M : Nat) (hL : PowLB (CompG (AccG (fac M))) 1 0 0) (C0 k0 dd : Nat) (hk : 1 ≤ k0)
    (hF : ∀ n, 1 ≤ n → ∃ F : Nat → AF,
      (∀ k, k < 25 → cA (F k) ≤ C0 * n ^ k0 ∧ dpA (F k) ≤ dd ∧ modP (fun m => m ≤ M) (F k)) ∧
      ∀ c d, c < 5 → d < 5 → ∀ x, evA x (F (5 * c + d)) = rch x n c d) : False :=
  mag1 (CompG (AccG (fac M))) 1 0 0 (w5_monoG _) (w5_splitG _) hL _ k0 (dd + 2) hk (poly_of_forms C0 k0 dd M hF)

end LibAccW5Poly

#print axioms LibAccW5Poly.amp1
#print axioms LibAccW5Poly.mag1
#print axioms LibAccW5Poly.gsum_le
#print axioms LibAccW5Poly.wire_le
#print axioms LibAccW5Poly.poly_of_forms
#print axioms LibAccW5Poly.no_forms
