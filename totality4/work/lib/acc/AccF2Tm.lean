/-
  lib/acc/AccF2Tm.lean — T46 shared library, P vs NP cell 5' (round 1630, piece (d2) of mod3_lower2): from the
  index-list F_4 polynomials of AccF2Deg to the 0/1-vector term lists of AccZBasis4. unitT n i is the term list of the
  variable x_i on n bits (value bf (gb y i), also for i >= n where it is empty); monT n S multiplies the variables of S
  with AccZReduce4.pairsT4 (value mon y S); polyT n P converts a whole polynomial (tv_polyT), with monomials of length
  n (polyT_len) and at most d ones when P has degree <= d (polyT_deg). So Deg2 n d g gives a term list of degree <= d
  whose value is g on every point of length n (deg2_tm), the form smol_count4 reads.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccZReduce4
import lib.acc.AccF2Deg

namespace LibAccF2Tm
open LibAccF4 LibAccAnfGates LibAccAnfDeg3 LibAccOrApxPoly3 LibAccZBasis4 LibAccZReduce4 LibAccF2Deg

/-- the variable x_i on n bits. -/
def unitT : Nat → Nat → List Tm4
  | 0, _ => []
  | n + 1, 0 => [(.o, true :: zeroV n)]
  | n + 1, i + 1 => pre false (unitT n i)

theorem tv_unitT : ∀ (n i : Nat) (y : List Bool), y.length = n → tv4 y (unitT n i) = bf (gb y i)
  | 0, _, [], _ => rfl
  | 0, _, _ :: _, h => Nat.noConfusion h
  | _ + 1, _, [], h => Nat.noConfusion h
  | n + 1, 0, b :: y, h => by
    show add (mul .o (bf (leL (true :: zeroV n) (b :: y)))) .z = bf b
    have e : leL (true :: zeroV n) (b :: y) = (b && leL (zeroV n) y) := by cases b <;> rfl
    have hz : leL (zeroV n) y = true := by
      have := le_zeroV y
      rw [Nat.succ.inj h] at this
      exact this
    rw [e, hz, add_z, o_mul]
    cases b <;> rfl
  | n + 1, i + 1, b :: y, h => by
    show tv4 (b :: y) (pre false (unitT n i)) = bf (gb y i)
    rw [tv4_pre_f, tv_unitT n i y (Nat.succ.inj h)]

theorem unitT_len : ∀ (n i : Nat) (s : Tm4), s ∈ unitT n i → s.2.length = n
  | 0, _, _, h => absurd h List.not_mem_nil
  | n + 1, 0, s, h => by
    cases h with
    | head => exact congrArg Nat.succ (len_zeroV n)
    | tail _ h' => exact absurd h' List.not_mem_nil
  | n + 1, i + 1, s, h => by
    obtain ⟨u, hu, e⟩ := mem_pre_inv false s _ h
    rw [e]; exact congrArg Nat.succ (unitT_len n i u hu)

theorem unitT_deg : ∀ (n i : Nat) (s : Tm4), s ∈ unitT n i → ones s.2 ≤ 1
  | 0, _, _, h => absurd h List.not_mem_nil
  | n + 1, 0, s, h => by
    cases h with
    | head => show ones (zeroV n) + 1 ≤ 1; rw [ones_zeroV]; exact Nat.le_refl 1
    | tail _ h' => exact absurd h' List.not_mem_nil
  | n + 1, i + 1, s, h => by
    obtain ⟨u, hu, e⟩ := mem_pre_inv false s _ h
    rw [e]; exact unitT_deg n i u hu

/-- the monomial x_S on n bits. -/
def monT (n : Nat) : List Nat → List Tm4
  | [] => [(.o, zeroV n)]
  | i :: S => pairsT4 (unitT n i) (monT n S)

theorem monT_len (n : Nat) : ∀ (S : List Nat) (s : Tm4), s ∈ monT n S → s.2.length = n
  | [], s, h => by
    cases h with
    | head => exact len_zeroV n
    | tail _ h' => exact absurd h' List.not_mem_nil
  | i :: S, s, h => pairsT4_len n _ (unitT_len n i) _ (monT_len n S) s h

theorem monT_deg (n : Nat) : ∀ (S : List Nat) (s : Tm4), s ∈ monT n S → ones s.2 ≤ lenN S
  | [], s, h => by
    cases h with
    | head => show ones (zeroV n) ≤ 0; rw [ones_zeroV]; exact Nat.le_refl 0
    | tail _ h' => exact absurd h' List.not_mem_nil
  | i :: S, s, h => pairsT4_deg (lenN S) 1 _ (unitT_deg n i) _ (monT_deg n S) s h

theorem tv_monT (n : Nat) (y : List Bool) (hy : y.length = n) : ∀ S : List Nat, tv4 y (monT n S) = mon y S
  | [] => by
    show add (mul .o (bf (leL (zeroV n) y))) .z = .o
    have hz : leL (zeroV n) y = true := by have := le_zeroV y; rw [hy] at this; exact this
    rw [hz]; rfl
  | i :: S => by
    show tv4 y (pairsT4 (unitT n i) (monT n S)) = mul (bf (gb y i)) (mon y S)
    rw [tv4_pairsT y _ (fun s hs => (unitT_len n i s hs).trans hy.symm) _ (fun s hs => (monT_len n S s hs).trans hy.symm),
      tv_monT n y hy S, tv_unitT n i y hy, mul_comm]

/-- a whole polynomial. -/
def polyT (n : Nat) : Poly → List Tm4
  | [] => []
  | (c, S) :: P => scT c (monT n S) ++ polyT n P

theorem tv_polyT (n : Nat) (y : List Bool) (hy : y.length = n) : ∀ P : Poly, tv4 y (polyT n P) = evP y P
  | [] => rfl
  | (c, S) :: P => by
    show tv4 y (scT c (monT n S) ++ polyT n P) = add (mul c (mon y S)) (evP y P)
    rw [tv4_app, tv4_sc, tv_monT n y hy S, tv_polyT n y hy P]

theorem polyT_len (n : Nat) : ∀ (P : Poly) (s : Tm4), s ∈ polyT n P → s.2.length = n
  | [], _, h => absurd h List.not_mem_nil
  | (c, S) :: P, s, h => by
    cases mem4_app_inv s _ _ h with
    | inl h1 => exact sc_mem c (fun m => m.length = n) _ (monT_len n S) s h1
    | inr h1 => exact polyT_len n P s h1

theorem polyT_deg (n d : Nat) : ∀ (P : Poly), DegP d P → ∀ (s : Tm4), s ∈ polyT n P → ones s.2 ≤ d
  | [], _, _, h => absurd h List.not_mem_nil
  | (c, S) :: P, hP, s, h => by
    cases mem4_app_inv s _ _ h with
    | inl h1 => exact sc_mem c (fun m => ones m ≤ d) _ (fun u hu => Nat.le_trans (monT_deg n S u hu) hP.1) s h1
    | inr h1 => exact polyT_deg n d P hP.2 s h1

/-- **a function of F_4-degree <= d is the value of a term list of degree <= d.** -/
theorem deg2_tm {n d : Nat} {g : List Bool → F4} (h : Deg2 n d g) : Exists fun T : List Tm4 =>
    (∀ s, s ∈ T → s.2.length = n) ∧ (∀ s, s ∈ T → ones s.2 ≤ d) ∧ ∀ y : List Bool, y.length = n → tv4 y T = g y := by
  obtain ⟨P, dP, cP⟩ := h
  exact ⟨polyT n P, polyT_len n P, polyT_deg n d P dP, fun y hy => (tv_polyT n y hy P).trans (cP y hy)⟩

end LibAccF2Tm

#print axioms LibAccF2Tm.tv_unitT
#print axioms LibAccF2Tm.unitT_len
#print axioms LibAccF2Tm.unitT_deg
#print axioms LibAccF2Tm.monT_len
#print axioms LibAccF2Tm.monT_deg
#print axioms LibAccF2Tm.tv_monT
#print axioms LibAccF2Tm.tv_polyT
#print axioms LibAccF2Tm.polyT_len
#print axioms LibAccF2Tm.polyT_deg
#print axioms LibAccF2Tm.deg2_tm
