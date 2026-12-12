/-
  lang/Euc7Dvd — T49 (ℓ = 7, factorization step 1): **divisibility in ℤ[ζ_7] is decidable**. With β* = adj β (Euc7Nm),
  β | α iff every coordinate of α·β* is divisible by NN β = M + 1.
    bcst, coords_of_dvd, dvd_of_coords, ddec
  Lean 4 core only, proofs by hand (lib_ring, lib_int), no axioms.
-/
import lang.Euc7Gcd
import lang.Euc5Dvd

namespace Euc7Dvd

open Euc7Gal Euc7Nm Euc7Gcd

theorem bcst (b : Z7) : C7.mul b (adj b) = (Euc7Div.NN b, 0, 0, 0, 0, 0) := by
  rw [adj_mul, nm_coord]
  all_goals exact rfl

theorem coords_of_dvd (a b : Z7) (M : Nat) (hb : Euc7Div.NN b = Int.ofNat (M + 1)) (h : Dvd' b a) :
    ∃ q : Z7, C7.mul a (adj b) = (Int.ofNat (M + 1) * q.1, Int.ofNat (M + 1) * q.2.1, Int.ofNat (M + 1) * q.2.2.1,
      Int.ofNat (M + 1) * q.2.2.2.1, Int.ofNat (M + 1) * q.2.2.2.2.1, Int.ofNat (M + 1) * q.2.2.2.2.2) :=
  match h with
  | ⟨c, hc⟩ => ⟨c, by
      rw [hc, show C7.mul (C7.mul b c) (adj b) = C7.mul c (C7.mul b (adj b)) by lib_ring, bcst, hb]
      exact Euc7Div.scal7 c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 (Int.ofNat (M + 1))⟩

theorem dvd_of_coords (a b q : Z7) (M : Nat) (hb : Euc7Div.NN b = Int.ofNat (M + 1))
    (h : C7.mul a (adj b) = (Int.ofNat (M + 1) * q.1, Int.ofNat (M + 1) * q.2.1, Int.ofNat (M + 1) * q.2.2.1,
      Int.ofNat (M + 1) * q.2.2.2.1, Int.ofNat (M + 1) * q.2.2.2.2.1, Int.ofNat (M + 1) * q.2.2.2.2.2)) : Dvd' b a := by
  refine ⟨q, ?_⟩
  have h0 : C7.mul (C7.add a (C7.neg (C7.mul b q))) (adj b) = C7.zero := by
    rw [show C7.mul (C7.add a (C7.neg (C7.mul b q))) (adj b)
        = C7.add (C7.mul a (adj b)) (C7.neg (C7.mul q (C7.mul b (adj b)))) by lib_ring, bcst, hb, h,
      ← Euc7Div.scal7 q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1 q.2.2.2.2.2 (Int.ofNat (M + 1)),
      show ((q.1, q.2.1, q.2.2.1, q.2.2.2.1, q.2.2.2.2.1, q.2.2.2.2.2) : Z7) = q from rfl]
    lib_ring
  have hn := Euc7Div.n7_mul (C7.add a (C7.neg (C7.mul b q))) (adj b)
  rw [h0] at hn
  have hz : Euc7Div.NN (C7.zero : Z7) = 0 := by
    show Euc7Div.NN (0, 0, 0, 0, 0, 0) = 0
    rw [Euc7Div.nn_const]
    lib_int
  rw [hz] at hn
  have hc : Euc7Div.NN (adj b) ≠ 0 := fun e => by
    have hbb := Euc7Div.n7_mul b (adj b)
    rw [bcst, e, hb, Euc7Div.nn_const] at hbb
    have h6 : Int.ofNat (M + 1) * (Int.ofNat (M + 1) * (Int.ofNat (M + 1) * (Int.ofNat (M + 1) * (Int.ofNat (M + 1)
        * Int.ofNat (M + 1))))) = 0 := by
      rw [show Int.ofNat (M + 1) * (Int.ofNat (M + 1) * (Int.ofNat (M + 1) * (Int.ofNat (M + 1) * (Int.ofNat (M + 1)
        * Int.ofNat (M + 1))))) = Int.ofNat (M + 1) * Int.ofNat (M + 1) * Int.ofNat (M + 1) * Int.ofNat (M + 1)
        * Int.ofNat (M + 1) * Int.ofNat (M + 1) by lib_int, hbb]
      lib_int
    have z := Euc7Zero.cancel7 _ M (Euc7Zero.cancel7 _ M (Euc7Zero.cancel7 _ M (Euc7Zero.cancel7 _ M
      (Euc7Zero.cancel7 _ M h6))))
    exact Int.noConfusion z (fun h => Nat.noConfusion h)
  match LibInt.int_noZD (Euc7Div.NN (C7.add a (C7.neg (C7.mul b q)))) (Euc7Div.NN (adj b)) hn.symm with
  | .inl hρ =>
    have hρ0 := nrm_zero (C7.add a (C7.neg (C7.mul b q))) (by
      show Int.natAbs (Euc7Div.NN (C7.add a (C7.neg (C7.mul b q)))) = 0
      rw [hρ]
      all_goals exact rfl)
    calc a = C7.add (C7.add a (C7.neg (C7.mul b q))) (C7.mul b q) := by lib_ring
      _ = C7.mul b q := by rw [hρ0]; lib_ring
  | .inr hc0 => exact absurd hc0 hc

/-- **Divisibility by β is decided.** -/
theorem ddec (a b : Z7) (M : Nat) (hb : Euc7Div.NN b = Int.ofNat (M + 1)) : Dvd' b a ∨ ¬Dvd' b a :=
  match Euc5Dvd.zdec M (C7.mul a (adj b)).1 with
  | .inr n0 => .inr (fun h => match coords_of_dvd a b M hb h with
      | ⟨q, hq⟩ => n0 ⟨q.1, by rw [hq]⟩)
  | .inl ⟨q0, h0⟩ =>
    match Euc5Dvd.zdec M (C7.mul a (adj b)).2.1 with
    | .inr n1 => .inr (fun h => match coords_of_dvd a b M hb h with
        | ⟨q, hq⟩ => n1 ⟨q.2.1, by rw [hq]⟩)
    | .inl ⟨q1, h1⟩ =>
      match Euc5Dvd.zdec M (C7.mul a (adj b)).2.2.1 with
      | .inr n2 => .inr (fun h => match coords_of_dvd a b M hb h with
          | ⟨q, hq⟩ => n2 ⟨q.2.2.1, by rw [hq]⟩)
      | .inl ⟨q2, h2⟩ =>
        match Euc5Dvd.zdec M (C7.mul a (adj b)).2.2.2.1 with
        | .inr n3 => .inr (fun h => match coords_of_dvd a b M hb h with
            | ⟨q, hq⟩ => n3 ⟨q.2.2.2.1, by rw [hq]⟩)
        | .inl ⟨q3, h3⟩ =>
          match Euc5Dvd.zdec M (C7.mul a (adj b)).2.2.2.2.1 with
          | .inr n4 => .inr (fun h => match coords_of_dvd a b M hb h with
              | ⟨q, hq⟩ => n4 ⟨q.2.2.2.2.1, by rw [hq]⟩)
          | .inl ⟨q4, h4⟩ =>
            match Euc5Dvd.zdec M (C7.mul a (adj b)).2.2.2.2.2 with
            | .inr n5 => .inr (fun h => match coords_of_dvd a b M hb h with
                | ⟨q, hq⟩ => n5 ⟨q.2.2.2.2.2, by rw [hq]⟩)
            | .inl ⟨q5, h5⟩ =>
              .inl (dvd_of_coords a b (q0, q1, q2, q3, q4, q5) M hb (by
                show C7.mul a (adj b) = (Int.ofNat (M + 1) * q0, Int.ofNat (M + 1) * q1, Int.ofNat (M + 1) * q2,
                  Int.ofNat (M + 1) * q3, Int.ofNat (M + 1) * q4, Int.ofNat (M + 1) * q5)
                rw [← h0, ← h1, ← h2, ← h3, ← h4, ← h5]
                all_goals exact rfl))

end Euc7Dvd

#print axioms Euc7Dvd.bcst
#print axioms Euc7Dvd.coords_of_dvd
#print axioms Euc7Dvd.dvd_of_coords
#print axioms Euc7Dvd.ddec
