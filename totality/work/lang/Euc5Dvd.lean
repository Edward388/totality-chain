/-
  lang/Euc5Dvd — T49 (ℓ = 5, factorization step 4): **divisibility in ℤ[ζ_5] is decidable**. With β* = cj β·sg2 β·sg3 β
  and N(β) = n = M + 1: β | α iff n divides every coordinate of αβ* (⇐ by norms: N((α − qβ)β*) = 0 and N(β*) ≠ 0,
  Euc5Zero). Divisibility of an integer by n is decided by the remainder (ColCert10.ediv).
    zdec, cst, bcst, dvd_of_coords, coords_of_dvd, ddec
  Lean 4 core only, proofs by hand (lib_ring, lib_int, lib_nat), no axioms.
-/
import lang.Euc5Box
import lang.ColCert10

namespace Euc5Dvd

open Euc5Form Euc5Norm Euc5Bal Euc5Gcd

/-- integer divisibility by n = N + 1 is decided. -/
theorem zdec (N : Nat) (z : Int) : (∃ q, z = Int.ofNat (N + 1) * q) ∨ ¬(∃ q, z = Int.ofNat (N + 1) * q) :=
  match ColCert10.ediv N z with
  | ⟨q0, r, s, hrs, hz⟩ =>
    match r, hrs, hz with
    | 0, _, hz => .inl ⟨q0, by rw [hz]; show 0 + Int.ofNat (N + 1) * q0 = _; lib_int⟩
    | r' + 1, hrs, hz => .inr (fun ⟨q, hq⟩ => by
        have e : Int.ofNat (r' + 1) = Int.ofNat (N + 1) * (q - q0) := by
          have hz' : z = Int.ofNat (r' + 1) + Int.ofNat (N + 1) * q0 := hz
          rw [show Int.ofNat (r' + 1) = z - Int.ofNat (N + 1) * q0 by rw [hz']; lib_int, hq]
          lib_int
        generalize q - q0 = D at e
        cases D with
        | ofNat d =>
          have e2 : r' + 1 = (N + 1) * d := Int.ofNat.inj e
          cases d with
          | zero => exact Nat.noConfusion e2
          | succ d' =>
            have h1 : N + 1 ≤ r' + 1 := Nat.le.intro (show N + 1 + (N + 1) * d' = r' + 1 by rw [e2]; lib_nat)
            have h2 : r' + 1 ≤ N := Nat.le.intro hrs
            exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (Nat.lt_succ_self N) (Nat.le_trans h1 h2))
        | negSucc d => exact Int.noConfusion e)

def cst (b : Int × Int × Int × Int) : Int × Int × Int × Int := (Cyclo5.cyc5 LibInt.intR).mul ((Cyclo5.cyc5 LibInt.intR).mul (cj b) (sg2 b)) (sg3 b)

theorem bcst (b : Int × Int × Int × Int) : (Cyclo5.cyc5 LibInt.intR).mul b (cst b) = (Nq b, 0, 0, 0) := by
  rw [show (Cyclo5.cyc5 LibInt.intR).mul b (cst b) = Nm b by unfold Nm cst; lib_ring, nm_coord]
  all_goals exact rfl

theorem coords_of_dvd (a b : Int × Int × Int × Int) (M : Nat) (hb : Nq b = Int.ofNat (M + 1)) (h : Dvd' b a) :
    ∃ q : Int × Int × Int × Int, (Cyclo5.cyc5 LibInt.intR).mul a (cst b) = (Int.ofNat (M + 1) * q.1, Int.ofNat (M + 1) * q.2.1,
      Int.ofNat (M + 1) * q.2.2.1, Int.ofNat (M + 1) * q.2.2.2) :=
  match h with
  | ⟨c, hc⟩ => ⟨c, by
      rw [hc, show (Cyclo5.cyc5 LibInt.intR).mul ((Cyclo5.cyc5 LibInt.intR).mul b c) (cst b) = (Cyclo5.cyc5 LibInt.intR).mul c ((Cyclo5.cyc5 LibInt.intR).mul b (cst b)) by lib_ring, bcst, hb]
      exact Euc5Div.scal c.1 c.2.1 c.2.2.1 c.2.2.2 (Int.ofNat (M + 1))⟩

theorem dvd_of_coords (a b q : Int × Int × Int × Int) (M : Nat) (hb : Nq b = Int.ofNat (M + 1))
    (h : (Cyclo5.cyc5 LibInt.intR).mul a (cst b) = (Int.ofNat (M + 1) * q.1, Int.ofNat (M + 1) * q.2.1, Int.ofNat (M + 1) * q.2.2.1,
      Int.ofNat (M + 1) * q.2.2.2)) : Dvd' b a := by
  refine ⟨q, ?_⟩
  have h0 : (Cyclo5.cyc5 LibInt.intR).mul ((Cyclo5.cyc5 LibInt.intR).add a ((Cyclo5.cyc5 LibInt.intR).neg ((Cyclo5.cyc5 LibInt.intR).mul b q))) (cst b) = (Cyclo5.cyc5 LibInt.intR).zero := by
    rw [show (Cyclo5.cyc5 LibInt.intR).mul ((Cyclo5.cyc5 LibInt.intR).add a ((Cyclo5.cyc5 LibInt.intR).neg ((Cyclo5.cyc5 LibInt.intR).mul b q))) (cst b)
        = (Cyclo5.cyc5 LibInt.intR).add ((Cyclo5.cyc5 LibInt.intR).mul a (cst b)) ((Cyclo5.cyc5 LibInt.intR).neg ((Cyclo5.cyc5 LibInt.intR).mul q ((Cyclo5.cyc5 LibInt.intR).mul b (cst b)))) by lib_ring, bcst, hb, h,
      ← Euc5Div.scal q.1 q.2.1 q.2.2.1 q.2.2.2 (Int.ofNat (M + 1)),
      show ((q.1, q.2.1, q.2.2.1, q.2.2.2) : Int × Int × Int × Int) = q from rfl]
    lib_ring
  have hn := Euc5Box.nq_mul ((Cyclo5.cyc5 LibInt.intR).add a ((Cyclo5.cyc5 LibInt.intR).neg ((Cyclo5.cyc5 LibInt.intR).mul b q))) (cst b)
  rw [h0] at hn
  have hz : Nq ((Cyclo5.cyc5 LibInt.intR).zero : Int × Int × Int × Int) = 0 := by
    show N5 0 0 0 0 = 0
    unfold N5
    lib_int
  rw [hz] at hn
  have hc : Nq (cst b) ≠ 0 := fun e => by
    have hbb := Euc5Box.nq_mul b (cst b)
    rw [bcst, e, hb] at hbb
    have : N5 (Int.ofNat (M + 1)) 0 0 0 = 0 := by
      rw [show N5 (Int.ofNat (M + 1)) 0 0 0 = Int.ofNat (M + 1) * 0 from hbb]
      lib_int
    have h4 := Euc5Zero.n5_zero _ _ _ _ this
    exact Int.noConfusion h4.1 (fun h => Nat.noConfusion h)
  match LibInt.int_noZD (Nq ((Cyclo5.cyc5 LibInt.intR).add a ((Cyclo5.cyc5 LibInt.intR).neg ((Cyclo5.cyc5 LibInt.intR).mul b q)))) (Nq (cst b)) hn.symm with
  | .inl hρ =>
    have hρ0 := nrm_zero ((Cyclo5.cyc5 LibInt.intR).add a ((Cyclo5.cyc5 LibInt.intR).neg ((Cyclo5.cyc5 LibInt.intR).mul b q))) (by
      show Int.natAbs (Nq ((Cyclo5.cyc5 LibInt.intR).add a ((Cyclo5.cyc5 LibInt.intR).neg ((Cyclo5.cyc5 LibInt.intR).mul b q)))) = 0
      rw [hρ]
      all_goals exact rfl)
    calc a = (Cyclo5.cyc5 LibInt.intR).add ((Cyclo5.cyc5 LibInt.intR).add a ((Cyclo5.cyc5 LibInt.intR).neg ((Cyclo5.cyc5 LibInt.intR).mul b q))) ((Cyclo5.cyc5 LibInt.intR).mul b q) := by lib_ring
      _ = (Cyclo5.cyc5 LibInt.intR).mul b q := by rw [hρ0]; lib_ring
  | .inr hc0 => exact absurd hc0 hc

/-- **Divisibility by β is decided.** -/
theorem ddec (a b : Int × Int × Int × Int) (M : Nat) (hb : Nq b = Int.ofNat (M + 1)) : Dvd' b a ∨ ¬Dvd' b a :=
  match zdec M ((Cyclo5.cyc5 LibInt.intR).mul a (cst b)).1 with
  | .inr n0 => .inr (fun h => match coords_of_dvd a b M hb h with
      | ⟨q, hq⟩ => n0 ⟨q.1, by rw [hq]⟩)
  | .inl ⟨q0, h0⟩ =>
    match zdec M ((Cyclo5.cyc5 LibInt.intR).mul a (cst b)).2.1 with
    | .inr n1 => .inr (fun h => match coords_of_dvd a b M hb h with
        | ⟨q, hq⟩ => n1 ⟨q.2.1, by rw [hq]⟩)
    | .inl ⟨q1, h1⟩ =>
      match zdec M ((Cyclo5.cyc5 LibInt.intR).mul a (cst b)).2.2.1 with
      | .inr n2 => .inr (fun h => match coords_of_dvd a b M hb h with
          | ⟨q, hq⟩ => n2 ⟨q.2.2.1, by rw [hq]⟩)
      | .inl ⟨q2, h2⟩ =>
        match zdec M ((Cyclo5.cyc5 LibInt.intR).mul a (cst b)).2.2.2 with
        | .inr n3 => .inr (fun h => match coords_of_dvd a b M hb h with
            | ⟨q, hq⟩ => n3 ⟨q.2.2.2, by rw [hq]⟩)
        | .inl ⟨q3, h3⟩ =>
          .inl (dvd_of_coords a b (q0, q1, q2, q3) M hb (by
            show ((Cyclo5.cyc5 LibInt.intR).mul a (cst b)) = (Int.ofNat (M + 1) * q0, Int.ofNat (M + 1) * q1, Int.ofNat (M + 1) * q2,
              Int.ofNat (M + 1) * q3)
            rw [← h0, ← h1, ← h2, ← h3]
            all_goals exact rfl))

end Euc5Dvd

#print axioms Euc5Dvd.zdec
#print axioms Euc5Dvd.cst
#print axioms Euc5Dvd.bcst
#print axioms Euc5Dvd.coords_of_dvd
#print axioms Euc5Dvd.dvd_of_coords
#print axioms Euc5Dvd.ddec
