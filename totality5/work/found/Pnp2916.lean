/-
  T330 piece 2916. found/Pnp2916 -- cell 3, step C2e-1: the remainder by binary long division.
  red m v subtracts m once when m <= v. modL m s works on the bits of s from the most significant one:
  modL m (b :: l) = red m (2 * modL m l + b). For m >= 1 the value of s is q * m + modL m s with modL m s < m
  (modL_spec), so modL m s = LibMod.md m (val s) (modL_md). This is the specification of the register program
  that computes the residues of the symmetric function satF (PNP_MAP 'C2e design').
    * red, modL, red_spec, modL_spec, modL_md.
  CIC dependence: none.
-/
import found.Pnp2873
import lib.ModN
import lib.acc.AccBMod
import lib.Semi
namespace Found.Pnp2916
set_option autoImplicit false
open Found.Pnp2873 (bv val)

/-- one subtraction of m when m <= v. -/
def red (m v : Nat) : Nat := cond (Nat.ble m v) (v - m) v

/-- the remainder of the value of s, most significant bit first. -/
def modL (m : Nat) : List Bool -> Nat
  | [] => 0
  | b :: l => red m (2 * modL m l + bv b)

theorem sub_of_add (k r : Nat) : (k + r) - r = k := LibAccBMod.sub_cancel k r

theorem bv_le1 : forall (b : Bool), bv b <= 1
  | false => Nat.zero_le 1
  | true => Nat.le_refl 1

/-- **one step: v < 2m gives v = e * m + red m v with red m v < m.** -/
theorem red_spec (m v : Nat) (hv : v < m + m) :
    Exists fun e : Nat => v = e * m + red m v /\ red m v < m := by
  cases hb : Nat.ble m v with
  | true =>
    have hle : m <= v := Nat.le_of_ble_eq_true hb
    have ⟨k, hk⟩ := Nat.le.dest hle
    have e1 : red m v = k := by
      show cond (Nat.ble m v) (v - m) v = k
      rw [hb, ← hk, Nat.add_comm m k]
      exact sub_of_add k m
    rw [e1]
    refine ⟨1, ?_, ?_⟩
    · rw [← hk, Nat.one_mul, Nat.add_comm m k]
    · rw [← hk] at hv
      exact Nat.lt_of_add_lt_add_left hv
  | false =>
    have hlt : v < m := Nat.gt_of_not_le (fun h => Bool.noConfusion ((Nat.ble_eq_true_of_le h).symm.trans hb))
    have e1 : red m v = v := by
      show cond (Nat.ble m v) (v - m) v = v
      rw [hb]
      rfl
    rw [e1]
    exact ⟨0, by rw [Nat.zero_mul, Nat.zero_add], hlt⟩

/-- **The value of s is q * m + modL m s, and modL m s < m.** -/
theorem modL_spec (m : Nat) (hm : 0 < m) : forall (s : List Bool),
    Exists fun q : Nat => val s = q * m + modL m s /\ modL m s < m
  | [] => ⟨0, by show 0 = 0 * m + 0; rw [Nat.zero_mul], hm⟩
  | b :: l => by
    have ⟨q, hq, hl⟩ := modL_spec m hm l
    have hv : 2 * modL m l + bv b < m + m := by
      have h1 : 2 * modL m l + bv b <= 2 * modL m l + 1 := Nat.add_le_add_left (bv_le1 b) _
      have h2 : 2 * modL m l + 1 < m + m := by
        have h3 : modL m l + 1 <= m := hl
        have h4 := Nat.add_le_add h3 h3
        have e : modL m l + 1 + (modL m l + 1) = 2 * modL m l + 1 + 1 := by
          generalize modL m l = r
          lib_nat
        rw [e] at h4
        exact h4
      exact Nat.lt_of_le_of_lt h1 h2
    have ⟨e, he, hr⟩ := red_spec m (2 * modL m l + bv b) hv
    refine ⟨2 * q + e, ?_, hr⟩
    show bv b + 2 * val l = (2 * q + e) * m + red m (2 * modL m l + bv b)
    rw [hq]
    have e2 : bv b + 2 * (q * m + modL m l) = 2 * q * m + (2 * modL m l + bv b) := by
      generalize bv b = c
      generalize modL m l = r
      lib_nat
    generalize red m (2 * modL m l + bv b) = t at he
    rw [e2, he]
    lib_nat

/-- **binary long division computes md.** -/
theorem modL_md (m : Nat) (hm : 0 < m) (s : List Bool) : modL m s = LibMod.md m (val s) := by
  have ⟨q, hq, hl⟩ := modL_spec m hm s
  have e : val s = m * q + modL m s := by
    rw [hq, Nat.mul_comm q m]
  exact (LibMod.md_unique hl e).1.symm

end Found.Pnp2916

#print axioms Found.Pnp2916.sub_of_add
#print axioms Found.Pnp2916.bv_le1
#print axioms Found.Pnp2916.red_spec
#print axioms Found.Pnp2916.modL_spec
#print axioms Found.Pnp2916.modL_md
