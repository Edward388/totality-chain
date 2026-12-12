/-
  bsd/Adic2.lean — T39 (goal G289e-6f): the 2-adic obstruction for the classes (1, d) of E_n (n symbolic; n = 42486 in bsd/Adic2Inst), as a finite
  residue table.  For integers U, V, W, Z with
      U² − n·Z² = d·V²,   d·(U² + n·Z²) = W²,
  reduce modulo M = 2·m₂: the table tab2 M c₁ … c₅ (c₁ ≡ −n, c₂ ≡ −d, c₃ ≡ d, c₄ ≡ d·n, c₅ ≡ −1 mod M) says every
  residue solution has U and Z even; hence 2 ∣ U and 2 ∣ Z.
    sq_res     M ∣ (Mq + r)² − r²
    adic2      the statement above
  Lean 4 core plus bsd/SqRes, bsd/IntDivMod, bsd/ModLink, bsd/Res97b (allBelow).
-/
import bsd.SqRes
import bsd.IntDivMod

namespace Adic2
open LibGcd LibInt SqRes Res97b

def row2 (M c1 c2 c3 c4 c5 u v w z : Nat) : Bool :=
  imp (Nat.beq ((u * u + c1 * (z * z) + c2 * (v * v)) % M) 0 && Nat.beq ((c3 * (u * u) + c4 * (z * z) + c5 * (w * w)) % M) 0)
    (Nat.beq (u % 2) 0 && Nat.beq (z % 2) 0)

def tab2 (M c1 c2 c3 c4 c5 : Nat) : Bool :=
  allBelow (fun u => allBelow (fun v => allBelow (fun w => allBelow (fun z => row2 M c1 c2 c3 c4 c5 u v w z) M) M) M) M

theorem tab2_row {M c1 c2 c3 c4 c5 : Nat} (ht : tab2 M c1 c2 c3 c4 c5 = true) {u v w z : Nat}
    (hu : u < M) (hv : v < M) (hw : w < M) (hz : z < M) : row2 M c1 c2 c3 c4 c5 u v w z = true :=
  all_below _ M z (all_below _ M w (all_below _ M v (all_below _ M u ht hu) hv) hw) hz

theorem sq_res (M : Nat) (q : Int) (r : Nat) :
    IDv (Int.ofNat M) ((Int.ofNat M * q + Int.ofNat r) * (Int.ofNat M * q + Int.ofNat r) - Int.ofNat (r * r)) :=
  ⟨Int.ofNat M * q * q + 2 * q * Int.ofNat r, by lib_int⟩

theorem idv_add {p A B : Int} (h1 : IDv p A) (h2 : IDv p B) : IDv p (A + B) := by
  obtain ⟨a, ea⟩ := h1; obtain ⟨b, eb⟩ := h2
  exact ⟨a + b, by rw [ea, eb]; lib_int⟩

theorem idv_zero (p : Int) : IDv p 0 := ⟨0, by lib_int⟩

theorem mod_zero_of {M : Nat} (hM : 0 < M) {N : Nat} (h : IDv (Int.ofNat M) (Int.ofNat N)) : Nat.beq (N % M) 0 = true := by
  rw [ModLink.mod_of_dvd M hM N (idv_nat h)]; exact LibMod.beq_self 0

theorem even_of (M m2 : Nat) (hM : M = 2 * m2) (q : Int) (r : Nat) (hr : Nat.beq (r % 2) 0 = true) :
    IDv 2 (Int.ofNat M * q + Int.ofNat r) := by
  obtain ⟨c, hc⟩ := mod_rel 2 (Nat.succ_pos 1) r
  rw [LibMod.beq_true hr] at hc
  refine ⟨Int.ofNat m2 * q + c, ?_⟩
  have e : Int.ofNat r = Int.ofNat 2 * c := by rw [← hc]; lib_int
  rw [hM, e]; lib_int

/-- the first equation modulo M -/
theorem lin1 (M c1 c2 : Nat) (n d U V Z : Int) (ru rv rz : Nat)
    (sU : IDv (Int.ofNat M) (U * U - Int.ofNat (ru * ru))) (sV : IDv (Int.ofNat M) (V * V - Int.ofNat (rv * rv)))
    (sZ : IDv (Int.ofNat M) (Z * Z - Int.ofNat (rz * rz)))
    (hc1 : IDv (Int.ofNat M) (Int.ofNat c1 + n)) (hc2 : IDv (Int.ofNat M) (Int.ofNat c2 + d))
    (e1 : U * U - n * (Z * Z) = d * (V * V)) :
    IDv (Int.ofNat M) (Int.ofNat (ru * ru + c1 * (rz * rz) + c2 * (rv * rv))) := by
  obtain ⟨a1, ea1⟩ := sU
  obtain ⟨a2, ea2⟩ := sV
  obtain ⟨a3, ea3⟩ := sZ
  obtain ⟨b1, eb1⟩ := hc1
  obtain ⟨b2, eb2⟩ := hc2
  refine ⟨-a1 - a3 * Int.ofNat c1 - a2 * Int.ofNat c2 + b1 * (Z * Z) + b2 * (V * V), ?_⟩
  have e : Int.ofNat (ru * ru + c1 * (rz * rz) + c2 * (rv * rv))
      = -(U * U - Int.ofNat (ru * ru)) - (Z * Z - Int.ofNat (rz * rz)) * Int.ofNat c1
        - (V * V - Int.ofNat (rv * rv)) * Int.ofNat c2 + (Int.ofNat c1 + n) * (Z * Z) + (Int.ofNat c2 + d) * (V * V)
        + (U * U - n * (Z * Z) - d * (V * V)) := by lib_int
  have e0 : U * U - n * (Z * Z) - d * (V * V) = 0 := by rw [e1]; lib_int
  rw [e, e0, ea1, ea2, ea3, eb1, eb2]; lib_int

/-- the second equation modulo M -/
theorem lin2 (M c3 c4 c5 : Nat) (n d U W Z : Int) (ru rw' rz : Nat)
    (sU : IDv (Int.ofNat M) (U * U - Int.ofNat (ru * ru))) (sW : IDv (Int.ofNat M) (W * W - Int.ofNat (rw' * rw')))
    (sZ : IDv (Int.ofNat M) (Z * Z - Int.ofNat (rz * rz)))
    (hc3 : IDv (Int.ofNat M) (Int.ofNat c3 - d)) (hc4 : IDv (Int.ofNat M) (Int.ofNat c4 - d * n))
    (hc5 : IDv (Int.ofNat M) (Int.ofNat c5 + 1))
    (e2 : d * (U * U + n * (Z * Z)) = W * W) :
    IDv (Int.ofNat M) (Int.ofNat (c3 * (ru * ru) + c4 * (rz * rz) + c5 * (rw' * rw'))) := by
  obtain ⟨a1, ea1⟩ := sU
  obtain ⟨a2, ea2⟩ := sW
  obtain ⟨a3, ea3⟩ := sZ
  obtain ⟨b3, eb3⟩ := hc3
  obtain ⟨b4, eb4⟩ := hc4
  obtain ⟨b5, eb5⟩ := hc5
  refine ⟨-a1 * Int.ofNat c3 - a3 * Int.ofNat c4 - a2 * Int.ofNat c5 + b3 * (U * U) + b4 * (Z * Z) + b5 * (W * W), ?_⟩
  have e : Int.ofNat (c3 * (ru * ru) + c4 * (rz * rz) + c5 * (rw' * rw'))
      = -(U * U - Int.ofNat (ru * ru)) * Int.ofNat c3 - (Z * Z - Int.ofNat (rz * rz)) * Int.ofNat c4
        - (W * W - Int.ofNat (rw' * rw')) * Int.ofNat c5
        + (Int.ofNat c3 - d) * (U * U) + (Int.ofNat c4 - d * n) * (Z * Z) + (Int.ofNat c5 + 1) * (W * W)
        + (d * (U * U + n * (Z * Z)) - W * W) := by lib_int
  have e0 : d * (U * U + n * (Z * Z)) - W * W = 0 := by rw [e2]; lib_int
  rw [e, e0, ea1, ea2, ea3, eb3, eb4, eb5]; lib_int

/-- **2-adic obstruction table.** -/
theorem adic2 (M m2 c1 c2 c3 c4 c5 : Nat) (n d : Int) (hM : 0 < M) (hMe : M = 2 * m2)
    (hc1 : IDv (Int.ofNat M) (Int.ofNat c1 + n)) (hc2 : IDv (Int.ofNat M) (Int.ofNat c2 + d))
    (hc3 : IDv (Int.ofNat M) (Int.ofNat c3 - d)) (hc4 : IDv (Int.ofNat M) (Int.ofNat c4 - d * n))
    (hc5 : IDv (Int.ofNat M) (Int.ofNat c5 + 1))
    (ht : tab2 M c1 c2 c3 c4 c5 = true)
    (U V W Z : Int) (e1 : U * U - n * (Z * Z) = d * (V * V)) (e2 : d * (U * U + n * (Z * Z)) = W * W) :
    IDv 2 U ∧ IDv 2 Z := by
  obtain ⟨qu, ru, hru, hU⟩ := IntDivMod.int_divmod M hM U
  obtain ⟨qv, rv, hrv, hV⟩ := IntDivMod.int_divmod M hM V
  obtain ⟨qw, rw', hrw, hW⟩ := IntDivMod.int_divmod M hM W
  obtain ⟨qz, rz, hrz, hZ⟩ := IntDivMod.int_divmod M hM Z
  have sU := sq_res M qu ru
  have sV := sq_res M qv rv
  have sW := sq_res M qw rw'
  have sZ := sq_res M qz rz
  rw [← hU] at sU
  rw [← hV] at sV
  rw [← hW] at sW
  rw [← hZ] at sZ
  have m1 := lin1 M c1 c2 n d U V Z ru rv rz sU sV sZ hc1 hc2 e1
  have m2' := lin2 M c3 c4 c5 n d U W Z ru rw' rz sU sW sZ hc3 hc4 hc5 e2
  have hrow := tab2_row ht hru hrv hrw hrz
  have hpar := imp_mp hrow (by rw [mod_zero_of hM m1, mod_zero_of hM m2']; rfl)
  exact ⟨by rw [hU]; exact even_of M m2 hMe qu ru (and_left hpar), by rw [hZ]; exact even_of M m2 hMe qz rz (and_right hpar)⟩

end Adic2

#print axioms Adic2.tab2_row
#print axioms Adic2.sq_res
#print axioms Adic2.idv_add
#print axioms Adic2.idv_zero
#print axioms Adic2.mod_zero_of
#print axioms Adic2.even_of
#print axioms Adic2.lin1
#print axioms Adic2.lin2
#print axioms Adic2.adic2
