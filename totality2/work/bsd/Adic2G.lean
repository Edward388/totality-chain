/-
  bsd/Adic2G.lean — T39 (goal G289f-4h-6, tool): the 2-adic obstruction of bsd/Adic2 for a class (d₁, d₂) with any
  first coordinate d₁: for integers U, V, W, Z with
      a·U² − n·Z² = d·V²,   e·U² + f·Z² = W²
  (a = d₁, d = d₂, e = d₁²d₂, f = d₁d₂n for the 2-cover of E_n), the table tab2G M c₀ … c₅ (c₀ ≡ a, c₁ ≡ −n,
  c₂ ≡ −d, c₃ ≡ e, c₄ ≡ f, c₅ ≡ −1 mod M) saying every residue solution has U and Z even gives 2 ∣ U and 2 ∣ Z.
    row2G, tab2G, tab2G_row, lin1G, lin2G, adic2G
  Lean 4 core plus bsd/Adic2.
-/
import bsd.Adic2

namespace Adic2G
open LibGcd LibInt SqRes Res97b Adic2

def row2G (M c0 c1 c2 c3 c4 c5 u v w z : Nat) : Bool :=
  imp (Nat.beq ((c0 * (u * u) + c1 * (z * z) + c2 * (v * v)) % M) 0 &&
      Nat.beq ((c3 * (u * u) + c4 * (z * z) + c5 * (w * w)) % M) 0)
    (Nat.beq (u % 2) 0 && Nat.beq (z % 2) 0)

def tab2G (M c0 c1 c2 c3 c4 c5 : Nat) : Bool :=
  allBelow (fun u => allBelow (fun v => allBelow (fun w => allBelow (fun z => row2G M c0 c1 c2 c3 c4 c5 u v w z) M) M) M) M

theorem tab2G_row {M c0 c1 c2 c3 c4 c5 : Nat} (ht : tab2G M c0 c1 c2 c3 c4 c5 = true) {u v w z : Nat}
    (hu : u < M) (hv : v < M) (hw : w < M) (hz : z < M) : row2G M c0 c1 c2 c3 c4 c5 u v w z = true :=
  all_below _ M z (all_below _ M w (all_below _ M v (all_below _ M u ht hu) hv) hw) hz

/-- the first equation modulo M -/
theorem lin1G (M c0 c1 c2 : Nat) (a n d U V Z : Int) (ru rv rz : Nat)
    (sU : IDv (Int.ofNat M) (U * U - Int.ofNat (ru * ru))) (sV : IDv (Int.ofNat M) (V * V - Int.ofNat (rv * rv)))
    (sZ : IDv (Int.ofNat M) (Z * Z - Int.ofNat (rz * rz)))
    (hc0 : IDv (Int.ofNat M) (Int.ofNat c0 - a))
    (hc1 : IDv (Int.ofNat M) (Int.ofNat c1 + n)) (hc2 : IDv (Int.ofNat M) (Int.ofNat c2 + d))
    (e1 : a * (U * U) - n * (Z * Z) = d * (V * V)) :
    IDv (Int.ofNat M) (Int.ofNat (c0 * (ru * ru) + c1 * (rz * rz) + c2 * (rv * rv))) := by
  obtain ⟨a1, ea1⟩ := sU
  obtain ⟨a2, ea2⟩ := sV
  obtain ⟨a3, ea3⟩ := sZ
  obtain ⟨b0, eb0⟩ := hc0
  obtain ⟨b1, eb1⟩ := hc1
  obtain ⟨b2, eb2⟩ := hc2
  refine ⟨-a1 * Int.ofNat c0 - a3 * Int.ofNat c1 - a2 * Int.ofNat c2 + b0 * (U * U) + b1 * (Z * Z) + b2 * (V * V), ?_⟩
  have e : Int.ofNat (c0 * (ru * ru) + c1 * (rz * rz) + c2 * (rv * rv))
      = -(U * U - Int.ofNat (ru * ru)) * Int.ofNat c0 - (Z * Z - Int.ofNat (rz * rz)) * Int.ofNat c1
        - (V * V - Int.ofNat (rv * rv)) * Int.ofNat c2 + (Int.ofNat c0 - a) * (U * U)
        + (Int.ofNat c1 + n) * (Z * Z) + (Int.ofNat c2 + d) * (V * V)
        + (a * (U * U) - n * (Z * Z) - d * (V * V)) := by lib_int
  have e0 : a * (U * U) - n * (Z * Z) - d * (V * V) = 0 := by rw [e1]; lib_int
  rw [e, e0, ea1, ea2, ea3, eb0, eb1, eb2]; lib_int

/-- the second equation modulo M -/
theorem lin2G (M c3 c4 c5 : Nat) (e f U W Z : Int) (ru rw' rz : Nat)
    (sU : IDv (Int.ofNat M) (U * U - Int.ofNat (ru * ru))) (sW : IDv (Int.ofNat M) (W * W - Int.ofNat (rw' * rw')))
    (sZ : IDv (Int.ofNat M) (Z * Z - Int.ofNat (rz * rz)))
    (hc3 : IDv (Int.ofNat M) (Int.ofNat c3 - e)) (hc4 : IDv (Int.ofNat M) (Int.ofNat c4 - f))
    (hc5 : IDv (Int.ofNat M) (Int.ofNat c5 + 1))
    (e2 : e * (U * U) + f * (Z * Z) = W * W) :
    IDv (Int.ofNat M) (Int.ofNat (c3 * (ru * ru) + c4 * (rz * rz) + c5 * (rw' * rw'))) := by
  obtain ⟨a1, ea1⟩ := sU
  obtain ⟨a2, ea2⟩ := sW
  obtain ⟨a3, ea3⟩ := sZ
  obtain ⟨b3, eb3⟩ := hc3
  obtain ⟨b4, eb4⟩ := hc4
  obtain ⟨b5, eb5⟩ := hc5
  refine ⟨-a1 * Int.ofNat c3 - a3 * Int.ofNat c4 - a2 * Int.ofNat c5 + b3 * (U * U) + b4 * (Z * Z) + b5 * (W * W), ?_⟩
  have e' : Int.ofNat (c3 * (ru * ru) + c4 * (rz * rz) + c5 * (rw' * rw'))
      = -(U * U - Int.ofNat (ru * ru)) * Int.ofNat c3 - (Z * Z - Int.ofNat (rz * rz)) * Int.ofNat c4
        - (W * W - Int.ofNat (rw' * rw')) * Int.ofNat c5
        + (Int.ofNat c3 - e) * (U * U) + (Int.ofNat c4 - f) * (Z * Z) + (Int.ofNat c5 + 1) * (W * W)
        + (e * (U * U) + f * (Z * Z) - W * W) := by lib_int
  have e0 : e * (U * U) + f * (Z * Z) - W * W = 0 := by rw [e2]; lib_int
  rw [e', e0, ea1, ea2, ea3, eb3, eb4, eb5]; lib_int

/-- **2-adic obstruction table, any first coordinate.** -/
theorem adic2G (M m2 c0 c1 c2 c3 c4 c5 : Nat) (a n d e f : Int) (hM : 0 < M) (hMe : M = 2 * m2)
    (hc0 : IDv (Int.ofNat M) (Int.ofNat c0 - a))
    (hc1 : IDv (Int.ofNat M) (Int.ofNat c1 + n)) (hc2 : IDv (Int.ofNat M) (Int.ofNat c2 + d))
    (hc3 : IDv (Int.ofNat M) (Int.ofNat c3 - e)) (hc4 : IDv (Int.ofNat M) (Int.ofNat c4 - f))
    (hc5 : IDv (Int.ofNat M) (Int.ofNat c5 + 1))
    (ht : tab2G M c0 c1 c2 c3 c4 c5 = true)
    (U V W Z : Int) (e1 : a * (U * U) - n * (Z * Z) = d * (V * V)) (e2 : e * (U * U) + f * (Z * Z) = W * W) :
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
  have m1 := lin1G M c0 c1 c2 a n d U V Z ru rv rz sU sV sZ hc0 hc1 hc2 e1
  have m2' := lin2G M c3 c4 c5 e f U W Z ru rw' rz sU sW sZ hc3 hc4 hc5 e2
  have hrow := tab2G_row ht hru hrv hrw hrz
  have hpar := imp_mp hrow (by rw [mod_zero_of hM m1, mod_zero_of hM m2']; rfl)
  exact ⟨by rw [hU]; exact even_of M m2 hMe qu ru (and_left hpar), by rw [hZ]; exact even_of M m2 hMe qz rz (and_right hpar)⟩

end Adic2G

#print axioms Adic2G.tab2G_row
#print axioms Adic2G.lin1G
#print axioms Adic2G.lin2G
#print axioms Adic2G.adic2G
