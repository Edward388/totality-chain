/-
  bsd/Adic2S.lean — T39 (goal G289f-4h-7, tool): bsd/Adic2G with a smaller table: rows over (u, z) only, the
  existence of v and w checked by anyBelow, so the table has M² rows of cost M (M³ in all instead of M⁴) — needed
  for M = 64. Same statement as Adic2G.adic2G.
    row2S, tab2S, tab2S_row, and_tt, adic2S
  Lean 4 core plus bsd/Adic2G.
-/
import bsd.Adic2G

namespace Adic2S
open LibGcd LibInt SqRes Res97b Adic2 Adic2G

def row2S (M c0 c1 c2 c3 c4 c5 u z : Nat) : Bool :=
  imp (anyBelow (fun v => Nat.beq ((c0 * (u * u) + c1 * (z * z) + c2 * (v * v)) % M) 0) M &&
      anyBelow (fun w => Nat.beq ((c3 * (u * u) + c4 * (z * z) + c5 * (w * w)) % M) 0) M)
    (Nat.beq (u % 2) 0 && Nat.beq (z % 2) 0)

def tab2S (M c0 c1 c2 c3 c4 c5 : Nat) : Bool :=
  allBelow (fun u => allBelow (fun z => row2S M c0 c1 c2 c3 c4 c5 u z) M) M

theorem tab2S_row {M c0 c1 c2 c3 c4 c5 : Nat} (ht : tab2S M c0 c1 c2 c3 c4 c5 = true) {u z : Nat}
    (hu : u < M) (hz : z < M) : row2S M c0 c1 c2 c3 c4 c5 u z = true :=
  all_below _ M z (all_below _ M u ht hu) hz

theorem and_tt : ∀ {a b : Bool}, a = true → b = true → (a && b) = true
  | true, true, _, _ => rfl

/-- **2-adic obstruction, M³ table.** -/
theorem adic2S (M m2 c0 c1 c2 c3 c4 c5 : Nat) (a n d e f : Int) (hM : 0 < M) (hMe : M = 2 * m2)
    (hc0 : IDv (Int.ofNat M) (Int.ofNat c0 - a))
    (hc1 : IDv (Int.ofNat M) (Int.ofNat c1 + n)) (hc2 : IDv (Int.ofNat M) (Int.ofNat c2 + d))
    (hc3 : IDv (Int.ofNat M) (Int.ofNat c3 - e)) (hc4 : IDv (Int.ofNat M) (Int.ofNat c4 - f))
    (hc5 : IDv (Int.ofNat M) (Int.ofNat c5 + 1))
    (ht : tab2S M c0 c1 c2 c3 c4 c5 = true)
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
  have a1 := any_below (fun v => Nat.beq ((c0 * (ru * ru) + c1 * (rz * rz) + c2 * (v * v)) % M) 0) M rv hrv (mod_zero_of hM m1)
  have a2 := any_below (fun w => Nat.beq ((c3 * (ru * ru) + c4 * (rz * rz) + c5 * (w * w)) % M) 0) M rw' hrw (mod_zero_of hM m2')
  have hrow := tab2S_row ht hru hrz
  have hpar := imp_mp hrow (and_tt a1 a2)
  exact ⟨by rw [hU]; exact even_of M m2 hMe qu ru (and_left hpar), by rw [hZ]; exact even_of M m2 hMe qz rz (and_right hpar)⟩

end Adic2S

#print axioms Adic2S.tab2S_row
#print axioms Adic2S.and_tt
#print axioms Adic2S.adic2S
