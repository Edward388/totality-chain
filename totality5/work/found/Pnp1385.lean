/-
  T330 piece 1385. found/Pnp1385 -- fixed-width binary codes (route (a)-2, step (viii), PNP_MAP note 91
  progress 73; for the honest witness, whose skeleton table holds the cells of H in fixed width):
  hlf v is the half of v with its parity bit, by recursion on v (hlf_spec: v = 2 q + bit); bitsW k v
  is the k-bit least-significant-first code of v (len_bitsW), and binV (bitsW k v) = v when
  v < 2^k (binV_bitsW). No division or remainder of the core library is used).

  hlf, bitsW; hlf_spec, len_bitsW, half_lt, binV_bitsW.
    * bitsW; len_bitsW, binV_bitsW.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1384

namespace Found.Pnp1385

open Found.Pnp774 (binV)
open Found.Pnp1179 (pw)
open Found.Pnp1372 (bitN)

def hlf : Nat -> Prod Nat Bool
  | 0 => (0, false)
  | v + 1 => match hlf v with
    | (q, false) => (q, true)
    | (q, true) => (q + 1, false)

def bitsW : Nat -> Nat -> List Bool
  | 0, _ => []
  | k + 1, v => (hlf v).2 :: bitsW k (hlf v).1

theorem hlf_spec : forall v : Nat, v = 2 * (hlf v).1 + bitN (hlf v).2
  | 0 => rfl
  | v + 1 => by
    have ih := hlf_spec v
    show v + 1 = 2 * (match hlf v with | (q, false) => (q, true) | (q, true) => (q + 1, false)).1 +
      bitN (match hlf v with | (q, false) => (q, true) | (q, true) => (q + 1, false)).2
    revert ih
    cases hlf v with
    | mk q b =>
      cases b with
      | false => intro ih; show v + 1 = 2 * q + 1; rw [ih]; rfl
      | true =>
        intro ih; show v + 1 = 2 * (q + 1) + 0; rw [ih]
        show 2 * q + 1 + 1 = 2 * (q + 1) + 0; lib_nat

theorem len_bitsW : forall k v, (bitsW k v).length = k
  | 0, _ => rfl
  | k + 1, v => congrArg Nat.succ (len_bitsW k (hlf v).1)

theorem half_lt (k q c : Nat) (h : 2 * q + c < 2 * pw 2 k) : q < pw 2 k := by
  cases Nat.lt_or_ge q (pw 2 k) with
  | inl hl => exact hl
  | inr hg =>
    have u : 2 * pw 2 k <= 2 * q + c := Nat.le_trans (Nat.mul_le_mul_left 2 hg) (Nat.le_add_right _ c)
    exact absurd (Nat.lt_of_lt_of_le h u) (Nat.lt_irrefl _)

theorem binV_bitsW : forall k v, v < pw 2 k -> binV (bitsW k v) = v
  | 0, v, h => by
    cases v with
    | zero => rfl
    | succ v => exact absurd h (Nat.not_lt_zero _ |> fun f => fun g => f (Nat.lt_of_succ_lt_succ g))
  | k + 1, v, h => by
    have hs := hlf_spec v
    have hq : (hlf v).1 < pw 2 k := by
      rw [hs] at h; exact half_lt k _ _ h
    have ih := binV_bitsW k (hlf v).1 hq
    show binV ((hlf v).2 :: bitsW k (hlf v).1) = v
    revert hs ih
    cases (hlf v).2 with
    | false => intro hs ih; show 2 * binV (bitsW k (hlf v).1) = v; rw [ih]; exact hs.symm
    | true => intro hs ih; show 2 * binV (bitsW k (hlf v).1) + 1 = v; rw [ih]; exact hs.symm

end Found.Pnp1385

#print axioms Found.Pnp1385.hlf_spec
#print axioms Found.Pnp1385.len_bitsW
#print axioms Found.Pnp1385.half_lt
#print axioms Found.Pnp1385.binV_bitsW
