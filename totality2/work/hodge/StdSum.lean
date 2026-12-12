/-
  hodge/StdSum.lean — T41 cycle 103: piece 2 of "standard characters are Hodge for every m".

  Lean 4 core plus hodge/Reindex, FTAChain/QRChain rem lemmas, lib/Semi. With d = d′+1, q = q′+1,
  m = dq and x = r + sq (r < q):
    point      ⟨x + jq⟩_m = r + ⟨s + j⟩_d · q
    rot_sum    Σ_{j<d} ⟨x + jq⟩_m = Σ_{j<d} (r + jq)        (j ↦ ⟨s + j⟩_d is a bijection, inverse ⟨j + d′s⟩_d)
-/
import hodge.Reindex
import lib.Semi

namespace StdSum
open FTAChain FrobChain QRChain ESChain Reindex

theorem point (d' q' r s j : Nat) (hr : r < q' + 1) :
    rem ((d' + 1) * (q' + 1)) (r + s * (q' + 1) + j * (q' + 1)) = r + rem (d' + 1) (s + j) * (q' + 1) := by
  have ⟨c, ρ, k, hsj, hρ, hrem⟩ := rem_spec d' (s + j)
  have hM : (d' + 1) * (q' + 1) = (d' * (q' + 1) + q') + 1 := by lib_nat
  have e : r + s * (q' + 1) + j * (q' + 1) = c * ((d' * (q' + 1) + q') + 1) + (r + ρ * (q' + 1)) := by
    have : r + s * (q' + 1) + j * (q' + 1) = r + (s + j) * (q' + 1) := by lib_nat
    rw [this, hsj]; lib_nat
  rw [hM, e, rem_add_mul, hrem]
  apply rem_of_lt
  -- r + ρ(q'+1) < (d'+1)(q'+1): ρ ≤ d'
  have hρd : ρ + 1 ≤ d' + 1 := by rw [← hρ]; exact Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le k)) ρ
  have b1 : r + ρ * (q' + 1) < (ρ + 1) * (q' + 1) := by
    rw [show (ρ + 1) * (q' + 1) = ρ * (q' + 1) + (q' + 1) by lib_nat, Nat.add_comm r]
    exact Nat.add_lt_add_left hr _
  have b2 : (ρ + 1) * (q' + 1) ≤ (d' + 1) * (q' + 1) := Nat.mul_le_mul_right _ hρd
  rw [← hM]; exact Nat.lt_of_lt_of_le b1 b2

theorem rot_sum (d' q' r s : Nat) (hr : r < q' + 1) :
    sumTo (d' + 1) (fun j => rem ((d' + 1) * (q' + 1)) (r + s * (q' + 1) + j * (q' + 1)))
      = sumTo (d' + 1) (fun j => r + j * (q' + 1)) := by
  rw [sum_ext _ _ (fun j => (fun i => r + i * (q' + 1)) (rem (d' + 1) (s + j)))
    (fun j _ => point d' q' r s j hr)]
  apply reindex (d' + 1) (fun i => r + i * (q' + 1)) (fun j => rem (d' + 1) (s + j))
    (fun j => rem (d' + 1) (j + d' * s))
  · intro k _; exact rem_lt' d' _
  · intro j _; exact rem_lt' d' _
  · intro k hk
    show rem (d' + 1) (rem (d' + 1) (s + k) + d' * s) = k
    rw [rem_add_congr d' _ (s + k) _ (rem_idem d' _),
      show s + k + d' * s = s * (d' + 1) + k by lib_nat, rem_add_mul, rem_of_lt _ _ hk]
  · intro j hj
    show rem (d' + 1) (s + rem (d' + 1) (j + d' * s)) = j
    rw [rem_add_congr' d' _ (j + d' * s) s (rem_idem d' _),
      show s + (j + d' * s) = s * (d' + 1) + j by lib_nat, rem_add_mul, rem_of_lt _ _ hj]

end StdSum

#print axioms StdSum.point
#print axioms StdSum.rot_sum
