/-
  ns/GridAcP.lean — T37 goal NS-CN1c-9e4c (the acute hypothesis of the lattice step for the extended field): if
  on the box |c_i| <= hK the coordinate functions F_i satisfy the acute bound 2 Σ F_i(c) c_i − Σ c_i^2 + Asq0 >= 0
  and |F_i(c)| <= B_i, then the extended field Pext (ns/GridHP) satisfies it at every list v of naturals, also
  outside the box, with Asq0 + Σ B_i^2 (ns/GridExt.ext_sum): this is hypothesis hacP of ns/GridStepA.
    sum_lin2, sum_sq_le, sum_key    sums of combinations
    ext_hacP               the statement
  Lean 4 core plus ns/GridHP. Proofs by hand.
-/
import ns.GridHP

namespace GridAcP
open LibRat LibRing Kuhn3 GridMap BdLip GridClamp GridNbr GridExt GridHP AcuteSum

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

theorem sum_lin2 (f g : Nat → Q) : ∀ m : Nat,
    sumQ (fun i => A (A (f i) (f i)) (N (g i))) m = A (A (sumQ f m) (sumQ f m)) (N (sumQ g m))
  | 0 => by
    show ratR.zero = A (A ratR.zero ratR.zero) (N ratR.zero)
    lib_ring
  | m + 1 => by
    show A (sumQ (fun i => A (A (f i) (f i)) (N (g i))) m) (A (A (f m) (f m)) (N (g m)))
      = A (A (A (sumQ f m) (f m)) (A (sumQ f m) (f m))) (N (A (sumQ g m) (g m)))
    rw [sum_lin2 f g m]
    lib_ring

theorem sum_sq_le (x B : Nat → Q) : ∀ m : Nat, (∀ i, i < m → Bd (x i) (B i)) →
    ratPos.nn (A (sumQ (fun i => M (B i) (B i)) m) (N (sumQ (fun i => M (x i) (x i)) m)))
  | 0, _ => by
    have e : A ratR.zero (N ratR.zero) = M ratR.zero ratR.zero := by lib_ring
    show ratPos.nn (A ratR.zero (N ratR.zero))
    rw [e]
    exact ratPos.nn_sq _
  | m + 1, h => by
    have ih := sum_sq_le x B m (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have hm := h m (Nat.lt_succ_self m)
    have t : ratPos.nn (M (A (B m) (N (x m))) (A (B m) (x m))) := ratPos.nn_mul _ _ hm.1 hm.2
    have e : A (A (sumQ (fun i => M (B i) (B i)) m) (M (B m) (B m))) (N (A (sumQ (fun i => M (x i) (x i)) m) (M (x m) (x m))))
        = A (A (sumQ (fun i => M (B i) (B i)) m) (N (sumQ (fun i => M (x i) (x i)) m))) (M (A (B m) (N (x m))) (A (B m) (x m))) := by
      lib_ring
    show ratPos.nn (A (A (sumQ (fun i => M (B i) (B i)) m) (M (B m) (B m))) (N (A (sumQ (fun i => M (x i) (x i)) m) (M (x m) (x m)))))
    rw [e]
    exact ratPos.nn_add _ _ ih t

/-- Two sums of combinations, from a pointwise identity. -/
theorem sum_key (u w p q r s : Nat → Q)
    (hpt : ∀ i, A (A (u i) (u i)) (N (w i)) = A (A (A (A (p i) (p i)) (N (q i))) (N (r i))) (s i)) : ∀ m : Nat,
    A (A (sumQ u m) (sumQ u m)) (N (sumQ w m))
      = A (A (A (A (sumQ p m) (sumQ p m)) (N (sumQ q m))) (N (sumQ r m))) (sumQ s m)
  | 0 => by
    show A (A ratR.zero ratR.zero) (N ratR.zero)
      = A (A (A (A ratR.zero ratR.zero) (N ratR.zero)) (N ratR.zero)) ratR.zero
    lib_ring
  | m + 1 => by
    show A (A (A (sumQ u m) (u m)) (A (sumQ u m) (u m))) (N (A (sumQ w m) (w m)))
      = A (A (A (A (A (sumQ p m) (p m)) (A (sumQ p m) (p m))) (N (A (sumQ q m) (q m)))) (N (A (sumQ r m) (r m))))
          (A (sumQ s m) (s m))
    have ih := sum_key u w p q r s hpt m
    have hm := hpt m
    have e1 : A (A (A (sumQ u m) (u m)) (A (sumQ u m) (u m))) (N (A (sumQ w m) (w m)))
        = A (A (A (sumQ u m) (sumQ u m)) (N (sumQ w m))) (A (A (u m) (u m)) (N (w m))) := by lib_ring
    rw [e1, ih, hm]
    lib_ring

/-- **The acute hypothesis for the extended field, at every grid list.** -/
theorem ext_hacP (m : Nat) (F : Nat → (Nat → Q) → Q) (h : Q) (K : Nat) (hh : ratPos.nn h) (Asq0 : Q) (B : Nat → Q)
    (hbox : ∀ c : Nat → Q, (∀ i, i < m → Bd (c i) (M h (castN ratR K))) →
      ratPos.nn (A (A (A (sumQ (fun i => M (F i c) (c i)) m) (sumQ (fun i => M (F i c) (c i)) m))
        (N (sumQ (fun i => M (c i) (c i)) m))) Asq0))
    (hB : ∀ c : Nat → Q, (∀ i, i < m → Bd (c i) (M h (castN ratR K))) → ∀ i, i < m → Bd (F i c) (B i))
    (v : List Nat) :
    ratPos.nn (A (A (A (sumQ (fun i => M (Pext (F i) h K v i) (gs h K v i)) m)
        (sumQ (fun i => M (Pext (F i) h K v i) (gs h K v i)) m)) (N (sumQ (fun i => M (gs h K v i) (gs h K v i)) m)))
      (A Asq0 (sumQ (fun i => M (B i) (B i)) m))) := by
  have hc : ∀ i, i < m → Bd (gs h K (clv (K + K) v) i) (M h (castN ratR K)) := fun i _ => cl_box h hh K v i
  have E2 : ratPos.nn (A (A (A (sumQ (fun i => M (F i (fun j => gs h K (clv (K + K) v) j)) (gs h K (clv (K + K) v) i)) m)
      (sumQ (fun i => M (F i (fun j => gs h K (clv (K + K) v) j)) (gs h K (clv (K + K) v) i)) m))
      (N (sumQ (fun i => M (gs h K (clv (K + K) v) i) (gs h K (clv (K + K) v) i)) m))) Asq0) :=
    hbox (fun j => gs h K (clv (K + K) v) j) hc
  have E3 : ratPos.nn (A (sumQ (fun i => M (B i) (B i)) m) (N (sumQ (fun i => M (F i (fun j => gs h K (clv (K + K) v) j)) (F i (fun j => gs h K (clv (K + K) v) j))) m))) :=
    sum_sq_le (fun i => F i (fun j => gs h K (clv (K + K) v) j)) B m (hB (fun j => gs h K (clv (K + K) v) j) hc)
  have E4 : ratPos.nn (sumQ (fun i => M (Pext (F i) h K v i) (Pext (F i) h K v i)) m) :=
    sum_nn _ m (fun i _ => ratPos.nn_sq _)
  have key := sum_key (fun i => M (Pext (F i) h K v i) (gs h K v i)) (fun i => M (gs h K v i) (gs h K v i))
    (fun i => M (F i (fun j => gs h K (clv (K + K) v) j)) (gs h K (clv (K + K) v) i))
    (fun i => M (gs h K (clv (K + K) v) i) (gs h K (clv (K + K) v) i))
    (fun i => M (F i (fun j => gs h K (clv (K + K) v) j)) (F i (fun j => gs h K (clv (K + K) v) j)))
    (fun i => M (Pext (F i) h K v i) (Pext (F i) h K v i))
    (fun i => by
      show A (A (M (A (F i (fun j => gs h K (clv (K + K) v) j)) (A (gs h K v i) (N (gs h K (clv (K + K) v) i)))) (gs h K v i))
          (M (A (F i (fun j => gs h K (clv (K + K) v) j)) (A (gs h K v i) (N (gs h K (clv (K + K) v) i)))) (gs h K v i)))
          (N (M (gs h K v i) (gs h K v i)))
        = A (A (A (A (M (F i (fun j => gs h K (clv (K + K) v) j)) (gs h K (clv (K + K) v) i)) (M (F i (fun j => gs h K (clv (K + K) v) j)) (gs h K (clv (K + K) v) i)))
            (N (M (gs h K (clv (K + K) v) i) (gs h K (clv (K + K) v) i)))) (N (M (F i (fun j => gs h K (clv (K + K) v) j)) (F i (fun j => gs h K (clv (K + K) v) j)))))
            (M (A (F i (fun j => gs h K (clv (K + K) v) j)) (A (gs h K v i) (N (gs h K (clv (K + K) v) i))))
              (A (F i (fun j => gs h K (clv (K + K) v) j)) (A (gs h K v i) (N (gs h K (clv (K + K) v) i)))))
      lib_ring) m
  rw [key]
  have e : A (A (A (A (A (sumQ (fun i => M (F i (fun j => gs h K (clv (K + K) v) j)) (gs h K (clv (K + K) v) i)) m)
        (sumQ (fun i => M (F i (fun j => gs h K (clv (K + K) v) j)) (gs h K (clv (K + K) v) i)) m))
        (N (sumQ (fun i => M (gs h K (clv (K + K) v) i) (gs h K (clv (K + K) v) i)) m)))
        (N (sumQ (fun i => M (F i (fun j => gs h K (clv (K + K) v) j)) (F i (fun j => gs h K (clv (K + K) v) j))) m)))
        (sumQ (fun i => M (Pext (F i) h K v i) (Pext (F i) h K v i)) m))
      (A Asq0 (sumQ (fun i => M (B i) (B i)) m))
      = A (A (A (A (A (sumQ (fun i => M (F i (fun j => gs h K (clv (K + K) v) j)) (gs h K (clv (K + K) v) i)) m)
        (sumQ (fun i => M (F i (fun j => gs h K (clv (K + K) v) j)) (gs h K (clv (K + K) v) i)) m))
        (N (sumQ (fun i => M (gs h K (clv (K + K) v) i) (gs h K (clv (K + K) v) i)) m))) Asq0)
        (A (sumQ (fun i => M (B i) (B i)) m) (N (sumQ (fun i => M (F i (fun j => gs h K (clv (K + K) v) j)) (F i (fun j => gs h K (clv (K + K) v) j))) m))))
        (sumQ (fun i => M (Pext (F i) h K v i) (Pext (F i) h K v i)) m) := by
    lib_ring
  rw [e]
  exact ratPos.nn_add _ _ (ratPos.nn_add _ _ E2 E3) E4

end GridAcP

#print axioms GridAcP.sum_lin2
#print axioms GridAcP.sum_sq_le
#print axioms GridAcP.sum_key
#print axioms GridAcP.ext_hacP
