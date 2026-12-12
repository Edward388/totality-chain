/-
  lib/ChebUComp.lean — T46 shared library: composition rule for Chebyshev polynomials of the second kind,
  coefficientwise, over any commutative ring:
    compP_lin0    (c x) ∘ q ≡ c q
    u_comp        (U_m ∘ T_(n+1)) · U_n ≡ U_(m(n+1)+n)          (i.e. U_(MN-1) = U_(M-1)(T_N) U_(N-1))
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ChebTU
import lib.ChebMix
import lib.ChebComp

namespace LibChebUComp
open DetChain LibRing LibPoly LibSylvRes LibSylvScal LibCfMul LibCfRing LibResCoprime LibPolyComp LibCompLaws
  LibChebPoly LibChebU LibChebMix LibChebTU

variable {R : Type} (K : CRing R)

theorem compP_lin0 (q : List R) (c : R) : CEq K (compP K q [K.zero, c]) (mulC K c q) := fun i => by
  have h1 : CEq K (compP K q [c]) [c] := fun k => by
    rw [cf_compP_cons, cf_mulP_zero_r K q (compP K q []) (fun _ => rfl)]; lib_ring
  rw [cf_compP_cons, cf_single0, cf_mulP_congr K q q (compP K q [c]) [c] (fun _ => rfl) h1,
    LibResMulFirstAll.cf_mulP_comm, LibCompLaws.cf_mulP_single, cf_mulC]; lib_ring

def UC (n m : Nat) : Prop := CEq K (mulP K (compP K (chT K (n + 1)) (chU K m)) (chU K n)) (chU K (m * (n + 1) + n))

theorem uc0 (n : Nat) : UC K n 0 := fun j => by
  rw [cf_mulP_congr K (compP K (chT K (n + 1)) (chU K 0)) [K.one] (chU K n) (chU K n)
      (LibChebComp.comp_T0 K (chT K (n + 1))) (fun _ => rfl) j, LibResMulFirstAll.cf_one_mul,
    show 0 * (n + 1) + n = n by lib_nat]

theorem uc1 (n : Nat) : UC K n 1 := fun j => by
  rw [cf_mulP_congr K (compP K (chT K (n + 1)) (chU K 1)) (mulC K (two K) (chT K (n + 1))) (chU K n) (chU K n)
      (compP_lin0 K (chT K (n + 1)) (two K)) (fun _ => rfl) j, cf_mulP_mulC, ← cf_mulC,
    tu_double K n j, show 1 * (n + 1) + n = 2 * n + 1 by lib_nat]

theorem uc_step (n m : Nat) (h0 : UC K n m) (h1 : UC K n (m + 1)) : UC K n (m + 2) := fun j => by
  have hE : CEq K (compP K (chT K (n + 1)) (chU K (m + 2)))
      (addP K (mulP K (chT K (n + 1)) (mulC K (two K) (compP K (chT K (n + 1)) (chU K (m + 1)))))
        (mulC K (K.neg K.one) (compP K (chT K (n + 1)) (chU K m)))) := fun i => by
    show cf K (compP K (chT K (n + 1)) (addP K (K.zero :: mulC K (two K) (chU K (m + 1))) (mulC K (K.neg K.one) (chU K m)))) i = _
    rw [compP_add, cf_addP, cf_compP_cons, cf_single0, compP_mulC, cf_mulC, cf_addP, cf_mulC,
      cf_mulP_congr K (chT K (n + 1)) (chT K (n + 1)) _ (mulC K (two K) (compP K (chT K (n + 1)) (chU K (m + 1))))
        (fun _ => rfl) (compP_mulC K (chT K (n + 1)) (two K) (chU K (m + 1))) i]
    lib_ring
  have hV : CEq K (mulP K (mulC K (two K) (compP K (chT K (n + 1)) (chU K (m + 1)))) (chU K n))
      (mulC K (two K) (chU K (n + 1 + (m * (n + 1) + n)))) := fun i => by
    rw [cf_mulP_mulC, h1 i, cf_mulC, show (m + 1) * (n + 1) + n = n + 1 + (m * (n + 1) + n) by lib_nat]
  rw [cf_mulP_congr K _ _ (chU K n) (chU K n) hE (fun _ => rfl) j, cf_mulP_addP_l, cf_mulP_mulC, h0 j, cf_mulP_assoc,
    cf_mulP_congr K (chT K (n + 1)) (chT K (n + 1)) _ _ (fun _ => rfl) hV j,
    LibResMulFirstAll.cf_mulP_comm, cf_mulP_mulC, LibResMulFirstAll.cf_mulP_comm,
    (mf_pair K (n + 1)).1 (m * (n + 1) + n) j,
    show (m + 2) * (n + 1) + n = n + 1 + (n + 1) + (m * (n + 1) + n) by lib_nat]
  lib_ring

theorem uc_pair (n : Nat) : ∀ m : Nat, And (UC K n m) (UC K n (m + 1))
  | 0 => ⟨uc0 K n, uc1 K n⟩
  | m + 1 => ⟨(uc_pair n m).2, uc_step K n m (uc_pair n m).1 (uc_pair n m).2⟩

/-- **Composition rule for U.** `(U_m ∘ T_(n+1)) · U_n ≡ U_(m(n+1)+n)`. -/
theorem u_comp (m n : Nat) : CEq K (mulP K (compP K (chT K (n + 1)) (chU K m)) (chU K n)) (chU K (m * (n + 1) + n)) :=
  (uc_pair K n m).1

theorem demo_uc : (List.range 9).map (cf LibInt.intR (mulP LibInt.intR (compP LibInt.intR (chT LibInt.intR 3) (chU LibInt.intR 2)) (chU LibInt.intR 2)))
    = (List.range 9).map (cf LibInt.intR (chU LibInt.intR 8)) := by decide

end LibChebUComp

#print axioms LibChebUComp.compP_lin0
#print axioms LibChebUComp.uc0
#print axioms LibChebUComp.uc1
#print axioms LibChebUComp.uc_step
#print axioms LibChebUComp.uc_pair
#print axioms LibChebUComp.u_comp
#print axioms LibChebUComp.demo_uc
