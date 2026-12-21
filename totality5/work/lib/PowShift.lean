/-
  lib/PowShift.lean — T46 shared library: the change of basis x^i ↦ (x + s)^i (any commutative ring).
    powX s i = taylor s (x^i) = (x + s)^i as a coefficient list
    len_powX, powX_upper, powX_diag    the matrix P_ik = [x^k](x + s)^i is lower unitriangular
    det_powX                           det P = 1
    powX_succ                          (x + s)^(i+1) ≡ x (x + s)^i + s (x + s)^i
    taylor_sum                         [x^k] taylor s b = Σ_(l<N) b_l [x^k](x + s)^l   (N ≥ |b|)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.TaylorLin
import lib.ResLin

namespace LibPowShift
open DetChain LibRing LibSum LibSemi LibDet LibPoly LibDetPolyList LibSylvRes LibSylvScal LibCfMul LibTaylorShift LibResCoprime
  LibTaylorLin

variable {R : Type} (K : CRing R)

def powX (s : R) (i : Nat) : List R := taylor K s (zeros K i ++ [K.one])

theorem len_powX (s : R) (i : Nat) : (powX K s i).length = i + 1 :=
  (len_taylor K s _).trans (len_zeros_app K [K.one] i)

theorem powX_upper (s : R) (i k : Nat) (h : i < k) : cf K (powX K s i) k = K.zero :=
  LibResTop.cf_ge K _ k (by rw [len_powX]; exact h)

theorem powX_diag (s : R) (i : Nat) : cf K (powX K s i) i = K.one := by
  rw [powX, cf_taylor_top K s _ i (len_zeros_app K [K.one] i)]
  exact LibResMulFirstAll.cf_zeros_top K [K.one] i 0

theorem det_powX (s : R) (n : Nat) : det K n (fun i k => cf K (powX K s i) k) = K.one := by
  rw [det_lower K n _ (fun i j hij _ => powX_upper K s i j hij)]
  exact LibResLin.diag_one K n _ (fun i _ => powX_diag K s i)

theorem powX_succ (s : R) (i : Nat) : CEq K (powX K s (i + 1)) (addP K (K.zero :: powX K s i) (mulC K s (powX K s i))) :=
  fun c => by
    show cf K (taylor K s (K.zero :: (zeros K i ++ [K.one]))) c = _
    rw [cf_taylor_cons, cf_addP, cf_mulC]
    show K.add (cf K [K.zero] c) _ = _
    have h0 : cf K [K.zero] c = K.zero := by cases c with | zero => rfl | succ c => rfl
    rw [h0]
    show _ = K.add (cf K (K.zero :: taylor K s (zeros K i ++ [K.one])) c) (K.mul s (cf K (taylor K s (zeros K i ++ [K.one])) c))
    lib_ring

theorem cf_powX0 (s : R) (k : Nat) : cf K (powX K s 0) k = cf K [K.one] k := by
  show cf K (taylor K s [K.one]) k = _
  rw [cf_taylor_cons]
  show K.add _ (K.add (cf K [K.zero] k) (K.mul s K.zero)) = _
  have h0 : cf K [K.zero] k = K.zero := by cases k with | zero => rfl | succ c => rfl
  rw [h0]; lib_ring

theorem taylor_sum_len (s : R) : ∀ (b : List R) (k : Nat),
    cf K (taylor K s b) k = sum (toSemi K) (fun l => K.mul (cf K b l) (cf K (powX K s l) k)) (rng b.length)
  | [], _ => rfl
  | a :: p, k => by
    rw [cf_taylor_cons]
    show _ = sum (toSemi K) (fun l => K.mul (cf K (a :: p) l) (cf K (powX K s l) k)) (rng (p.length + 1))
    rw [LibResMulB.sum_first K _ p.length, cf_powX0]
    have e : sum (toSemi K) (fun l => K.mul (cf K (a :: p) (l + 1)) (cf K (powX K s (l + 1)) k)) (rng p.length)
        = K.add (sum (toSemi K) (fun l => K.mul (cf K p l) (cf K (K.zero :: powX K s l) k)) (rng p.length))
            (K.mul s (sum (toSemi K) (fun l => K.mul (cf K p l) (cf K (powX K s l) k)) (rng p.length))) := by
      refine (sum_ext (toSemi K) _ (fun l => K.add (K.mul (cf K p l) (cf K (K.zero :: powX K s l) k))
          (K.mul s (K.mul (cf K p l) (cf K (powX K s l) k)))) (fun l => by
        show K.mul (cf K p l) (cf K (powX K s (l + 1)) k) = _
        rw [powX_succ K s l k, cf_addP, cf_mulC]; lib_ring) _).trans ?_
      refine (sum_add (toSemi K) _ _ _).trans ?_
      exact congrArg (K.add _) (mul_sum (toSemi K) s _ _).symm
    rw [e, ← taylor_sum_len s p k]
    cases k with
    | zero =>
      show K.add (cf K [a] 0) (K.add K.zero _) = K.add (K.mul a K.one) (K.add (sum (toSemi K) (fun l => K.mul (cf K p l) K.zero) (rng p.length)) _)
      rw [LibResMulB.sum_none K _ _ (fun l _ => by show K.mul (cf K p l) K.zero = K.zero; lib_ring)]
      show K.add a _ = _; lib_ring
    | succ k =>
      show K.add K.zero (K.add (cf K (taylor K s p) k) _) = K.add (K.mul a K.zero) (K.add (sum (toSemi K) (fun l => K.mul (cf K p l) (cf K (powX K s l) k)) (rng p.length)) _)
      rw [← taylor_sum_len s p k]; lib_ring

theorem taylor_sum (s : R) (b : List R) (N : Nat) (hN : b.length ≤ N) (k : Nat) :
    cf K (taylor K s b) k = sum (toSemi K) (fun l => K.mul (cf K b l) (cf K (powX K s l) k)) (rng N) := by
  obtain ⟨u, hu⟩ := Nat.le.dest hN
  rw [← hu, sum_rng_add, LibResMulB.sum_none K _ u (fun j _ => by
    show K.mul (cf K b (b.length + j)) _ = K.zero
    rw [LibResTop.cf_ge K b _ (Nat.le_add_right _ _)]; lib_ring), taylor_sum_len]
  show _ = K.add _ K.zero; lib_ring

end LibPowShift

#print axioms LibPowShift.len_powX
#print axioms LibPowShift.powX_upper
#print axioms LibPowShift.powX_diag
#print axioms LibPowShift.det_powX
#print axioms LibPowShift.powX_succ
#print axioms LibPowShift.cf_powX0
#print axioms LibPowShift.taylor_sum_len
#print axioms LibPowShift.taylor_sum
