/-
  lib/AlgEqTest.lean — T46 shared library: deciding α = β for roots of monic integer polynomials from one t-adic
  approximation (agent1 LGL TowerExists, path (2): equality of algebraic l-adic numbers).
  α is a root of x^(m+1) + Σ a_k x^k, β of x^(n+1) + Σ b_k x^k (a, b integer). The integer matrix
    D = C_a ⊗ I − I ⊗ C_b        (size (n+1)(m+1), Kronecker on t = (n+1) i + j)
  has α − β as an eigenvalue in any ring; its characteristic polynomial is computed over Int (by decide for given
  a, b) and written as 0^j ++ (c :: q). If castZ c ∉ t^N R and α − β ≡ x (mod t^N), then α = β iff x ∈ t^N R.
    castZ_cond, castZ_idM, castZ_comp, castZ_kl, castZ_kr   castZ commutes with the constructions
    alg_diff_root   det((α − β) I − castZ D) = 0
    alg_eq_test     (α − β = 0 ↔ x ∈ t^N R)
    alg_eq_dec      α = β ∨ α ≠ β, once membership of x in t^N R is decided
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.DetPolyMap
import lib.DetEigOps

namespace LibAlgEqTest
open DetChain LibRing LibSum LibSemi LibMat LibLegSum LibDet LibPoly LibDetTrick LibDetKron LibDetCompanion
  LibDetPolyList LibDetPolyMap LibMod

variable {R : Type} (K : CRing R)

theorem castZ_one : castZ K 1 = K.one := by show K.add K.one K.zero = K.one; lib_ring

theorem castZ_cond (b : Bool) (x y : Int) : castZ K (cond b x y) = cond b (castZ K x) (castZ K y) := by
  cases b <;> rfl

theorem castZ_idM (i j : Nat) : castZ K (idM LibInt.intR i j) = idM K i j :=
  map_idM LibInt.intR K (castZ K) rfl (castZ_one K) i j

theorem castZ_comp (m : Nat) (a : Nat → Int) (i k : Nat) :
    castZ K (comp LibInt.intR m a i k) = comp K m (fun k => castZ K (a k)) i k := by
  show castZ K (cond (Nat.beq (i + 1) m) (LibInt.intR.neg (a k)) (idM LibInt.intR (i + 1) k))
    = cond (Nat.beq (i + 1) m) (K.neg (castZ K (a k))) (idM K (i + 1) k)
  rw [castZ_cond, castZ_idM]
  show cond _ (castZ K (-(a k))) _ = _
  rw [LibCastZ.castZ_neg]

theorem castZ_kl (n : Nat) (M : Nat → Nat → Int) (s u : Nat) :
    castZ K (kl LibInt.intR n M s u) = kl K n (fun i k => castZ K (M i k)) s u := by
  show castZ K (M (dv n s) (dv n u) * idM LibInt.intR (md n s) (md n u)) = K.mul (castZ K (M (dv n s) (dv n u))) (idM K (md n s) (md n u))
  rw [LibCastZ.castZ_mul, castZ_idM]

theorem castZ_kr (n : Nat) (Nm : Nat → Nat → Int) (s u : Nat) :
    castZ K (kr LibInt.intR n Nm s u) = kr K n (fun i k => castZ K (Nm i k)) s u := by
  show castZ K (idM LibInt.intR (dv n s) (dv n u) * Nm (md n s) (md n u)) = K.mul (idM K (dv n s) (dv n u)) (castZ K (Nm (md n s) (md n u)))
  rw [LibCastZ.castZ_mul, castZ_idM]

/-- the integer matrix C_a ⊗ I − I ⊗ C_b. -/
def diffM (m n : Nat) (a b : Nat → Int) (s u : Nat) : Int :=
  kl LibInt.intR (n + 1) (comp LibInt.intR (m + 1) a) s u + -(kr LibInt.intR (n + 1) (comp LibInt.intR (n + 1) b) s u)

/-- **α − β is a root of det(xI − castZ D).** -/
theorem alg_diff_root (m n : Nat) (a b : Nat → Int) (α β : R)
    (hα : pw K α (m + 1) = K.neg (sum (toSemi K) (fun k => K.mul (castZ K (a k)) (pw K α k)) (rng (m + 1))))
    (hβ : pw K β (n + 1) = K.neg (sum (toSemi K) (fun k => K.mul (castZ K (b k)) (pw K β k)) (rng (n + 1)))) :
    det K ((n + 1) * (m + 1)) (shiftM K (K.add α (K.neg β)) (fun s u => castZ K (diffM m n a b s u))) = K.zero := by
  have h := LibDetEigOps.det_diff_alg K n m (comp K (m + 1) (fun k => castZ K (a k))) (comp K (n + 1) (fun k => castZ K (b k)))
    (pw K α) (pw K β) α β (comp_eig K (m + 1) _ α hα) (comp_eig K (n + 1) _ β hβ) rfl rfl
  refine Eq.trans (det_ext K _ _ _ (fun s u _ _ => ?_)) h
  show K.add (K.mul (K.add α (K.neg β)) (idM K s u)) (K.neg (castZ K (diffM m n a b s u)))
    = K.add (K.mul (K.add α (K.neg β)) (idM K s u))
      (K.neg (K.add (kl K (n + 1) (comp K (m + 1) (fun k => castZ K (a k))) s u)
        (K.neg (kr K (n + 1) (comp K (n + 1) (fun k => castZ K (b k))) s u))))
  have e : castZ K (diffM m n a b s u) = K.add (kl K (n + 1) (comp K (m + 1) (fun k => castZ K (a k))) s u)
      (K.neg (kr K (n + 1) (comp K (n + 1) (fun k => castZ K (b k))) s u)) := by
    show castZ K (kl LibInt.intR (n + 1) (comp LibInt.intR (m + 1) a) s u + -(kr LibInt.intR (n + 1) (comp LibInt.intR (n + 1) b) s u)) = _
    rw [LibCastZ.castZ_add, LibCastZ.castZ_neg, castZ_kl, castZ_kr]
    have e1 : kl K (n + 1) (fun i k => castZ K (comp LibInt.intR (m + 1) a i k)) s u
        = kl K (n + 1) (comp K (m + 1) (fun k => castZ K (a k))) s u := by
      show K.mul (castZ K (comp LibInt.intR (m + 1) a (dv (n + 1) s) (dv (n + 1) u))) _ = K.mul (comp K (m + 1) _ (dv (n + 1) s) (dv (n + 1) u)) _
      rw [castZ_comp]
    have e2 : kr K (n + 1) (fun i k => castZ K (comp LibInt.intR (n + 1) b i k)) s u
        = kr K (n + 1) (comp K (n + 1) (fun k => castZ K (b k))) s u := by
      show K.mul _ (castZ K (comp LibInt.intR (n + 1) b (md (n + 1) s) (md (n + 1) u))) = K.mul _ (comp K (n + 1) _ (md (n + 1) s) (md (n + 1) u))
      rw [castZ_comp]
    rw [e1, e2]
  rw [e]

/-- **Equality test**: with cpoly(D) over Int = 0^j ++ (c :: q), castZ c ∉ t^N R and α − β ≡ x (mod t^N),
    α − β = 0 iff x ∈ t^N R (no zero divisors). -/
theorem alg_eq_test (hK : NoZD K) (t : R) (N m n j : Nat) (a b : Nat → Int) (c : Int) (q : List Int) (α β x : R)
    (hα : pw K α (m + 1) = K.neg (sum (toSemi K) (fun k => K.mul (castZ K (a k)) (pw K α k)) (rng (m + 1))))
    (hβ : pw K β (n + 1) = K.neg (sum (toSemi K) (fun k => K.mul (castZ K (b k)) (pw K β k)) (rng (n + 1))))
    (hcp : cpoly LibInt.intR ((n + 1) * (m + 1)) (diffM m n a b) = zeros LibInt.intR j ++ (c :: q))
    (hc : ¬ LibFrobLift.Div K t N (castZ K c)) (happ : LibFrobLift.Div K t N (K.add (K.add α (K.neg β)) (K.neg x))) :
    K.add α (K.neg β) = K.zero ↔ LibFrobLift.Div K t N x :=
  int_zero_test K hK t N _ j (diffM m n a b) c q _ x hcp (alg_diff_root K m n a b α β hα hβ) hc happ

/-- **α = β is decided** once membership of the approximation in t^N R is decided. -/
theorem alg_eq_dec (hK : NoZD K) (t : R) (N m n j : Nat) (a b : Nat → Int) (c : Int) (q : List Int) (α β x : R)
    (hα : pw K α (m + 1) = K.neg (sum (toSemi K) (fun k => K.mul (castZ K (a k)) (pw K α k)) (rng (m + 1))))
    (hβ : pw K β (n + 1) = K.neg (sum (toSemi K) (fun k => K.mul (castZ K (b k)) (pw K β k)) (rng (n + 1))))
    (hcp : cpoly LibInt.intR ((n + 1) * (m + 1)) (diffM m n a b) = zeros LibInt.intR j ++ (c :: q))
    (hc : ¬ LibFrobLift.Div K t N (castZ K c)) (happ : LibFrobLift.Div K t N (K.add (K.add α (K.neg β)) (K.neg x)))
    (hd : LibFrobLift.Div K t N x ∨ ¬ LibFrobLift.Div K t N x) : α = β ∨ α ≠ β :=
  match hd with
  | Or.inl hx => Or.inl (by
      have h0 := (alg_eq_test K hK t N m n j a b c q α β x hα hβ hcp hc happ).2 hx
      have e : α = K.add (K.add α (K.neg β)) β := by lib_ring
      rw [e, h0]; lib_ring)
  | Or.inr hx => Or.inr (fun he => hx ((alg_eq_test K hK t N m n j a b c q α β x hα hβ hcp hc happ).1 (by rw [he]; lib_ring)))

/-- **Example**: for a = b = (−2, 0) (both roots of x² − 2) the characteristic polynomial of D is x²(x² − 8). -/
theorem demo_diff : cpoly LibInt.intR ((1 + 1) * (1 + 1)) (diffM 1 1 (fun k => cond (Nat.beq k 0) (-2) 0) (fun k => cond (Nat.beq k 0) (-2) 0))
    = zeros LibInt.intR 2 ++ [-8, 0, 1] := by decide

end LibAlgEqTest

#print axioms LibAlgEqTest.castZ_one
#print axioms LibAlgEqTest.castZ_cond
#print axioms LibAlgEqTest.castZ_idM
#print axioms LibAlgEqTest.castZ_comp
#print axioms LibAlgEqTest.castZ_kl
#print axioms LibAlgEqTest.castZ_kr
#print axioms LibAlgEqTest.alg_diff_root
#print axioms LibAlgEqTest.alg_eq_test
#print axioms LibAlgEqTest.alg_eq_dec
#print axioms LibAlgEqTest.demo_diff
