/-
  lib/SigComp.lean — T46 shared library (G1611): the automorphisms σ_a (t ↦ t^a) of ℤ[x]/(x^ℓ − 1) compose multiplicatively.

    sig_const      σ_a(c) = c on constants
    sig_t          σ_a(t) = t^a
    sig_one        σ_1 = id
    sig_comp       σ_a(σ_b α) = σ_{ab}(α)
    sig_period     σ_{a+ℓ} = σ_a
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.FrobCyc

namespace LibSigComp
open DetChain LibRing LibTPoly LibKumFrob LibMonicQuot LibQMono LibCycloRed LibFrobCyc LibHeckeHom

variable (N : Nat) (hN : 1 ≤ N)

theorem sig_const (a : Nat) (c : Int) : sig N a (mono LibInt.intR N 0 c) = castZ (cycR N) c :=
  red_mono0 (cycR N) N _ c

include hN in
theorem sig_t (a : Nat) : sig N a (tt LibInt.intR N) = pw (cycR N) (tt LibInt.intR N) a := red_t (cycR N) N hN _

theorem castZ_mono0 (c : Int) : castZ (cycR N) c = mono LibInt.intR N 0 c := by
  have h := hom_castZ LibInt.intR (cycR N) (fun c => mono LibInt.intR N 0 c)
    ⟨build_ext N _ _ (fun k _ => by
        cases k with
        | zero => rfl
        | succ k => rfl), rfl, fun x y => (mono0_add LibInt.intR N cycg (cycg_supp N) x y).symm,
     fun x y => (mono0_mul LibInt.intR N cycg (cycg_supp N) x y).symm⟩ c
  rw [← h]
  have e : ∀ c : Int, castZ LibInt.intR c = c := fun c => by
    cases c with
    | ofNat n =>
      show castN LibInt.intR n = Int.ofNat n
      induction n with
      | zero => rfl
      | succ n ih =>
        show LibInt.intR.add 1 (castN LibInt.intR n) = Int.ofNat (n + 1); rw [ih]
        show Int.ofNat (1 + n) = Int.ofNat (n + 1); rw [Nat.add_comm]
    | negSucc n =>
      show LibInt.intR.neg (castN LibInt.intR (n + 1)) = Int.negSucc n
      have : castN LibInt.intR (n + 1) = Int.ofNat (n + 1) := by
        induction n with
        | zero => rfl
        | succ n ih =>
          show LibInt.intR.add 1 (castN LibInt.intR (n + 1)) = Int.ofNat (n + 1 + 1); rw [ih]
          show Int.ofNat (1 + (n + 1)) = Int.ofNat (n + 1 + 1); rw [Nat.add_comm]
      rw [this]; rfl
  rw [e]

theorem id_hom : IsHom (cycR N) (cycR N) (fun A => A) := ⟨rfl, rfl, fun _ _ => rfl, fun _ _ => rfl⟩

include hN in
/-- **σ_1 = id.** -/
theorem sig_one (α : TP Int N) : sig N 1 α = α :=
  hom_ext LibInt.intR (cycR N) N cycg (cycg_supp N) hN (sig N 1) (fun A => A) (sig_hom N 1 hN) (id_hom N)
    (fun c => (sig_const N 1 c).trans (castZ_mono0 N c))
    (by rw [sig_t N hN]; exact (cycR N).one_mul _) α

include hN in
/-- **σ_a σ_b = σ_{ab}.** -/
theorem sig_comp (a b : Nat) (α : TP Int N) : sig N a (sig N b α) = sig N (a * b) α :=
  hom_ext LibInt.intR (cycR N) N cycg (cycg_supp N) hN (fun A => sig N a (sig N b A)) (sig N (a * b))
    (hom_comp (cycR N) (cycR N) (cycR N) _ _ (sig_hom N b hN) (sig_hom N a hN)) (sig_hom N (a * b) hN)
    (fun c => by
      show sig N a (sig N b (mono LibInt.intR N 0 c)) = sig N (a * b) (mono LibInt.intR N 0 c)
      rw [sig_const, castZ_mono0, sig_const, sig_const])
    (by
      show sig N a (sig N b (tt LibInt.intR N)) = sig N (a * b) (tt LibInt.intR N)
      rw [sig_t N hN b, hom_pw (cycR N) (cycR N) _ (sig_hom N a hN), sig_t N hN, sig_t N hN, ← LibEuler.pw_mul_r])
    α

include hN in
/-- **σ_{a+ℓ} = σ_a.** -/
theorem sig_period (a : Nat) (α : TP Int N) : sig N (a + (N + 1)) α = sig N a α :=
  hom_ext LibInt.intR (cycR N) N cycg (cycg_supp N) hN (sig N (a + (N + 1))) (sig N a) (sig_hom N _ hN) (sig_hom N a hN)
    (fun c => by rw [sig_const, sig_const])
    (by
      rw [sig_t N hN, sig_t N hN, LibEuler.pw_add_r, t_pow_r N hN]
      exact ((cycR N).mul_comm _ _).trans ((cycR N).one_mul _))
    α

end LibSigComp

#print axioms LibSigComp.castZ_mono0
#print axioms LibSigComp.sig_one
#print axioms LibSigComp.sig_comp
#print axioms LibSigComp.sig_period

#print axioms LibSigComp.sig_const
#print axioms LibSigComp.sig_t
#print axioms LibSigComp.id_hom
